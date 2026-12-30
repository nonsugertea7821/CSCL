import Evidence.Model.Decider
import Evidence.Model.Holder

/-! Gives a proof, checked by the kernel, that all that is laid down holds in the model a file was written from. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

open Decide

instance : ToExpr Rel where
  toTypeExpr := mkConst ``Rel
  toExpr | .line r => mkApp (mkConst ``Rel.line) (toExpr r) | .next => mkConst ``Rel.next | .below => mkConst ``Rel.below
def condExpr : Cond → Expr
  | .top => mkConst ``Cond.top
  | .kind k => mkApp (mkConst ``Cond.kind) (toExpr k)
  | .both a b => mkApp2 (mkConst ``Cond.both) (condExpr a) (condExpr b)
  | .least n r u c => mkApp4 (mkConst ``Cond.least) (toExpr n) (toExpr r) (toExpr u) (condExpr c)
  | .most n r u c => mkApp4 (mkConst ``Cond.most) (toExpr n) (toExpr r) (toExpr u) (condExpr c)
  | .beside f n r u s v k c => mkAppN (mkConst ``Cond.beside) #[toExpr f, toExpr n, toExpr r, toExpr u, toExpr s, toExpr v, toExpr k, condExpr c]
  | .tie y r u k => mkApp4 (mkConst ``Cond.tie) (toExpr y) (toExpr r) (toExpr u) (toExpr k)
  | .lit y r u n => mkApp4 (mkConst ``Cond.lit) (toExpr y) (toExpr r) (toExpr u) (toExpr n)
instance : ToExpr Cond where
  toTypeExpr := mkConst ``Cond
  toExpr := condExpr
instance : ToExpr Law where
  toTypeExpr := mkConst ``Law
  toExpr l := mkApp3 (mkConst ``Law.mk) (toExpr l.subject) (toExpr l.says) (toExpr l.case)
def rowExpr : Row → Expr
  | .leaf => mkConst ``Row.leaf
  | .node l v r => mkApp3 (mkConst ``Row.node) (rowExpr l) (toExpr v) (rowExpr r)
instance : ToExpr Row where
  toTypeExpr := mkConst ``Row
  toExpr := rowExpr
instance : Inhabited Row := ⟨.leaf⟩
/-- Numbers in their order, halved time and again. -/
partial def Decide.Row.of (l : Array Nat) : Row :=
  if h : 0 < l.size then let k := l.size / 2; .node (Row.of (l.extract 0 k)) (l[k]'(Nat.div_lt_self h (by decide))) (Row.of (l.extract (k + 1) l.size)) else .leaf
instance : ToExpr Node where
  toTypeExpr := mkConst ``Node
  toExpr v := mkApp2 (mkConst ``Node.mk) (toExpr v.code) (toExpr v.out)
instance {A : Type} [ToExpr A] : ToExpr (Decide.Trie A) where
  toTypeExpr := mkApp (mkConst ``Decide.Trie) (toTypeExpr A)
  toExpr := let rec go : Decide.Trie A → Expr
    | .leaf => mkApp (mkConst ``Decide.Trie.leaf) (toTypeExpr A)
    | .node v l r => mkApp4 (mkConst ``Decide.Trie.node) (toTypeExpr A) (toExpr v) (go l) (go r)
    go

partial def Decide.Trie.insert {A : Type} (t : Decide.Trie A) (n : Nat) (a : A) : Decide.Trie A :=
  let (v, l, r) := match t with | .leaf => (none, .leaf, .leaf) | .node v l r => (v, l, r)
  if n == 0 then .node (some a) l r else if (n - 1) % 2 == 0 then .node v (l.insert ((n - 1) / 2) a) r else .node v l (r.insert ((n - 1) / 2) a)

/-- The numbers by which kinds and morphisms go. -/
structure Codes where
  kinds : Std.HashMap Name Nat := {}
  lines : Std.HashMap Name Nat := {}
  /-- How many lines of a morphism meet at one thing at most. -/
  widths : Std.HashMap (Name × Bool) Nat := {}
def Codes.kind (c : Codes) (n : Name) : Codes × Nat := match c.kinds[n]? with
  | some k => (c, k) | none => let k := c.kinds.size + 1; ({ c with kinds := c.kinds.insert n k }, k)
def Codes.line (c : Codes) (n : Name) : Codes × Nat := match c.lines[n]? with
  | some k => (c, k) | none => let k := c.lines.size; ({ c with lines := c.lines.insert n k }, k)

mutual
partial def Book.condOf (b : Book) (t : Target) : OptionT (StateM Codes) (Name × Cond) := do
  let (g, ds) := b.flat t
  let its ← ds.mapM b.condOfDif
  return (g, its.foldr (fun c rest => match rest with | .top => c | rest => .both c rest) .top)
partial def Book.condOfDif (b : Book) (d : Dif) : OptionT (StateM Codes) Cond := do
  let .mk q r u t := d
  let rel ← if b.isNext r then pure Rel.next else if b.isOrder r then pure Rel.below else do
    let (c, k) := (← get).line r
    set c
    pure (.line k)
  let yes := q != .no
  match t with
  | .itself => return .tie yes rel u 0
  | .outer k _ => return .tie yes rel u k
  | .lit n => return .lit yes rel u n
  | .said .. => failure
  | t =>
    -- Where many lead to one, those that also stand to one spoken of already are looked for from there.
    let widths := (← get).widths
    let wide (r : Name) (u : Bool) := widths.getD (r, u) 0
    let near := (b.flat t).2.find? fun | .mk q r2 u2 (.outer (_ + 1) _) => 0 < q.bounds.1 && !b.isGiven r && !b.isGiven r2 && wide r2 (!u2) < wide r u | _ => false
    let (g, inner) ← match near with
      | some e => b.condOf (.con (b.flat t).1 ((b.flat t).2.filter fun x => !(Target.con .anonymous [x]).beq (.con .anonymous [e])))
      | none => b.condOf t
    let kind ← if b.numeric (.word g) then pure none else do
      let (c, k) := (← get).kind g
      set c
      pure (some k)
    let c := match inner with | .top => Cond.kind kind | c => .both (.kind kind) c
    if let some (.mk _ r2 u2 (.outer (k + 1) _)) := near then
      let (codes, line) := (← get).line r2
      set codes
      let few (few : Bool) (n : Nat) := Cond.beside few n rel u (.line line) u2 k c
      return match q.bounds with
        | (n, none) => few false n
        | (0, some m) => few true m
        | (n, some m) => .both (few false n) (few true m)
    return match q.bounds with
      | (n, none) => .least n rel u c
      | (0, some m) => .most m rel u c
      | (n, some m) => .both (.least n rel u c) (.most m rel u c)
end

/-- By what each thing of the model is told: its number, and in the lower digits its kind. -/
def PartialModel.codes (d : PartialModel) : StateM Codes (Array Nat) := d.elements.zipIdx.mapM fun (e, i) => match e with
  | .number n => return 2 * n + 1
  | .thing g => do let (c, k) := (← get).kind g; set c; return 2 * (i * manyKinds + k)
/-- The things, the numbers and the lines of a model, as the kernel reads them. -/
def PartialModel.mapped (d : PartialModel) (codes : Array Nat) : StateM Codes Model := do
  let mut m : Model := .leaf
  for e in d.elements, i in [0:d.elements.size] do
    let mut out : Std.HashMap Nat (Array Nat) := {}
    for (r, u, j) in d.at' i do
      let (c, k) := (← get).line r
      set c
      out := out.alter (if u then 2 * k + 1 else 2 * k) fun l => some ((l.getD #[]).push (codes.getD j 0))
    if match e with | .thing g => g.isAnonymous | .number _ => out.isEmpty then continue
    let code := codes.getD i 0
    m := m.insert (match e with | .number _ => code | _ => 2 * i) { code, out := (out.toList.mergeSort fun x y => x.1 ≤ y.1).map fun (k, l) => (k, Row.of (l.qsort (· < ·)).toList.eraseReps.toArray) }
  return m

/-- So many laws are run in one theorem: with more the kernel keeps more, with fewer the model is gone through more often. -/
def lawsAtOnce : Nat := 32

/-- Proves that all of them hold in the model, that the file has the bytes it is written with (`lines`: from a byte to its file, its place and its value), and of which there is a case in it. Given back are those that cannot be told so, and those without a case. -/
def certify (w : Name) (d : PartialModel) (facts : Array Record) (lines : Name × Name × Name) (bytes : Array (Nat × Nat)) : CommandElabM (Array Name × Array Name) := do
  let b : Book := entries.getState (← getEnv)
  let sight := b.sight
  let widths : Std.HashMap (Name × Bool) Nat := (List.range d.elements.size).foldl (init := {}) fun m i =>
    let here : Std.HashMap (Name × Bool) Nat := (d.at' i).foldl (init := {}) fun h (r, u, _) => h.alter (r, u) fun n => some (n.getD 0 + 1)
    here.fold (init := m) fun m k n => m.alter k fun l => some (max n (l.getD 0))
  let build : StateM Codes (Model × Array Name × Array Name × Std.HashMap Nat (List Law) × List Law × Option (Nat × Cond × List (Nat × Nat) × Expr)) := do
    let codes ← d.codes
    let m ← d.mapped codes
    let mut (left, vacuous, kinds, numbers) := (#[], #[], ({} : Std.HashMap Nat (List Law)), [])
    for r in facts do
      if !r.what.all || r.what.denied then left := left.push r.name; continue
      let some ((g, s), (h, t)) ← (do return (← b.condOf r.what.subject, ← b.condOf r.what.says) : OptionT (StateM Codes) _) | left := left.push r.name
      if g != h then left := left.push r.name; continue
      let subject := b.deep r.what.subject
      let number := b.numeric (.word g)
      let case := (List.range d.elements.size).find? fun i => (match (d.elements[i]? : Option ModelElement) with | some (.thing k) => k == g | some (.number _) => number | none => false) && sight.counts d subject i [] == some true
      if case.isNone then vacuous := vacuous.push r.name
      let law : Law := { subject := s, says := t, case := case.bind (codes[·]?) }
      if number then
        if s.wants then numbers := law :: numbers else left := left.push r.name
      else
        let (c, k) := (← get).kind g
        set c
        kinds := kinds.alter k fun l => some (law :: l.getD [])
    let line (n : Name) : StateM Codes Nat := do let (c, k) := (← get).line n; set c; return k
    let digits (r : Name) : StateM Codes (Option (Nat × Nat)) := do
      let some w := ((b.entry? r).bind (·.ends)).bind fun (_, t) => b.numeralsOf (b.flat (.word t)).1 | return none
      return some (← line w.rests, ← line w.sets)
    let (has, at', worth) := lines
    let file ← (b.condOf (.word w) : OptionT (StateM Codes) _)
    let (within, place, value) := (← line has, ← line at', ← line worth)
    let script := match file, ← digits at', ← digits worth with
      | some (_, says), some (pr, ps), some (vr, vs) =>
        some (codes.getD 0 0, says, bytes.toList.map fun (v, i) => (codes.getD i 0, v), mkAppN (mkConst ``Script.mk) (#[within, place, value, pr, ps, vr, vs].map toExpr))
      | _, _, _ => none
    return (m, left, vacuous, kinds, numbers, script)
  let (m, left, vacuous, kinds, numbers, script) := (build.run { widths }).1
  let name (s : String) := `Cscl.Certified ++ w ++ .mkSimple s
  let add (d : Declaration) : CommandElabM Unit := do
    match (← getEnv).addDeclCore 0 100000 d none with
    | .ok e => setEnv e
    | .error _ => throwError "[FAIL] code:not_certified / of:{w.said}"
  let define (n : Name) (type value : Expr) := add (.defnDecl { name := n, levelParams := [], type, value, hints := .abbrev, safety := .safe })
  define (name "model") (mkConst ``Model) (toExpr (α := Decide.Trie Node) m)
  let model := mkConst (name "model")
  let holds (e : Expr) := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Bool) e (mkConst ``true)
  let sure := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``true)
  add (.thmDecl { name := name "well_formed", levelParams := [], type := holds (mkApp (mkConst ``Model.wellFormed) model), value := sure })
  let some (file, says, its, script) := script | throwError "[FAIL] code:not_certified / of:{w.said}"
  define (name "script") (mkConst ``Script) script
  let args := #[model, mkConst (name "script"), toExpr file, toExpr says, toExpr its]
  add (.thmDecl { name := name "spelt", levelParams := [], type := holds (mkAppN (mkConst ``spelt) args), value := sure })
  let proof := mkAppN (mkConst ``spelt_told) (#[model, mkConst (name "well_formed")] ++ args.extract 1 5 ++ #[mkConst (name "spelt")])
  add (.thmDecl { name := name "bytes", levelParams := [], type := ← liftTermElabM (Meta.inferType proof), value := proof })
  let laws : Array (Option Nat × Law) := ((kinds.toList.flatMap fun ((k, l) : Nat × List Law) => l.map (some k, ·)) ++ numbers.map (none, ·)).toArray
  for i in [0:(laws.size + lawsAtOnce - 1) / lawsAtOnce] do
    let part := (laws.extract (i * lawsAtOnce) ((i + 1) * lawsAtOnce)).toList
    let kinds : Std.HashMap Nat (List Law) := part.foldl (init := ({} : Std.HashMap Nat (List Law))) fun m (k, l) => match k with | some k => m.alter k fun x => some (l :: x.getD []) | none => m
    let (kinds, numbers) : Decide.Trie (List Law) × List Law := (kinds.fold (init := Decide.Trie.leaf) fun t k l => t.insert k l, part.filterMap fun (k, l) => if k.isNone then some l else none)
    let (kinds, numbers) := (toExpr kinds, toExpr numbers)
    let own := name s!"passes_{i}"
    add (.thmDecl { name := own, levelParams := [], type := holds (mkApp3 (mkConst ``passes) model kinds numbers), value := sure })
    -- What the laws say of the world of the model, by `passes_told`.
    let proof := mkAppN (mkConst ``passes_told) #[model, kinds, numbers, mkConst (name "well_formed"), mkConst own]
    add (.thmDecl { name := name s!"told_{i}", levelParams := [], type := ← liftTermElabM (Meta.inferType proof), value := proof })
  return (left, vacuous)

end Cscl
