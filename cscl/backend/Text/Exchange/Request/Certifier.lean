import Evidence.Model.Decider
import Evidence.Model.Holder
import Evidence.Model.Equator
import Text.Source.Namer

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
/-- The number an object is declared by; 0 for what is none. -/
def Codes.kind (c : Codes) (n : Name) : Nat := c.kinds.getD n 0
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
      let k := (← get).kind g
      if k == 0 then failure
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

mutual
/-- What a concept says, in the order in which Lean reads it: from this the law as it stands comes back by unfolding alone. -/
partial def Book.saidOf (b : Book) (t : Target) : OptionT (StateM Codes) Cond := match t with
  | .word n => match b.form? n with
    | some (g, ds) => b.saidOf (.con g ds)
    | none => if b.numeric t then return .kind none else do
      let k := (← get).kind n
      if k == 0 then failure
      return .kind (some k)
  | .con g ds => do ds.foldlM (fun c d => return .both c (← b.saidOfDif d)) (← b.saidOf (.word g))
  | _ => failure
partial def Book.saidOfDif (b : Book) (d : Dif) : OptionT (StateM Codes) Cond := do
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
    let c ← b.saidOf t
    return match q with
      | .no => .most 0 rel u c
      | .least n => .least n rel u c
      | .most n => .most n rel u c
      | .just n => .both (.least n rel u c) (.most n rel u c)
end

/-- By what each thing of the model is told: its number, and in the lower digits its kind. -/
def PartialModel.codes (d : PartialModel) : StateM Codes (Array Nat) := d.elements.zipIdx.mapM fun (e, i) => match e with
  | .number n => return 2 * n + 1
  | .thing g => return 2 * (i * manyKinds + (← get).kind g)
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
  let build : StateM Codes (Model × Array Name × Array Name × Std.HashMap Nat (List Law) × List Law × Option (Nat × Cond × List (Nat × Nat) × Expr) × Array (Name × Option Nat × Law)) := do
    let codes ← d.codes
    let m ← d.mapped codes
    let mut (left, vacuous, kinds, numbers) := (#[], #[], ({} : Std.HashMap Nat (List Law)), [])
    let mut laws := #[]
    let codesNow ← get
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
        let k := codesNow.kind g
        if k == 0 then left := left.push r.name; continue
        kinds := kinds.alter k fun l => some (law :: l.getD [])
      laws := laws.push (r.name, if number then none else some (codesNow.kind g), law)
    let line (n : Name) : StateM Codes Nat := do let (c, k) := (← get).line n; set c; return k
    let digits (r : Name) : StateM Codes (Option (Nat × Nat)) := do
      let some w := ((b.entry? r).bind (·.ends)).bind fun (_, t) => b.numeralsOf (b.flat (.word t)).1 | return none
      return some (← line w.rests, ← line w.sets)
    let (has, at', worth) := lines
    let kindOf := (← get).kind
    let file ← (b.condOf (.word w) : OptionT (StateM Codes) _)
    let (within, place, value) := (← line has, ← line at', ← line worth)
    let script := match file, ← digits at', ← digits worth with
      | some (g, says), some (pr, ps), some (vr, vs) =>
        some (codes.getD 0 0, Cond.both (.kind (some (kindOf g))) says, bytes.toList.map fun (v, i) => (codes.getD i 0, v), mkAppN (mkConst ``ByteLayout.mk) (#[within, place, value, pr, ps, vr, vs].map toExpr))
      | _, _, _ => none
    return (m, left, vacuous, kinds, numbers, script, laws)
  let env ← getEnv
  let declaredAs (n : Name) : Option Nat := (env.find? n).bind (·.value?) |>.bind fun e => if e.isAppOf ``object then (e.getArg! 0).nat? else none
  let objects := b.all.foldl (init := ({} : Std.HashMap Name Nat)) fun m e => match declaredAs e.name with | some k => m.insert e.name k | none => m
  let ((m, left, vacuous, kinds, numbers, script, lawful), codes) := build.run { widths, kinds := objects }
  let name (s : String) := `Cscl.Certified ++ w ++ .mkSimple s
  let add (d : Declaration) : CommandElabM Unit := do
    match (← getEnv).addDeclCore 0 100000 d none with
    | .ok e => setEnv e
    | .error _ => throwError "[FAIL] code:not_certified / of:{w.said} / at:{match d with | .thmDecl t => t.name.getString! | .defnDecl t => t.name.getString! | _ => ""}"
  let define (n : Name) (type value : Expr) := add (.defnDecl { name := n, levelParams := [], type, value, hints := .abbrev, safety := .safe })
  define (name "model") (mkConst ``Model) (toExpr (α := Decide.Trie Node) m)
  let model := mkConst (name "model")
  let holds (e : Expr) := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Bool) e (mkConst ``true)
  let sure := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``true)
  add (.thmDecl { name := name "well_formed", levelParams := [], type := holds (mkApp (mkConst ``Model.wellFormed) model), value := sure })
  let some (file, says, its, script) := script | throwError "[FAIL] code:not_certified / of:{w.said}"
  define (name "byte_layout") (mkConst ``ByteLayout) script
  let args := #[model, mkConst (name "byte_layout"), toExpr file, toExpr says, toExpr its]
  add (.thmDecl { name := name "has_bytes", levelParams := [], type := holds (mkAppN (mkConst ``hasBytes) args), value := sure })
  let proof := mkAppN (mkConst ``has_bytes_told) (#[model, mkConst (name "well_formed")] ++ args.extract 1 5 ++ #[mkConst (name "has_bytes")])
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
  -- That each law, as it stands, says of the world outside what is run of the model here; and that each line of the model has the ends of its morphism.
  let asSaid : StateM Codes (Array (Name × Option Nat × Law × Option (Cond × Cond)) × Option Cond × Array (Name × Name × Name)) := do
    let laws ← lawful.mapM fun (n, k, l) => do
      let r := facts.find? (·.name == n)
      let both ← (do let r ← OptionT.mk (pure r); return (← b.saidOf r.what.subject, ← b.saidOf r.what.says) : OptionT (StateM Codes) _)
      return (n, k, l, both)
    let file ← (do return ← b.saidOf (.word w) : OptionT (StateM Codes) _)
    return (laws, file, (← get).lines.toArray.filterMap fun (r, _) => ((b.entry? r).bind (·.ends)).map (r, ·))
  let ((said, whole, lines), codes) := asSaid.run codes
  let ends : StateM Codes (Array (Name × Nat × Option ((Cond × Cond) × Cond × Cond))) := lines.mapM fun (r, x, y) => do
    let kindOf := (← get).kind
    let whole (t : Name) : OptionT (StateM Codes) Cond := do let (g, c) ← b.condOf (.word t); return .both (.kind (if b.numeric (.word g) then none else some (kindOf g))) c
    let both ← (do return ((← whole x, ← whole y), (← b.saidOf (.word x), ← b.saidOf (.word y))) : OptionT (StateM Codes) _)
    return (r, ((← get).line r).2, both)
  let (ends, codes) := ends.run codes
  let failed {A : Type} (n : Name) : CommandElabM A := throwError "[FAIL] code:not_certified / of:{n.said}"
  let relation := mkForall `x .default (mkConst ``Element) (mkForall `y .default (mkConst ``Element) (mkSort .zero))
  let row := (codes.lines.toArray.qsort (·.2 < ·.2)).toList.map (mkConst ·.1)
  define (name "lines") (mkApp (mkConst ``List [.zero]) relation) (row.foldr (fun a l => mkApp3 (mkConst ``List.cons [.zero]) relation a l) (mkApp (mkConst ``List.nil [.zero]) relation))
  let lines := mkConst (name "lines")
  let real := mkApp (mkConst ``outside) lines
  -- What the words mean is taken from the dictionary, so that what is proved is of what stands there.
  let dictionary ← liftTermElabM do
    let field (n : Name) : Lean.Elab.TermElabM Term := do match ((markMeanings.getState env).toList ++ (ties.getState env).toList).lookup n with
      | some l => return mkCIdent l
      | none => throwError "[FAIL] code:not_certified / of:{w.said} / no_meaning:{n}"
    let e ← Lean.Elab.Term.elabTermEnsuringType (← `(Meaning.mk $(← field `object) $(← field `number) $(← field `successor) $(← field `magnitude) $(← field `all)
      $(← field `not) $(← field `differentia) $(← field `least) $(← field `most) $(← field `along) $(← field `against))) (mkConst ``Meaning)
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  define (name "meaning") (mkConst ``Meaning) dictionary
  let meaning := mkConst (name "meaning")
  let mut table : Decide.Trie (Cond × Cond) := .leaf
  for (r, k, both) in ends do
    let some ((x, y), (s, t)) := both | failed r
    table := table.insert k (x, y)
    let given ← liftTermElabM do
      Meta.withLocalDeclD `x (mkConst ``Element) fun a => Meta.withLocalDeclD `y (mkConst ``Element) fun c => Meta.withLocalDeclD `h (mkApp2 (mkConst r) a c) fun h => do
        let some (p, q) := (← Meta.whnf (mkApp2 (mkConst r) a c)).and? | throwError "[FAIL] code:not_certified / of:{r.said}"
        Meta.mkLambdaFVars #[a, c, h] (mkApp3 (mkConst ``And.left) p q h)
    let args := #[toExpr (max s.depth t.depth + 1), lines, mkConst r, toExpr x, toExpr y, toExpr s, toExpr t, sure, given]
    let proof := mkAppN (mkConst ``ends_same) args
    add (.thmDecl { name := name s!"ends_{k}", levelParams := [], type := ← liftTermElabM (Meta.inferType proof), value := proof })
  add (.thmDecl { name := name "typed", levelParams := [], type := holds (mkApp2 (mkConst ``typed) model (toExpr table)), value := sure })
  let proof := mkAppN (mkConst ``typed_told) #[model, mkConst (name "well_formed"), toExpr table, mkConst (name "typed")]
  add (.thmDecl { name := name "lines_typed", levelParams := [], type := ← liftTermElabM (Meta.inferType proof), value := proof })
  let some whole := whole | failed w
  let proof := mkAppN (mkConst ``word_same) #[toExpr (whole.depth + 1), lines, toExpr says, toExpr whole, sure]
  let own := mkApp4 (mkConst ``Cond.holds) real (toExpr says) (mkApp (mkConst ``List.nil [.zero]) (mkConst ``Element)) (.bvar 0)
  let type := mkForall `x .default (mkConst ``Element) (mkApp2 (mkConst ``Iff) (mkApp (mkConst w) (.bvar 0)) own)
  add (.thmDecl { name := name "same", levelParams := [], type, value := proof })
  for ((n, k, l, both), i) in said.zipIdx do
    let some (s, t) := both | failed n
    let proof := mkAppN (mkConst ``law_same) #[toExpr (max s.depth t.depth + 1), lines, toExpr k, toExpr l, toExpr s, toExpr t, sure]
    add (.thmDecl { name := name s!"same_{i}", levelParams := [], type := mkApp2 (mkConst ``Iff) (mkConst n) (mkApp3 (mkConst ``Law.holds) real (toExpr k) (toExpr l)), value := proof })
    let own (c : Cond) := mkLambda `x .default (mkConst ``Element) (mkApp5 (mkConst ``Cond.meant) meaning lines (toExpr c) (mkApp (mkConst ``List.nil [.zero]) (mkConst ``Element)) (.bvar 0))
    add (.thmDecl { name := name s!"meant_{i}", levelParams := [], value := mkApp3 (mkConst ``law_meant) lines (toExpr s) (toExpr t),
                    type := mkApp2 (mkConst ``Iff) (mkConst n) (mkApp3 (mkConst ``Meaning.all) meaning (own s) (own t)) })
  return (left, vacuous)

end Cscl
