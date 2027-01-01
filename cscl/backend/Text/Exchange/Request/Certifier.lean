import Evidence.Model.Decider
import Evidence.Model.Denier
import Evidence.Model.Equator
import Evidence.Model.Partitioner
import Evidence.Model.Refuter
import Evidence.Reason.Solver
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
instance : ToExpr Node where
  toTypeExpr := mkConst ``Node
  toExpr v := mkApp2 (mkConst ``Node.mk) (toExpr v.code) (toExpr v.out)
instance {A : Type} [ToExpr A] : ToExpr (Decide.Trie A) where
  toTypeExpr := mkApp (mkConst ``Decide.Trie) (toTypeExpr A)
  toExpr := let rec go : Decide.Trie A → Expr
    | .leaf => mkApp (mkConst ``Decide.Trie.leaf) (toTypeExpr A)
    | .node v l r => mkApp4 (mkConst ``Decide.Trie.node) (toTypeExpr A) (toExpr v) (go l) (go r)
    go

/-- The numbers by which kinds and morphisms go. -/
structure Codes where
  kinds : Std.HashMap Name Nat := {}
  lines : Std.HashMap Name Nat := {}
  /-- How many lines of a morphism meet at one thing at most. -/
  widths : Std.HashMap (Name × Bool) Nat := {}
def Decide.Trie.map {A B : Type} (f : A → B) : Decide.Trie A → Decide.Trie B
  | .leaf => .leaf
  | .node v l r => .node (v.map f) (l.map f) (r.map f)
/-- A map of what is told in Lean already. -/
def trieExpr (type : Expr) : Decide.Trie Expr → Expr
  | .leaf => mkApp (mkConst ``Decide.Trie.leaf) type
  | .node v l r =>
    let own := match v with | some e => mkApp2 (mkConst ``Option.some [.zero]) type e | none => mkApp (mkConst ``Option.none [.zero]) type
    mkApp4 (mkConst ``Decide.Trie.node) type own (trieExpr type l) (trieExpr type r)
/-- The morphisms by their numbers, and what they are in Lean: each holds of two things or not. -/
def Codes.relations (c : Codes) : Expr × Expr :=
  let element := mkConst ``Element
  let relation := mkForall `x .default element (mkForall `y .default element (mkSort .zero))
  (mkApp (mkConst ``Decide.Trie) relation, trieExpr relation (c.lines.toArray.foldl (fun (t : Decide.Trie Expr) (n, k) => t.insert k (mkConst n)) .leaf))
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
partial def Book.translationOf (b : Book) (t : Target) : OptionT (StateM Codes) Cond := match t with
  | .word n => match b.form? n with
    | some (g, ds) => b.translationOf (.con g ds)
    | none => if b.numeric t then return .kind none else do
      let k := (← get).kind n
      if k == 0 then failure
      return .kind (some k)
  | .con g ds => do ds.foldlM (fun c d => return .both c (← b.translationOfDif d)) (← b.translationOf (.word g))
  | _ => failure
partial def Book.translationOfDif (b : Book) (d : Dif) : OptionT (StateM Codes) Cond := do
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
    let c ← b.translationOf t
    return match q with
      | .no => .most 0 rel u c
      | .least n => .least n rel u c
      | .most n => .most n rel u c
      | .just n => .both (.least n rel u c) (.most n rel u c)
end

/-- The number that each object is declared by. -/
def Book.objectsIn (b : Book) (env : Environment) : Std.HashMap Name Nat :=
  let declaredAs (n : Name) : Option Nat := (env.find? n).bind (·.value?) |>.bind fun e => if e.isAppOf ``object then (e.getArg! 0).nat? else none
  b.all.foldl (init := {}) fun m e => match declaredAs e.name with | some k => m.insert e.name k | none => m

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

def reifyTableau : Tableau → Expr
  | .closed i j => mkApp2 (mkConst ``Tableau.closed) (toExpr i) (toExpr j)
  | .law k x p q => mkApp4 (mkConst ``Tableau.law) (toExpr k) (toExpr x) (reifyTableau p) (reifyTableau q)
  | .cut o x c p q => mkAppN (mkConst ``Tableau.cut) #[toExpr o, toExpr x, toExpr c, reifyTableau p, reifyTableau q]
  | .fork i p q => mkApp3 (mkConst ``Tableau.fork) (toExpr i) (reifyTableau p) (reifyTableau q)
  | .part i n p => mkApp3 (mkConst ``Tableau.part) (toExpr i) (toExpr n) (reifyTableau p)
  | .lacks i j p => mkApp3 (mkConst ``Tableau.lacks) (toExpr i) (toExpr j) (reifyTableau p)
  | .one i j k l m p => mkAppN (mkConst ``Tableau.one) #[toExpr i, toExpr j, toExpr k, toExpr l, toExpr m, reifyTableau p]
  | .ends i k p => mkApp3 (mkConst ``Tableau.ends) (toExpr i) (toExpr k) (reifyTableau p)
  | .equal i j p => mkApp3 (mkConst ``Tableau.equal) (toExpr i) (toExpr j) (reifyTableau p)

/-- How much may be looked at, in facts, for one proof, and for all that are asked for at once: else it would grow with how many are refused. What the examples need for one is
under a third of the first. -/
def refutingAtMost : Nat × Nat := (20000000, 40000000)
/-- The same for a proof that goes on from what is taken to be so and not to be so, one round after the other. Which of two orders finds it soon is not seen
beforehand, so in each round both are gone by. -/
def settlingRounds : List Nat := [250000000, 1000000000]

/-- Few of the facts by which it is proved that there is nothing of the concept; the kernel has looked at the proof. Nothing, where none is found: that is
no sign that there is something. `left`: what may still be looked at. `cuts`, `within`: as in `Laws.search`. -/
def refutation (left : IO.Ref Nat) (facts : Array Record) (t : Target) (cuts within : Nat := 0) : CommandElabM (Option (Array Record)) := do
  let env ← getEnv
  let b : Book := entries.getState env
  let given := facts.filter fun r => r.what.all && !r.what.denied && !r.what.norm
  let build : StateM Codes (Option Cond × Array (Record × Cond × Cond) × Array (Name × Nat × Cond × Cond)) := do
    let c ← (b.translationOf t : OptionT (StateM Codes) _)
    let laws ← given.filterMapM fun r => do return (← (do return (← b.translationOf r.what.subject, ← b.translationOf r.what.says) : OptionT (StateM Codes) _)).map (r, ·)
    let mut ends := #[]
    let mut seen : Std.HashSet Name := {}
    repeat
      let new := (← get).lines.toArray.filter fun (r, _) => !seen.contains r
      if new.isEmpty then break
      for (r, k) in new do
        seen := seen.insert r
        let some (x, y) := (b.entry? r).bind (·.ends) | continue
        if let some (s, t) ← (do return (← b.translationOf (.word x), ← b.translationOf (.word y)) : OptionT (StateM Codes) _) then ends := ends.push (r, k, s, t)
    return (c, laws, ends)
  let ((some c, laws, ends), codes) := build.run { kinds := b.objectsIn env } | return none
  let most := min refutingAtMost.1 (← left.get)
  let search (most : Nat) (fewest : Bool := false) := (Laws.refute (laws.map (·.2)) (ends.map (·.2)) c (if cuts == 0 then 3 else 12) cuts within fewest).run most
  let found ← if cuts == 0 then
      let (found, rest) := search most
      left.modify (· - (most - rest))
      pure found
    else
      let mut found := none
      let mut orders := [false, true]
      for most in settlingRounds do for fewest in orders do if found.isNone then
        let (one, rest) := search most fewest
        found := one
        -- Where something is left of it, to look at more would change nothing.
        if rest != 0 then orders := orders.filter (· != fewest)
      pure found
  let some (keep, found) := found | return none
  let core := keep.filterMap (laws[·]?)
  let element := mkConst ``Element
  let list (type : Expr) (l : List Expr) := l.foldr (fun a l => mkApp3 (mkConst ``List.cons [.zero]) type a l) (mkApp (mkConst ``List.nil [.zero]) type)
  let name := `Cscl.Refuted
  let x := mkIdent `x
  let its ← fits t x
  let checked ← try
    let (type, value) ← liftTermElabM do
      let lines := codes.relations.2
      let pair := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Cond) (mkConst ``Cond)
      let real := mkApp (mkConst ``outside) lines
      let such ← Lean.Elab.Term.elabType (← `(∀ $x:ident, ¬ $its))
      Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
      let such ← instantiateMVars such
      -- Of all in a list, one after the other.
      let all (type p : Expr) (l : List (Expr × Expr)) : MetaM Expr := do
        let mut rest := mkApp2 (mkConst ``every_nil [.zero]) type p
        let mut tail := mkApp (mkConst ``List.nil [.zero]) type
        for (a, h) in l.reverse do
          rest := mkAppN (mkConst ``every_cons [.zero]) #[type, p, a, tail, h, rest]
          tail := mkApp3 (mkConst ``List.cons [.zero]) type a tail
        return rest
      let told := mkApp (mkConst ``World.lawful) real
      let typed := mkApp (mkConst ``World.typed) real
      let ended ← ends.toList.mapM fun (r, e) => Meta.withLocalDeclD `x element fun a => Meta.withLocalDeclD `y element fun c => Meta.withLocalDeclD `h (mkApp2 (mkConst r) a c) fun h => do
        let some (p, q) := (← Meta.whnf (mkApp2 (mkConst r) a c)).and? | throwError "[FAIL] code:not_certified / of:{r.said}"
        return (toExpr e, ← Meta.mkLambdaFVars #[a, c, h] (mkApp3 (mkConst ``And.left) p q h))
      Meta.withLocalDeclsD (core.map fun (r, _) => (`h, fun _ => pure (mkConst r.name))) fun hs => do
        let laws := core.toList.map fun (_, l) => toExpr l
        let sure := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``true)
        let proof := mkAppN (mkConst ``nothing_such) #[lines, list pair laws, toExpr (ends.toList.map (·.2)), reifyTableau found, toExpr c, sure, ← all pair told (laws.zip hs.toList),
          ← all (mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Nat) pair) typed ended]
        return (← Meta.mkForallFVars hs such, ← Meta.mkLambdaFVars hs proof)
    match env.addDeclCore 0 100000 (.thmDecl { name, levelParams := [], type, value }) none with
    | .ok _ => pure true
    | .error _ => pure false
  finally setEnv env
  return if checked then some (core.map (·.1)) else none

/-- One law, as it is run and as it stands. `case`: for one that says that there is one, what is run of its two sides. -/
structure Certified where
  name : Name
  kind : Option Nat
  law : Law
  said : Cond × Cond
  some' : Option (Cond × Cond) := none

def Fault.otherObject (n : Nat) : Element → Prop := Cscl.object (n + 1)
def Fault.noNumber (x : Element) : Prop := ¬ Number x
def Fault.asserted (p : Prop) : Prop := p
/-- What is made wrong on purpose, to see that the kernel refuses it. -/
inductive Fault where
  /-- The first byte is told to be another, or the last is not told of. -/
  | byte | shorter
  /-- The first thing of the model has no lines. -/
  | model
  /-- Of parts: what one takes from another is not lent, and of what is shown not all is. -/
  | lent | shown
  /-- A law that does not hold in the model, and one that is said to have a case and has none. -/
  | law | case
  /-- What is read as the law as it stands is without its subject. -/
  | copy
  /-- A word of the dictionary means something else. -/
  | meaning (word meant : Name)
/-- Each with the theorem at which it is to be refused. -/
def faults : List (String × Fault × String) :=
  [("byte", .byte, "has_bytes"), ("shorter", .shorter, "has_bytes"), ("model", .model, "well_formed"), ("law", .law, "passes"), ("case", .case, "passes"), ("copy", .copy, "holds")] ++
  [(`object, ``Fault.otherObject), (`number, ``Fault.noNumber), (`successor, ``Below), (`magnitude, ``Successor), (`all, ``Exist), (`some, ``Every), (`not, ``Fault.asserted), (`differentia, ``Or),
    (`least, ``NoMore), (`most, ``NoFewer), (`along, ``Against), (`against, ``Along)].map fun (w, m) => (s!"dictionary.{w}", .meaning w m, match w with | `successor => "next" | `magnitude => "below" | _ => "")

/-- Those of a file that is looked at in parts. What the words mean is told there as in one. -/
def faultsOfParts : List (String × Fault × String) :=
  [("byte", .byte, "has_bytes"), ("shorter", .shorter, "in_order"), ("model", .model, "formed"), ("lent", .lent, "borrows"), ("shown", .shown, "shows"), ("law", .law, "passes"),
    ("case", .case, "cases"), ("copy", .copy, "holds")]
/-- The first of them that has lines is without where they lead to. -/
def withoutEnds : Decide.Trie Node → Option (Decide.Trie Node)
  | .leaf => none
  | .node v l r =>
    let own := v.bind fun n => if n.out.any fun (_, t) => !t.list.isEmpty then some { n with out := n.out.map fun (k, _) => (k, Row.of #[]) } else none
    match own, withoutEnds l with
    | some n, _ => some (.node (some n) l r)
    | _, some l => some (.node v l r)
    | _, _ => (withoutEnds r).map (.node v l ·)
def Fault.inParts (f : Fault) (l : Array Piece) : Array Piece :=
  let first (p : Piece → Bool) (g : Piece → Piece) := match l.findIdx? p with | some i => l.modify i g | none => l
  match f with
  | .byte => l.modify 0 fun a => { a with bytes := match a.bytes with | (i, v) :: t => (i, v ^^^ 1) :: t | [] => [] }
  | .model => l.modify 0 fun a => { a with model := (withoutEnds a.model).getD a.model }
  | .lent => first (fun a => (withoutEnds a.lent).isSome) fun a => { a with lent := Decide.Trie.leaf }
  | .shown => first (fun a => (withoutEnds a.shown).isSome) fun a => { a with shown := (withoutEnds a.shown).getD a.shown }
  | _ => l

/-- Proves that all of them hold in the model, that the file has the bytes it is written with (`lines`: from a byte to its file, its place and its value), and of which
there is a case in it. What a law says there and what it says as it stands is put together from the meanings in the dictionary. Given back are those that cannot be
told so, those without a case, and how many bytes the kernel looked at in one go at most. With a `fault` the same is proved again of what is made wrong: what is as it was is not looked at once more, and where the
kernel refuses is put into `refused`. A file of twice `atOnce` bytes is looked at in parts. Without `lines` there is no file, and it is only of the model. -/
def certify (w : Name) (d : PartialModel) (facts : Array Record) (lines : Option (Name × Name × Name)) (bytes : Array (Nat × Nat)) (fault : Option Fault := none) (refused : Option (IO.Ref (Option String)) := none)
    (atOnce : Nat := bytesAtOnce) :
    CommandElabM (Array Name × Array Name × Nat) := do
  let env ← getEnv
  let b : Book := entries.getState env
  let sight := b.sight
  let written := lines.isSome
  let failed {A : Type} (n : Name) : CommandElabM A := throwError "[FAIL] code:not_certified / of:{n.said}"
  let widths : Std.HashMap (Name × Bool) Nat := (List.range d.elements.size).foldl (init := {}) fun m i =>
    let here : Std.HashMap (Name × Bool) Nat := (d.at' i).foldl (init := {}) fun h (r, u, _) => h.alter (r, u) fun n => some (n.getD 0 + 1)
    here.fold (init := m) fun m k n => m.alter k fun l => some (max n (l.getD 0))
  let objects := b.objectsIn env
  let kindOf (g : Name) : Option Nat := if b.numeric (.word g) then none else some (objects.getD g 0)
  let whole (t : Name) : OptionT (StateM Codes) (Cond × Cond) := do let (g, c) ← b.condOf (.word t); return (.both (.kind (kindOf g)) c, ← b.translationOf (.word t))
  let build : StateM Codes (Model × Array Name × Array Name × Array Certified × Option (Nat × (Cond × Cond) × List (Nat × Nat) × ByteLayout) × Array (Name × Nat × Option ((Cond × Cond) × Cond × Cond))) := do
    let codes ← d.codes
    let m ← d.mapped codes
    let mut (left, vacuous, laws) := (#[], #[], #[])
    for r in facts do
      if r.what.denied then left := left.push r.name; continue
      let some ((g, s), (h, t), said) ← (do return (← b.condOf r.what.subject, ← b.condOf r.what.says, ← b.translationOf r.what.subject, ← b.translationOf r.what.says) : OptionT (StateM Codes) _)
        | left := left.push r.name
      let kind := kindOf g
      if g != h || kind == some 0 || kind.isNone && !s.wants then left := left.push r.name; continue
      let (subject, says) := (b.deep r.what.subject, b.deep r.what.says)
      let case := (List.range d.elements.size).find? fun i => (match (d.elements[i]? : Option ModelElement) with | some (.thing k) => k == g | some (.number _) => kind.isNone | none => false) &&
        sight.counts d subject i [] == some true && (r.what.all || sight.counts d says i [] == some true)
      let case := case.bind (codes[·]?)
      if r.what.all then
        if case.isNone then vacuous := vacuous.push r.name
        laws := laws.push { name := r.name, kind, law := { subject := s, says := t, case }, said }
      else
        -- That there is one is shown by one; without it there is nothing to prove.
        if case.isNone then left := left.push r.name; continue
        laws := laws.push { name := r.name, kind, law := { subject := .both s t, says := .top, case }, said, some' := some (s, t) }
    let line (n : Name) : StateM Codes Nat := do let (c, k) := (← get).line n; set c; return k
    let digits (r : Name) : StateM Codes (Option (Nat × Nat)) := do
      let some w := ((b.entry? r).bind (·.ends)).bind fun (_, t) => b.numeralsOf (b.flat (.word t)).1 | return none
      return some (← line w.rests, ← line w.sets)
    let script ← match lines with
      | none => pure none
      | some (has, at', worth) => do
        let file ← whole w
        let (within, place, value) := (← line has, ← line at', ← line worth)
        pure <| match file, ← digits at', ← digits worth with
          | some file, some (pr, ps), some (vr, vs) =>
            some (codes.getD 0 0, file, bytes.toList.map fun (v, i) => (codes.getD i 0, v), ⟨within, place, value, pr, ps, vr, vs⟩)
          | _, _, _ => none
    -- What stands at an end may speak of lines that nothing else speaks of.
    let mut ends := #[]
    let mut seen : Std.HashSet Name := {}
    repeat
      let new := (← get).lines.toArray.filter fun (r, _) => !seen.contains r
      if new.isEmpty then break
      for (r, k) in new do
        seen := seen.insert r
        let some (x, y) := (b.entry? r).bind (·.ends) | continue
        let both ← (do return (← whole x, ← whole y) : OptionT (StateM Codes) _)
        ends := ends.push (r, k, both.map fun ((a, s), (c, t)) => ((a, c), s, t))
    return (m, left, vacuous, laws, script, ends)
  let ((m, left, vacuous, laws, script, ends), codes) := build.run { widths, kinds := objects }
  -- Where the file is long, the kernel looks at each part of it alone, and what is so of all of them follows.
  let division : Option Division := script.bind fun (file, (says, _), its, layout) =>
    divide m (laws.map fun l => (l.kind, l.law)) (ends.filterMap fun (_, k, both) => both.map fun (e, _) => (k, e)) (file, says) its.toArray layout atOnce
  let bytes' (l : List (Nat × Nat)) := match fault, l with | some .byte, (i, v) :: l => (i, v ^^^ 1) :: l | some .shorter, l => l.dropLast | _, l => l
  let script := script.map fun (f, c, l, e) => (f, c, bytes' l, e)
  let m := match fault, m with | some .model, .node (some n) l r => .node (some { n with out := [] }) l r | _, _ => m
  let change (l : Array Certified) (p : Certified → Bool) (f : Certified → Certified) := match l.findIdx? p with | some i => l.modify i f | none => l
  let laws := match fault with
    | some .law => change laws (fun l => l.law.case.isSome && l.some'.isNone && l.kind.isSome) fun l => { l with law := { l.law with says := .both (.kind none) l.law.says } }
    | some .case => change laws (fun l => l.law.case.isNone && l.kind.isSome) fun l => { l with law := { l.law with case := some (codes.kinds.fold (fun m _ k => max m k) 0) } }
    | some .copy => change laws (fun l => l.said.1.depth != 0 && l.kind.isSome) fun l => { l with said := (.top, l.said.2) }
    | _ => laws
  let pieces := match division, fault with | some v, some f => f.inParts v.pieces | some v, none => v.pieces | none, _ => #[]
  -- Of another model all is another; else what is changed is told by what stands there already.
  let name (s : String) := `Cscl.Certified ++ (if atOnce == bytesAtOnce then .anonymous else `parts) ++
    (match fault with | some .model | some .lent | some .shown => `fault | some .byte => if pieces.isEmpty then .anonymous else `fault | _ => .anonymous) ++ w ++ .mkSimple s
  let add (d : Declaration) : CommandElabM Unit := do
    let (n, type, value) := match d with | .thmDecl t => (t.name, t.type, t.value) | .defnDecl t => (t.name, t.type, t.value) | _ => (.anonymous, default, default)
    let there := (← getEnv).find? n
    if fault.isSome && there.any fun c => c.type == type && c.value? (allowOpaque := true) == some value then return
    let d := if there.isNone then d else match d with | .thmDecl t => .thmDecl { t with name := n ++ `fault } | d => d
    match (← getEnv).addDeclCore 0 100000 d none with
    | .ok e => if there.isNone then setEnv e
    | .error e =>
      -- That it ran out of something, or that a name was there, is no refusal.
      let code := match e with | .declTypeMismatch .. | .appTypeMismatch .. | .exprTypeMismatch .. => n.getString! | _ => s!"none / undecided:{n.getString!}"
      if let some r := refused then r.set (some code)
      throwError "[FAIL] code:not_certified / of:{w.said} / at:{n.getString!}"
  let define (n : Name) (type value : Expr) := add (.defnDecl { name := n, levelParams := [], type, value, hints := .abbrev, safety := .safe })
  let theorem' (n : String) (type value : Expr) := add (.thmDecl { name := name n, levelParams := [], type, value })
  -- What it says is what the theorem it comes by says.
  let byOne (n : String) (proof : Expr) : CommandElabM Unit := do theorem' n (← liftTermElabM (Meta.inferType proof)) proof
  let told : Nat → Nat := match division with | some v => v.told | none => id
  let laws := laws.map fun l => { l with law := { l.law with case := l.law.case.map told } }
  let script := script.map fun (f, c, l, e) => (told f, c, List.map (fun (a : Nat × Nat) => (told a.1, a.2)) l, e)
  let parted := !pieces.isEmpty
  let width := toExpr (match division with | some v => v.width | none => 0)
  unless parted do define (name "model") (mkConst ``Model) (toExpr (α := Decide.Trie Node) m)
  let model := mkConst (name "model")
  let holds (e : Expr) := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Bool) e (mkConst ``true)
  let sure := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``true)
  unless parted do theorem' "well_formed" (holds (mkApp (mkConst ``Model.wellFormed) model)) sure
  let formed := mkConst (name "well_formed")
  let element := mkConst ``Element
  let (relations, row) := codes.relations
  define (name "lines") relations row
  let lines := mkConst (name "lines")
  -- What the words mean is taken from the dictionary, so that what is proved is of what stands there. In the model, what a thing is and which number comes next is told by the model.
  let meaningIn (n : String) (world : Expr) (inside : Bool) : CommandElabM Expr := do
    let type := mkApp (mkConst ``Meaning) (mkApp (mkConst ``World.U) world)
    let e ← liftTermElabM do
      let field (n : Name) : Lean.Elab.TermElabM Term := do
        if let some (.meaning word meant) := fault then if word == n then return mkCIdent meant
        match ((markMeanings.getState env).toList ++ (ties.getState env).toList).lookup n with
        | some l => return mkCIdent l
        | none => throwError "[FAIL] code:not_certified / of:{w.said} / no_meaning:{n}"
      let own (n : Name) (c : Name) : Lean.Elab.TermElabM Term := do if inside then `($(mkCIdent c) $(← Lean.Elab.Term.exprToSyntax world)) else field n
      let e ← Lean.Elab.Term.elabTermEnsuringType (← `(Meaning.mk $(← own `object ``World.object) $(← own `number ``World.number) $(← own `successor ``World.successor)
        $(← own `magnitude ``World.magnitude) $(← field `all) $(← field `some) $(← field `not) $(← field `differentia) $(← field `least) $(← field `most) $(← field `along)
        $(← field `against))) type
      Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    let n := name (if fault matches some (.meaning ..) then s!"{n}_fault" else n)
    define n type e
    return mkConst n
  -- The parts, each with what it lends and shows, and of each that it is as it is to be.
  let piece := mkConst ``Piece
  let listed := mkConst (name "pieces")
  let alone (i : Nat) := mkConst (name s!"piece_{i}")
  let rest (i : Nat) := (List.range (pieces.size - i)).foldr (fun j l => mkApp3 (mkConst ``List.cons [.zero]) piece (alone (i + j)) l) (mkApp (mkConst ``List.nil [.zero]) piece)
  -- Of each one the same, `p` of its place and itself: `one` is the proof for one.
  let each (n : String) (p : Expr) (one : Nat → Expr) : CommandElabM Expr := do
    let proof := (List.range pieces.size).foldr (fun i l => mkAppN (mkConst ``Each.cons) #[piece, p, toExpr i, alone i, rest (i + 1), one i, l]) (mkApp3 (mkConst ``Each.nil) piece p (toExpr pieces.size))
    theorem' n (mkApp4 (mkConst ``Each) piece p (toExpr 0) listed) proof
    return mkConst (name n)
  -- What the kernel runs for each: `run` of its place and itself.
  let runEach (n : String) (run : Expr → Expr → Expr) : CommandElabM Expr := do
    for i in [0:pieces.size] do theorem' s!"{n}_{i}" (holds (run (toExpr i) (alone i))) sure
    each n (mkLambda `p .default (mkConst ``Nat) (mkLambda `a .default piece (holds (run (.bvar 1) (.bvar 0))))) fun i => mkConst (name s!"{n}_{i}")
  let modelOf (a : Expr) := mkApp (mkConst ``Piece.model) a
  let shownOf (a : Expr) := mkApp2 (mkConst ``shownTo) listed a
  let readOf (p a : Expr) := mkApp4 (mkConst ``readable) width (modelOf a) p (shownOf a)
  if parted then
    for (v, i) in pieces.zipIdx do
      let mut its := #[]
      for (n, m) in [("model", v.model), ("lent", v.lent), ("shown", v.shown)] do
        define (name s!"{n}_{i}") (mkConst ``Model) (toExpr (α := Decide.Trie Node) m)
        its := its.push (mkConst (name s!"{n}_{i}"))
      define (name s!"piece_{i}") piece (mkAppN (mkConst ``Piece.mk) (its ++ #[toExpr v.of, toExpr v.bytes, toExpr v.start]))
    define (name "pieces") (mkApp (mkConst ``List [.zero]) piece) (rest 0)
    for i in [0:pieces.size] do
      let (a, p) := (alone i, toExpr i)
      let fields := #[("formed", mkApp (mkConst ``Model.wellFormed) (modelOf a)), ("lends", mkApp4 (mkConst ``lends) width (modelOf a) p (mkApp (mkConst ``Piece.lent) a)),
        ("shows", mkApp4 (mkConst ``shows) width (modelOf a) p (mkApp (mkConst ``Piece.shown) a)), ("borrows", mkApp4 (mkConst ``borrows) width (modelOf a) p (mkApp2 (mkConst ``lentTo) listed a))]
      for (n, e) in fields do theorem' s!"{n}_{i}" (holds e) sure
      theorem' s!"fine_{i}" (mkApp4 (mkConst ``Piece.Fine) width listed p a) (mkAppN (mkConst ``Piece.Fine.mk) (#[width, listed, p, a] ++ fields.map fun (n, _) => mkConst (name s!"{n}_{i}")))
    discard <| each "fine" (mkApp2 (mkConst ``Piece.Fine) width listed) fun i => mkConst (name s!"fine_{i}")
  let fine := mkConst (name "fine")
  let several := mkApp (mkConst ``Fin) (mkApp2 (mkConst ``List.length [.zero]) piece listed)
  let parts := mkApp (mkConst ``partOf) listed
  let (inner, outer) := (if parted then mkApp2 (mkConst ``together) several parts else mkApp (mkConst ``Model.world) model, mkApp (mkConst ``outside) lines)
  let (innerNum, outerNum) := (if parted then mkApp2 (mkConst ``together_num) several parts else mkApp (mkConst ``model_num) model, mkApp (mkConst ``outside_num) lines)
  let (innerMeaning, outerMeaning) := (← meaningIn "meaning_in_model" inner true, ← meaningIn "meaning" outer false)
  let denotation (world meaning : Expr) (c : Cond) := mkApp4 (mkConst ``Cond.denotation) world meaning (toExpr c) (mkApp (mkConst ``List.nil [.zero]) (mkApp (mkConst ``World.U) world))
  let statement (all : Bool) (world meaning : Expr) (s : Cond × Cond) :=
    mkApp4 (mkConst (if all then ``Meaning.all else ``Meaning.some)) (mkApp (mkConst ``World.U) world) meaning (denotation world meaning s.1) (denotation world meaning s.2)
  -- Which number comes next and which is less, also where no law speaks of it.
  let number := mkApp (mkConst ``World.U) outer
  for (n, r) in [("next", ``Rel.next), ("below", ``Rel.below)] do
    let args := #[mkConst r, mkConst ``false, .bvar 1, .bvar 0]
    theorem' n (mkForall `x .default number (mkForall `y .default number (mkApp2 (mkConst ``Iff) (mkAppN (mkConst ``Meaning.line) (#[outer, outerMeaning] ++ args)) (mkAppN (mkConst ``World.holds) (#[outer] ++ args)))))
      (mkLambda `x .default number (mkLambda `y .default number (mkAppN (mkConst ``line_iff) (#[outer, outerNum] ++ args))))
  -- The file: what it falls under, and its bytes.
  if written then
    let some (file, (says, said), its, script) := script | failed w
    define (name "byte_layout") (mkConst ``ByteLayout) (mkAppN (mkConst ``ByteLayout.mk) (#[script.within, script.at', script.worth, script.placeRests, script.placeSets, script.worthRests, script.worthSets].map toExpr))
    let layout := mkConst (name "byte_layout")
    if parted then
      theorem' "file_falls" (holds (mkApp2 (mkConst ``andb) (mkApp (mkConst ``Cond.fit) (toExpr says)) (mkApp4 (mkConst ``caseHere) width listed (toExpr says) (toExpr file)))) sure
      theorem' "in_order" (holds (mkApp2 (mkConst ``inOrder) listed (toExpr its))) sure
      let told ← runEach "has_bytes" fun p a => mkAppN (mkConst ``bytesIn) #[width, modelOf a, p, readOf p a, layout, toExpr file, mkApp (mkConst ``Piece.bytes) a, mkApp (mkConst ``Piece.start) a]
      byOne "bytes" (mkAppN (mkConst ``pieces_file) #[width, listed, fine, layout, toExpr file, toExpr says, toExpr its, mkConst (name "file_falls"), mkConst (name "in_order"), told])
    else
      let args := #[model, layout, toExpr file, toExpr says, toExpr its]
      theorem' "has_bytes" (holds (mkAppN (mkConst ``hasBytes) args)) sure
      byOne "bytes" (mkAppN (mkConst ``has_bytes_told) (#[model, formed] ++ args.extract 1 5 ++ #[mkConst (name "has_bytes")]))
    let bytesType ← liftTermElabM (Meta.inferType (mkConst (name "bytes")))
    let some (p, q) := bytesType.and? | failed w
    theorem' "file_in_model" (mkApp (denotation inner innerMeaning said) (toExpr file))
      (mkAppN (mkConst ``word_told) #[inner, innerNum, toExpr (said.depth + 1), toExpr says, toExpr said, sure, toExpr file, mkApp3 (mkConst ``And.left) p q (mkConst (name "bytes"))])
    theorem' "file" (mkForall `x .default element (mkApp2 (mkConst ``Iff) (mkApp (mkConst w) (.bvar 0)) (mkApp (denotation outer outerMeaning said) (.bvar 0))))
      (mkApp3 (mkConst ``said_denotation) outer outerNum (toExpr said))
  -- Each line of the model has the ends its morphism is declared with.
  let mut table : Decide.Trie (Cond × Cond) := .leaf
  for (r, k, both) in ends do
    let some ((x, y), (s, t)) := both | failed r
    table := table.insert k (x, y)
    let given ← liftTermElabM do
      Meta.withLocalDeclD `x element fun a => Meta.withLocalDeclD `y element fun c => Meta.withLocalDeclD `h (mkApp2 (mkConst r) a c) fun h => do
        let some (p, q) := (← Meta.whnf (mkApp2 (mkConst r) a c)).and? | throwError "[FAIL] code:not_certified / of:{r.said}"
        Meta.mkLambdaFVars #[a, c, h] (mkApp3 (mkConst ``And.left) p q h)
    byOne s!"ends_{k}" (mkAppN (mkConst ``ends_same) #[toExpr (max s.depth t.depth + 1), lines, mkConst r, toExpr x, toExpr y, toExpr s, toExpr t, sure, given])
  if parted then
    define (name "ends") (toTypeExpr (Decide.Trie (Cond × Cond))) (toExpr table)
    let of := mkConst (name "ends")
    theorem' "ends_fit" (holds (mkApp (mkConst ``fitEnds) of)) sure
    let told ← runEach "typed" fun p a => mkAppN (mkConst ``typedIn) #[width, modelOf a, p, readOf p a, of]
    byOne "lines_typed" (mkAppN (mkConst ``pieces_typed) #[width, listed, fine, of, mkConst (name "ends_fit"), told])
  else
    theorem' "typed" (holds (mkApp2 (mkConst ``typed) model (toExpr table))) sure
    byOne "lines_typed" (mkAppN (mkConst ``typed_told) #[model, formed, toExpr table, mkConst (name "typed")])
  -- The laws, so many at a time.
  let tallies := match division with | some v => v.tallies | none => {}
  let tallied := laws.zipIdx.filterMap fun (l, i) => (tallies[i]?).map (l, ·)
  let others := laws.zipIdx.filterMap fun (l, i) => if tallies.contains i then none else some l
  let sorted := others.filter (·.kind.isSome) ++ others.filter (·.kind.isNone)
  -- What is said of one is told of the model and of the world outside; `picked` is that it is told by it.
  let conclude (l : Certified) (id : Nat) (picked : Expr) : CommandElabM Unit := do
    let law := toExpr l.law
    let (s, t) := l.said
    let depth := toExpr (max s.depth t.depth + 1)
    let shown (all : Bool) := statement all inner innerMeaning l.said
    match l.some' with
    | none =>
      let proof := mkAppN (mkConst ``all_told) #[inner, innerNum, depth, toExpr l.kind, law, toExpr s, toExpr t, sure, picked]
      let both ← liftTermElabM (Meta.inferType proof)
      let some (p, q) := both.and? | failed l.name
      theorem' s!"holds_{id}" (shown true) (mkApp3 (mkConst ``And.left) p q proof)
      if l.law.case.isSome then
        theorem' s!"case_{id}" (shown false) (.app (mkApp3 (mkConst ``And.right) p q proof) sure)
    | some (a, c) =>
      theorem' s!"holds_{id}" (shown false) (mkAppN (mkConst ``some_told) #[inner, innerNum, depth, toExpr l.kind, toExpr a, toExpr c, toExpr s, toExpr t, toExpr (l.law.case.getD 0), sure, picked])
    -- The law itself says the same of the world outside.
    let all := l.some'.isNone
    if env.contains l.name then
      theorem' s!"law_{id}" (mkApp2 (mkConst ``Iff) (mkConst l.name) (statement all outer outerMeaning l.said))
        (mkAppN (mkConst (if all then ``all_denotation else ``some_denotation)) #[outer, outerNum, toExpr s, toExpr t])
  for i in [0:(sorted.size + lawsAtOnce - 1) / lawsAtOnce] do
    let part := sorted.extract (i * lawsAtOnce) ((i + 1) * lawsAtOnce)
    let of (k : Option Nat) : List Law := (part.filter (·.kind == k)).toList.map (·.law)
    let kinds := (part.toList.filterMap (·.kind)).eraseDups
    let (kindly, numbers) := (kinds.foldl (init := Decide.Trie.leaf) fun t k => t.insert k k, of none)
    -- The laws of one kind are told once, by a name: each of them is told with all of its kind, and to go through these for each would grow with the square of how many there are.
    let laws' := mkApp (mkConst ``List [.zero]) (mkConst ``Law)
    let mut listsOf : List (Option Nat × Expr) := []
    let whole := kinds.map fun k => (k, toExpr (of (some k)))
    for (k, l) in whole do
      let n := name (if fault matches some .law | some .case then s!"these_{i}_{k}_fault" else s!"these_{i}_{k}")
      define n laws' l
      listsOf := (some k, mkConst n) :: listsOf
    let numbers' := toExpr numbers
    -- What the kernel runs has them as they stand: a name would be looked up again at each thing of the model.
    let these := name (if fault matches some .law | some .case then s!"laws_{i}_fault" else s!"laws_{i}")
    let inFull := trieExpr laws' (kindly.map fun k => (whole.lookup k).getD numbers')
    define these (toTypeExpr (Decide.Trie (List Law))) inFull
    let run := mkConst these
    let own := name s!"passes_{i}"
    -- What the laws say of the world of the model, by `passes_told`.
    if parted then
      theorem' s!"cases_{i}" (holds (mkApp3 (mkConst ``casesIn) width listed run)) sure
      let passed ← runEach s!"passes_{i}" fun p a => mkAppN (mkConst ``passesIn) #[width, modelOf a, p, shownOf a, inFull]
      byOne s!"told_{i}" (mkAppN (mkConst ``pieces_laws) #[width, listed, fine, run, mkConst (name s!"cases_{i}"), passed])
    else
      theorem' s!"passes_{i}" (holds (mkApp3 (mkConst ``passes) model inFull numbers')) sure
      byOne s!"told_{i}" (mkAppN (mkConst ``passes_told) #[model, run, numbers', formed, mkConst own])
    let told := mkConst (name s!"told_{i}")
    let mut places : Std.HashMap (Option Nat) Nat := {}
    for (l, j) in part.zipIdx do
      let at' := places.getD l.kind 0
      places := places.insert l.kind (at' + 1)
      let its := (listsOf.lookup l.kind).getD numbers'
      let some' (type e : Expr) := mkApp2 (mkConst ``Option.some [.zero]) type e
      let same (type e : Expr) := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkApp (mkConst ``Option [.zero]) type) (some' type e)
      let law := toExpr l.law
      let picked := match l.kind with
        | some k => mkAppN (mkConst ``told_kind) #[inner, run, numbers', told, toExpr k, toExpr at', its, law, same (mkApp (mkConst ``List [.zero]) (mkConst ``Law)) its, same (mkConst ``Law) law]
        | none => mkAppN (mkConst ``told_number) #[inner, run, numbers', told, toExpr at', law, same (mkConst ``Law) law]
      conclude l (i * lawsAtOnce + j) picked
  for ((l, r, most), i) in tallied.zipIdx do
    let .most n _ u c := l.law.says | failed l.name
    let (k, most, rel, u, c, s, case) := (toExpr (l.kind.getD 0), toExpr most, toExpr r, toExpr u, toExpr c, toExpr l.law.subject, toExpr l.law.case)
    let own := #[k, toExpr n, rel, u, c, s, case, most]
    theorem' s!"tally_{i}" (holds (mkAppN (mkConst ``tallied) #[width, listed, k, toExpr n, c, s, case, most])) sure
    let counted ← runEach s!"counts_{i}" fun p a => mkAppN (mkConst ``countsIn) #[width, modelOf a, p, readOf p a, k, rel, u, c, mkApp4 (mkConst ``List.getD [.zero]) (mkConst ``Nat) most p (toExpr 0)]
    conclude l (sorted.size + i) (mkAppN (mkConst ``pieces_most) (#[width, listed, fine] ++ own ++ #[mkConst (name s!"tally_{i}"), counted]))
  return (left, vacuous, if pieces.isEmpty then bytes.size else pieces.foldl (fun m v => max m v.bytes.length) 0)

/-- Of each fault, where the kernel refuses it. One that is not refused, or not where it is to be, is told as such. -/
def refusals (w : Name) (d : PartialModel) (facts : Array Record) (lines : Name × Name × Name) (bytes : Array (Nat × Nat)) : CommandElabM Unit := do
  let atOnce := bytes.size / 2
  discard <| certify w d facts (some lines) bytes (atOnce := atOnce)
  let env ← getEnv
  for (n, m, wanted, atOnce) in faults.map (fun (n, m, t) => (n, m, t, bytesAtOnce)) ++ faultsOfParts.map fun (n, m, t) => (s!"parts.{n}", m, t, atOnce) do
    let refused ← IO.mkRef none
    let said ← try discard <| certify w d facts (some lines) bytes (some m) (some refused) atOnce; pure "" catch e => e.toMessageData.toString
    let found := (← refused.get).getD "none"
    setEnv env
    if found.startsWith "none" || !found.startsWith wanted then logError m!"[FAIL] fault:{n} / refused_at:{found}{if said.isEmpty then "" else s!" / said:{said}"}"
    else logInfo m!"[OK] fault:{n} / refused_at:{found}"

/-- Those of these that can come to bear on one of what is asked. What a case for it need not have, it can be without, and then the others hold in it: they are in no
proof of it, and need not be looked at where a case is built. One that is not put in the form of the tableau is kept. -/
def reachableFor (facts : Array Record) (asked : List Target) : CommandElabM (Array Record) := do
  let env ← getEnv
  let b : Book := entries.getState env
  let build : StateM Codes (Option (List Cond) × Array (Option (Cond × Cond))) := do
    let cs ← asked.mapM fun t => (b.translationOf t : OptionT (StateM Codes) _)
    let laws ← facts.mapM fun r => do
      if !r.what.all || r.what.denied then return none
      (do return (← b.translationOf r.what.subject, ← b.translationOf r.what.says) : OptionT (StateM Codes) _)
    return (cs.mapM id, laws)
  let ((some cs, laws), _) := build.run { kinds := b.objectsIn env } | return facts
  -- Of one that is not put in that form it is not known what it brings.
  if laws.any (·.isNone) then return facts
  let kept := Laws.reachable (laws.filterMap id) (cs.foldr .both .top)
  return kept.map (facts[·]!)

/-- Of how many of these it is proved that they hold in the model though the statement does not, and of which it is not; the kernel has looked at it. -/
def countermodel (facts : Array Record) (s : Statement) (d : PartialModel) : CommandElabM (Option (Nat × Array Name)) := do
  let env ← getEnv
  let b : Book := entries.getState env
  let sight := b.sight
  let name := `Cscl.Refuted.case
  let some case := (b.against s).find? fun t => (List.range d.elements.size).any fun i => sight.counts d t i [] == some true | return none
  let there : Record := { name, what := { norm := false, all := false, denied := false, subject := case, says := .word (sight.head case) } }
  let told ← try some <$> certify `Cscl.Refuted d (facts.push there) none #[] catch _ => pure none
  setEnv env
  let some (left, _) := told | return none
  return if left.contains name then none else some (facts.size - left.size, left)

/-- What of a countermodel the kernel has seen, as it is told. -/
def certifiedIn (n : Nat) (left : Array Name) : String :=
  s!" / certified_laws:{n}{if left.isEmpty then "" else s!" / uncertified:[{", ".intercalate (left.toList.map (·.said))}]"}"

end Cscl
