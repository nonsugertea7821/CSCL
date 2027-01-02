import Evidence.Model.Propagator

/-! Takes a concept and gives a model with a thing of it; takes two and gives one with a thing of the first that is not of the second. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- How many things it speaks of, one within the other. -/
partial def Target.things : Target → Nat
  | .con _ ds => ds.foldl (fun n (.mk _ _ _ t) => n + t.things) 1
  | _ => 0

/-- Why there is one `A` only where there is one `B`. `goes`: each `A` goes to a `B`; `back`: to each thing goes one only; `with'`: what is gone to
lies where what goes to it does. What `B` is made of is not looked at: of the next thing only this is asked, that there is one. -/
theorem single_before {P F : Type} (lies : P → F → Prop) (next : P → P → Prop) (A B : P → Prop) (back : ∀ x y z, next x z → next y z → x = y)
    (with' : ∀ x z f, next x z → lies x f → lies z f) (goes : ∀ x, A x → ∃ z, next x z ∧ B z)
    (one : ∀ f x y, B x → B y → lies x f → lies y f → x = y) : ∀ f x y, A x → A y → lies x f → lies y f → x = y := by
  intro f x y hx hy lx ly
  obtain ⟨u, xu, bu⟩ := goes x hx
  obtain ⟨v, yv, bv⟩ := goes y hy
  have e := one f u v bu bv (with' x u f xu lx) (with' y v f yv ly)
  exact back x y v (e ▸ xu) yv

/-- Why there is one that ends it only: each such has the one place there is for it. -/
theorem single_last {P F : Type} (lies ends : P → F → Prop) (B : P → Prop) (told : ∀ x f, B x → lies x f → ends x f)
    (one : ∀ f x y, ends x f → ends y f → x = y) : ∀ f x y, B x → B y → lies x f → lies y f → x = y :=
  fun f x y bx b' lx ly => one f x y (told x f bx lx) (told y f b' ly)

/-- The rules by which `Sight.single` can answer at all, with their places: one that says of all that there is one at most, or one that tells of
something by what else goes to it. How many these are does not grow with a program, so they are chosen once and not at every question. -/
def Sight.singling (b : Sight) (rules : List (Target × List Dif)) : List ((Target × List Dif) × Nat) := rules.zipIdx.filter fun ((s, ds), _) =>
  (b.isWord s && ds.any fun (.mk q ..) => q.bounds.2.any (· ≤ 1)) || ds.any fun
    | .mk q _ _ (.con _ [.mk q' _ true (.outer 1 _)]) | .mk q _ false (.con _ [.mk q' _ true (.con _ [.mk _ _ _ (.outer 2 _)])]) => 0 < q.bounds.1 && q'.bounds == (1, none)
    | _ => false

/-- Does it follow from the rules that one `t` at most goes to each thing by `r`? By `single_before` and `single_last`, whose premises have to be told by
the rules as they stand. Given is by which rules. `numbered`: what `Sight.singling` chooses of them. -/
partial def Sight.single (b : Sight) (numbered : List ((Target × List Dif) × Nat)) (r : Name) (t : Target) : Option (List Nat) := do
  -- "Every piece is a piece which at most one piece precedes", said of all that there are.
  let oneAt (r : Name) (u : Bool) : Option Nat := do
    let (x, y) ← b.ends[r]?
    let g := (b.flat (.word (if u then y else x))).1
    (numbered.find? fun ((s, ds), _) => b.isWord s && (b.flat s).1 == g && ds.any fun (.mk q r' u' w) => r == r' && u == u' && q.bounds.2.any (· ≤ 1) && b.isWord w).map (·.2)
  let same (x y : Dif) := (Target.con .anonymous [x]).beq (.con .anonymous [y])
  let home ← oneAt r false
  -- What is gone to lies where what goes to it does.
  let beside (m : Name) (u : Bool) : Option Nat := (numbered.find? fun ((s, ds), _) =>
    (match (b.flat s).2 with | [.mk q m' u' w] => m == m' && u' == !u && q.bounds == (1, none) && b.isWord w | _ => false) && ds.any fun
      | .mk q r' false (.con _ [.mk q' r'' true (.con _ [.mk q'' m' u' (.outer 2 _)])]) =>
        r == r' && r == r'' && m == m' && u == u' && 0 < q.bounds.1 && q'.bounds == (1, none) && q''.bounds == (1, none)
      | _ => false).map (·.2)
  let rec go (deep : Nat) (t : Target) : Option (List Nat) := do
    let (_, has) := b.flat t
    guard (deep != 0 && !t.tiedOut)
    let told := numbered.findSome? fun ((s, ds), k) => if b.isWord s && ds.any (fun (.mk q r' u' t') =>
      r == r' && u' && q.bounds.2.any (· ≤ 1) && (b.flat t').1 == (b.flat t).1 && (b.flat t').2.all fun x => has.any (same x)) then some [k] else none
    let last (_ : Unit) := numbered.findSome? fun ((s, ds), k) => do
      guard ((b.flat s).1 == (b.flat t).1 && (b.flat s).2.all fun x => has.any (same x) || match x with
        | .mk q r' false w => r == r' && q.bounds == (1, none) && b.isWord w | _ => false)
      let e ← ds.findSome? fun
        | .mk q e v (.con _ [.mk q' r' true (.outer 1 _)]) => if 0 < q.bounds.1 && r == r' && q'.bounds == (1, none) then oneAt e !v else none
        | _ => none
      return [k, e]
    let before (_ : Unit) := has.findSome? fun (.mk q m u t') => do
      guard (0 < q.bounds.1 && !b.isWord t' && !b.isGiven m)
      let (back, with') := (← oneAt m !u, ← beside m u)
      return back :: with' :: (← go (deep - 1) t')
    (told.orElse last).orElse before
  return (home :: (← go 10000 t)).eraseDups

/-- What a law says of the other end as well, as nothing else can stand at it: a rule of its own. -/
def Book.inferredFrom (b : Book) (sight : Sight) (s : Target) (ds : List Dif) : List (Target × List Dif) :=
  if !sight.isWord s then [] else ds.flatMap fun (.mk q r u t) => match t with
    | .con _ es => if q.bounds.1 == 0 || !(b.flat t).2.all (fun x => es.any fun y => (Target.con .anonymous [x]).beq (.con .anonymous [y])) then [] else es.filterMap fun e@(.mk q' r' u' t') =>
        if r == r' && u' == !u && q'.bounds.2 == some 1 && sight.isWord t' && (b.flat t').1 == (b.flat s).1 then some (.word (b.flat t).1, [e]) else none
    | _ => []

/-- The lines of which the rules allow one at each thing. -/
def Book.singleLines (b : Book) (rules : List (Target × List Dif)) : Std.HashSet (Name × Bool) :=
  Std.HashSet.ofList (rules.flatMap fun ((_, ds) : Target × List Dif) => ds.filterMap fun ((.mk q r u t) : Dif) => if b.isWord t && q.bounds.2 == some 1 then some (r, u) else none)

/-- The rules as a model is built by them: with what else they come to, and laid out. It is the same for all that is asked of the same rules. -/
structure CompiledRules where
  /-- What they were compiled from. -/
  source : List (Target × List Dif)
  rules : List (Target × List Dif)
  sight : Sight
  /-- The lines of which the rules allow one at each thing. -/
  single : Std.HashSet (Name × Bool)
  /-- How long what one rule writes out is. -/
  long : Nat

/-- `lacks`: what is told to be lacking works like a rule for that one thing. -/
def Book.compile (b : Book) (sight : Sight) (rules : List (Target × List Dif)) (lacks : List (Target × List Dif) := []) (branching : Bool := false) : CompiledRules :=
  let source := rules
  let single := b.singleLines rules
  -- "Every register is coded as a number as which at most one register is coded": as nothing but registers is, that is told of the number.
  let rules := rules ++ rules.flatMap fun (s, ds) => b.inferredFrom sight s ds
  let most : List (Name × Bool × Target) := rules.flatMap fun ((_, ds) : Target × List Dif) => ds.filterMap fun ((.mk q r u t) : Dif) => if q.bounds.2 == some 1 then some (r, u, t) else none
  let plain : List (Name × Bool) := most.filterMap fun (r, u, t) => if sight.isWord t then some (r, u) else none
  let b : Sight := { sight with
    one := Std.HashSet.ofList plain
    once := (most.filter fun (_, _, t) => !sight.isWord t && (match t with | .word _ | .con .. => true | _ => false)).toArray }
  let rules := rules ++ lacks
  let b := b.sorted rules
  -- Of what is told by where it lies, there may be one only by what the rules tell of its neighbours: then it need not be told.
  let singling := if branching then [] else b.singling rules
  let further := if branching then [] else rules.flatMap fun (_, ds) => ds.filterMap fun (.mk _ _ _ t) => match t with
    | .con g es => es.findSome? fun e => match e with
      | .mk .some r false (.con _ [.mk .some r' true (.outer 2 _)]) =>
        let t := Target.con g (es.filter fun x => !(Target.con g [x]).beq (.con g [e]))
        if r == r' && (b.kindOf t r true).isNone && (b.single singling r t).isSome then some (r, true, t) else none
      | _ => none
    | _ => none
  let b := { b with once := b.once ++ further.toArray }
  -- What one rule writes out is built in as many steps as it is long: they are given beside those for what is chosen.
  let long := rules.foldl (fun m (_, ds) => ds.foldl (fun m (.mk _ _ _ t) => max m t.things) m) 0
  { source, rules, sight := b, single, long }

/-- One model with a thing of each concept, the first of them first: the ends of each line are of the concepts the morphism goes
between, and by counting each thing falls under its concept. `sight` and `rules` are those of the words written out: looked up once, not at every turn and not for every model. -/
def Book.findModelBy (b : Book) (sight : Sight) (ss : List Target) (rules : List (Target × List Dif)) (branching fresh : Bool := false) (steps : Nat := 200) (apart : Bool := false) (bound : Option Nat := none) (traced : Bool := false) (more : Nat := 0) (blocking : Bool := false) (partway : Bool := false) (since : Option Snapshot := none) (compiled : Option CompiledRules := none) : Option PartialModel := do
  guard (!ss.any b.numeric)
  let ss := ss.map b.deep
  let single := (compiled.map (·.single)).getD (b.singleLines rules)
  let ss := ss.map (Target.joined fun r u => single.contains (r, u))
  let lacks := ss.filterMap fun s =>
    let (g, ds) := b.flat s
    let (lack, has) := ds.partition fun (.mk q _ _ t) => q == .no && !b.isWord t
    if lack.isEmpty then none else some (.con g has, lack)
  let { rules, sight := b', long, .. } := match compiled, lacks with
    | some c, [] => c
    | _, _ => b.compile sight rules lacks branching
  let b := b'
  -- For a thing that is told at length there is as much to make, and for what is told of it by laws: `more`.
  let asked := ss.foldl (fun n s => n + s.things) more
  let (d, own) ← ss.foldlM (init := (({ apart, blocking, strict := !branching, traced, reach := b.reaches.foldl max 1 } : PartialModel), ([] : List (Target × Nat)))) fun (d, own) s => do
    let (d, i) := d.add (.thing (b.flat s).1)
    return (← b.construct s i [] d branching fresh rules, (s, i) :: own)
  -- What was built before can be gone on from, if the rules it came by are all among these.
  let d := match since with | some s => { toSnapshot := s } | none => d
  -- What a program does over and over could be written out without end: more than so many things are not told by what is asked.
  let most := 2000 + 2 * (d.elements.size + more) + 10 * long
  let d := if branching then b.branch rules d (steps + 2 * long) fresh most else b.propagateMaking rules d (60 + long + 2 * asked) (some (bound.getD (2 * most)))
  -- What is gone on from is looked at where it comes to its end.
  if partway then return d
  -- A number that is not told of stands for all others.
  let most := d.elements.foldl (fun m s => match s with | .number n => max m n | .thing _ => m) 0
  let (d, _) := d.add (.number (most + 1))
  let ends ← (List.range d.elements.size).allM fun i => (d.at' i).allM fun (r, u, j) => do
    if u then return true
    let (x, y) ← b.ends[r]?
    return (← b.counts d (.word x) i []) && (← b.counts d (.word y) j [])
  guard ends
  let e := d.numbered
  guard (← own.allM fun (s, i) => b.counts e s i [])
  return d

/-- The rules that can have something to tell in a model of these: a thing is only made of a concept that one of them, a rule that speaks
of such a thing, or an end of a morphism in them names. What else is laid down does not add to the search. Rules for numbers always stay. -/
def Book.rulesFor (b : Book) (ss : List Target) (rules : List (Target × List Dif)) : List (Target × List Dif) := Id.run do
  let laid := rules.toArray
  let mut of : Std.HashMap Name (List Nat) := {}
  let mut taken := Array.replicate laid.size false
  let mut left := ss.foldr Target.wordsIn []
  for h : k in [0:laid.size] do
    let (s, ds) := laid[k]
    if b.numeric s then
      taken := taken.set! k true
      left := s.wordsIn (ds.foldr Dif.wordsIn left)
    else of := of.alter (b.flat s).1 fun l => some (k :: l.getD [])
  let mut seen : Std.HashSet Name := {}
  repeat
    let n :: rest := left | break
    left := rest
    if seen.contains n then continue
    seen := seen.insert n
    if let some e := b.entry? n then
      if let some (g, ds) := e.form then left := g :: ds.foldr Dif.wordsIn left
      if let some (x, y) := e.ends then left := x :: y :: left
    for k in of.getD n [] do
      unless taken[k]! do
        taken := taken.set! k true
        left := laid[k]!.1.wordsIn (laid[k]!.2.foldr Dif.wordsIn left)
  return (rules.zip taken.toList).filterMap fun (r, t) => if t then some r else none

def Book.findModelOf (b : Book) (ss : List Target) (rules : List (Target × List Dif) := []) (branching fresh : Bool := false) (steps : Nat := 200) (apart : Bool := false) (bound : Option Nat := none) (more : Nat := 0) (blocking : Bool := false) : Option PartialModel :=
  b.findModelBy b.roots.sight ss ((b.rulesFor ss rules).map fun (s, ds) => (b.deep s, ds.map b.deepDif)) branching fresh steps apart bound (more := more) (blocking := blocking)

def Book.findModel (b : Book) (s : Target) (rules : List (Target × List Dif) := []) (branching fresh : Bool := false) (steps : Nat := 200) (apart : Bool := false) (bound : Option Nat := none) (more : Nat := 0) (blocking : Bool := false) : Option (PartialModel × Nat) :=
  (b.findModelOf [s] rules branching fresh steps apart bound more blocking).map (·, 0)

/-- What to build for a thing that is `s` and not `t`. -/
def Book.denying (b : Book) (s t : Target) (denied : Bool := false) : List Target :=
  if denied then [s] else s :: ((b.flat t).2.flatMap Dif.denials).map fun d => match s with
    | .word g => .con g [d] | .con g ds => .con g (ds ++ [d]) | t => t

/-- Is there a model in which a thing is `s` and not `t`, and what is laid down holds? `true` settles it; `false` says nothing. -/
def Book.modelApart (b : Book) (s t : Target) (laid : PartialModel → Option Bool := fun _ => some true) (rules : List (Target × List Dif) := []) (plain : Bool := false) : Option PartialModel :=
  (if plain then [s] else b.denying s t).findSome? fun x => (if plain then [false] else [false, true]).findSome? fun fresh =>
    (b.findModel x rules (branching := true) (fresh := fresh)).bind fun (d, i) => do if !(← b.sight.counts d t i []) && (← laid d) then some d else none

def Book.hasModelApart (b : Book) (s t : Target) (laid : PartialModel → Option Bool := fun _ => some true) (rules : List (Target × List Dif) := []) (plain : Bool := false) : Bool :=
  (b.modelApart s t laid rules plain).isSome

end Cscl
