import Evidence.Model.Drawer

/-! Takes a concept and gives a drawing with a thing of it; takes two and gives one with a thing of the first that is not of the second. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- One drawing with a thing of each concept, the first of them first: the ends of each line are of the concepts the morphism goes
between, and by counting each thing falls under its concept. `sight` and `rules` are those of the words written out: looked up once, not at every turn and not for every drawing. -/
def Book.drawingBy (b : Book) (sight : Sight) (ss : List Target) (rules : List (Target × List Dif)) (grown fresh : Bool := false) (steps : Nat := 200) (apart : Bool := false) (bound : Option Nat := none) : Option Drawing := do
  guard (!ss.any b.numeric)
  let ss := ss.map b.deep
  let one (r : Name) (u : Bool) := rules.any fun (_, ds) => ds.any fun (.mk q r' u' t) => r == r' && u == u' && b.isWord t && q.bounds.2 == some 1
  let ss := ss.map (Target.joined one)
  let most : List (Name × Bool × Target) := rules.flatMap fun ((_, ds) : Target × List Dif) => ds.filterMap fun ((.mk q r u t) : Dif) => if q.bounds.2 == some 1 then some (r, u, t) else none
  let plain : List (Name × Bool) := most.filterMap fun (r, u, t) => if sight.isWord t then some (r, u) else none
  let b : Sight := { sight with
    one := Std.HashSet.ofList plain
    once := (most.filter fun (_, _, t) => !sight.isWord t && (match t with | .word _ | .con .. => true | _ => false)).toArray }
  -- What is told to be lacking works like a rule for that one thing.
  let rules := rules ++ ss.filterMap fun s =>
    let (g, ds) := b.flat s
    let (lack, has) := ds.partition fun (.mk q _ _ t) => q == .no && !b.isWord t
    if lack.isEmpty then none else some (.con g has, lack)
  let b := b.sorted rules
  let (d, own) ← ss.foldlM (init := (({ apart, strict := !grown } : Drawing), ([] : List (Target × Nat)))) fun (d, own) s => do
    let (d, i) := d.add (.thing (b.flat s).1)
    return (← b.draw s i [] d grown fresh rules, (s, i) :: own)
  let d := if grown then b.grow rules d steps fresh (2000 + 2 * d.spots.size) else b.fillMaking rules d (most := bound)
  -- A number that is not told of stands for all others.
  let most := d.spots.foldl (fun m s => match s with | .number n => max m n | .thing _ => m) 0
  let (d, _) := d.add (.number (most + 1))
  let ends ← (List.range d.spots.size).allM fun i => (d.at' i).toList.allM fun (r, u, j) => do
    if u then return true
    let (x, y) ← b.ends[r]?
    return (← b.counts d (.word x) i []) && (← b.counts d (.word y) j [])
  guard (ends && (← own.allM fun (s, i) => b.counts d.numbered s i []))
  return d

def Book.drawingOf (b : Book) (ss : List Target) (rules : List (Target × List Dif) := []) (grown fresh : Bool := false) (steps : Nat := 200) (apart : Bool := false) (bound : Option Nat := none) : Option Drawing :=
  b.drawingBy b.roots.sight ss (rules.map fun (s, ds) => (b.deep s, ds.map b.deepDif)) grown fresh steps apart bound

def Book.drawing (b : Book) (s : Target) (rules : List (Target × List Dif) := []) (grown fresh : Bool := false) (steps : Nat := 200) (apart : Bool := false) (bound : Option Nat := none) : Option (Drawing × Nat) :=
  (b.bare.drawingOf [s] rules grown fresh steps apart bound).map (·, 0)

/-- What to draw for a thing that is `s` and not `t`. -/
def Book.denying (b : Book) (s t : Target) (denied : Bool := false) : List Target :=
  if denied then [s] else s :: ((b.flat t).2.flatMap Dif.denials).map fun d => match s with
    | .word g => .con g [d] | .con g ds => .con g (ds ++ [d]) | t => t

/-- Is there a drawing in which a thing is `s` and not `t`, and what is laid down holds? `true` settles it; `false` says nothing. -/
def Book.caseApart (b : Book) (s t : Target) (laid : Drawing → Option Bool := fun _ => some true) (rules : List (Target × List Dif) := []) (plain : Bool := false) : Option Drawing :=
  let b := b.bare
  (if plain then [s] else b.denying s t).findSome? fun x => (if plain then [false] else [false, true]).findSome? fun fresh =>
    (b.drawing x rules (grown := true) (fresh := fresh)).bind fun (d, i) => do if !(← b.sight.counts d t i []) && (← laid d) then some d else none

def Book.drawnApart (b : Book) (s t : Target) (laid : Drawing → Option Bool := fun _ => some true) (rules : List (Target × List Dif) := []) (plain : Bool := false) : Bool :=
  (b.caseApart s t laid rules plain).isSome

end Cscl
