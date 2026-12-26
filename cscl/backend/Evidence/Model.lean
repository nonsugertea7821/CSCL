import Meaning.Concept

/-! A drawing: things, numbers, and the lines between them. One in which all that is laid down holds shows that it can hold together. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

inductive Spot where | thing (root : Name) | number (n : Nat)
  deriving BEq, Inhabited

/-- Things, and for each the lines at it: the morphism, whether the thing is the end the line goes to, and the other thing. `none'`:
the lines of which it is told that there are none. `steps`: the ways a line was found by, each from a thing to its only neighbour. -/
structure Drawing where
  spots : Array Spot := #[]
  lines : Array (Array (Name × Bool × Nat)) := #[]
  none' : Std.HashSet (Nat × Name × Bool) := {}
  /-- Where as many lines are drawn as the rules allow: there is no other. -/
  whole : Std.HashSet (Nat × Name × Bool) := {}
  steps : Array (Name × Bool) := #[]
  /-- The same, where it is the only neighbour of its kind. -/
  kinds : Array (Name × Bool × Target) := #[]
  /-- Of which rule and which thing nothing is left to be asked, whatever more is drawn. -/
  done : Std.HashSet (Nat × Nat) := {}
  /-- The rules under which something came at some time. -/
  met : Std.HashSet Nat := {}
  /-- Numbers of which nothing is told yet but how they stand to those next to them: each stands for any, and gives way to one that is told. -/
  free : List Nat := []
  /-- When the lines of a morphism were last changed, things of a kind added, or everything; and when each rule was last looked at. -/
  clock : Nat := 1
  changed : Std.HashMap Name Nat := {}
  base : Nat := 0
  looked : Std.HashMap Nat Nat := {}
  /-- Two that have to be one are left as two: so it is seen what each was drawn for, where they cannot be one. -/
  apart : Bool := false
  /-- What is found is to be the only one by the rules: nothing is guessed from what happens to be drawn, as long as there is a way that is sure. -/
  strict : Bool := false

def Drawing.touch (d : Drawing) (r : Name) : Drawing := { d with clock := d.clock + 1, changed := d.changed.insert r (d.clock + 1) }
/-- Everything may have changed. -/
def Drawing.anew (d : Drawing) : Drawing := { d with clock := d.clock + 1, base := d.clock + 1 }
def Drawing.add (d : Drawing) (s : Spot) : Drawing × Nat :=
  let d := d.touch (match s with | .thing n => n | _ => .anonymous)
  ({ d with spots := d.spots.push s, lines := d.lines.push #[] }, d.spots.size)
def Drawing.at' (d : Drawing) (i : Nat) : Array (Name × Bool × Nat) := d.lines.getD i #[]
def Drawing.line (d : Drawing) (r : Name) (i j : Nat) : Drawing :=
  if (d.at' i).contains (r, false, j) then d
  else { d.touch r with lines := (d.lines.modify i (·.push (r, false, j))).modify j (·.push (r, true, i)) }
def Drawing.number (d : Drawing) (n : Nat) : Drawing × Nat := match d.spots.findIdx? (· == .number n) with
  | some j => (d, j)
  | none => d.add (.number n)
/-- A number that is not drawn: more than all that are. -/
def Drawing.unused (d : Drawing) : Nat := d.spots.foldl (fun m s => match s with | .number n => max m (n + 1) | .thing _ => m) 5
/-- How far from an open number those next to it can be. -/
def openSpan : Nat := 9
/-- A number that can be any. -/
def Drawing.any (d : Drawing) (above : Nat := 0) : Drawing × Nat :=
  let n := d.unused + 2 * openSpan
  { d with free := n :: d.free }.number (n + above)

/-- What is drawn as two is one: all lines at `j` are at `i` now. -/
def Drawing.join (d : Drawing) (i j : Nat) : Drawing :=
  if i == j then d else
  let goes (k : Nat) := if k == j then i else k
  let lines := d.lines.map fun l => l.map fun (r, u, k) => (r, u, goes k)
  let both := ((lines.getD i #[]) ++ (lines.getD j #[])).foldl (fun l x => if l.contains x then l else l.push x) #[]
  let lines := (lines.setIfInBounds i both).setIfInBounds j #[]
  { d.anew with spots := d.spots.setIfInBounds j (.thing .anonymous), done := {}, whole := {}
                lines := lines.map fun l => l.foldl (fun l x => if l.contains x then l else l.push x) #[]
                none' := d.none'.fold (fun l (k, x) => l.insert (goes k, x)) {} }

/-- Take two for one, if they can be: things of one kind; numbers, if one of them is still open. -/
def Drawing.unify (d : Drawing) (i j : Nat) : Option Drawing := do
  match ← d.spots[i]?, ← d.spots[j]? with
  | .thing r, .thing s => if r == s then return d.join (min i j) (max i j) else none
  | .number m, .number n =>
    let near (x : Nat) := d.free.find? fun f => x ≤ f + openSpan && f ≤ x + openSpan
    let (gone, base, stays) ← match near m, near n with
      | some f, some g => if f == g then none else some (m, f, n)
      | some f, none => some (m, f, n)
      | none, some g => some (n, g, m)
      | none, none => none
    -- Those next to it move with it.
    let group := (List.range d.spots.size).filterMap fun k => match d.spots.getD k (.thing .anonymous) with
      | .number x => if x ≤ base + openSpan && base ≤ x + openSpan then some (k, x) else none | .thing _ => none
    guard (group.all fun (_, x) => gone ≤ x + stays)
    let d := { d.anew with free := d.free.erase base, done := {} }
    return group.foldl (fun d (k, x) =>
      let new := x + stays - gone
      match d.spots.findIdx? (· == .number new) with
      | some y => d.join y k
      | none => { d with spots := d.spots.setIfInBounds k (.number new) }) d
  | _, _ => none

def Drawing.never (d : Drawing) (i : Nat) (r : Name) (u : Bool) : Drawing :=
  if d.none'.contains (i, r, u) then d else { d.touch r with none' := d.none'.insert (i, r, u) }

/-- The numbers that are drawn, and so many below and above each. -/
def Drawing.nearby (d : Drawing) (below above : Nat) : List Nat :=
  (d.spots.toList.flatMap fun | .number n => (List.range (below + above + 1)).filterMap (fun k => if below ≤ n + k then some (n + k - below) else none) | .thing _ => []).eraseDups

/-- With the numbers that come a few steps before those that are drawn: what comes how many steps after another is seen only where those
between are there. Where it takes more, nothing is said. -/
def Drawing.numbered (d : Drawing) : Drawing := (d.nearby 8 0).foldl (fun d n => (d.number n).1) d

/-- The lines of a drawing, each thing by its concept and its place among those of the concept. -/
def Drawing.told (d : Drawing) : List String :=
  let name (i : Nat) := match d.spots[i]? with
    | some (.thing g) => s!"{g.said}.{((List.range i).filter fun j => d.spots[j]? == some (Spot.thing g)).length + 1}"
    | some (.number n) => toString n
    | none => ""
  (List.range d.spots.size).flatMap fun i => (d.at' i).toList.filterMap fun (r, u, j) => if u then none else some s!"{r.said}({name i}, {name j})"

end Cscl
