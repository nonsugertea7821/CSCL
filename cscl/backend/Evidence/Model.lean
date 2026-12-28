import Meaning.Concept

/-! A partial model: things, numbers, and the lines between them. One in which all that is laid down holds shows that it can hold together. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

inductive ModelElement where | thing (root : Name) | number (n : Nat)
  deriving BEq, Inhabited

/-- Things, and for each the lines at it: the morphism, whether the thing is the end the line goes to, and the other thing. `none'`:
the lines of which it is told that there are none. `steps`: the ways a line was found by, each from a thing to its only neighbour. -/
structure Snapshot where
  elements : Array ModelElement := #[]
  lines : Array (Array (Name × Bool × Nat)) := #[]
  none' : Std.HashSet (Nat × Name × Bool) := {}
  /-- Where as many lines are built as the rules allow: there is no other. -/
  whole : Std.HashMap (Nat × Name × Bool) Nat := {}
  steps : Array (Name × Bool) := #[]
  /-- The same, where it is the only neighbour of its kind. -/
  kinds : Array (Name × Bool × Target) := #[]
  /-- Of which rule and which thing nothing is left to be asked, whatever more is built. -/
  done : Std.HashMap (Nat × Nat) Nat := {}
  /-- When two of them were last found to be one: anywhere, and at each thing or near it. Where two lines were, there may be one since: what
  was said to be done or whole before that is not so any more. -/
  unified : Nat := 0
  lost : Array Nat := #[]
  /-- The rules under which something came at some time. -/
  met : Std.HashSet Nat := {}
  /-- Those of them that told something which was not there yet. -/
  acted : Std.HashSet Nat := {}
  /-- The lines for which a thing was made, as there is at most one at each. -/
  made : Array (Name × Bool) := #[]
  /-- Numbers of which nothing is told yet but how they stand to those next to them: each stands for any, and gives way to one that is told. -/
  free : List Nat := []
  /-- When the lines of a morphism were last changed, things of a kind added, or everything; and when each rule was last looked at. -/
  clock : Nat := 1
  changed : Std.HashMap Name Nat := {}
  base : Nat := 0
  looked : Std.HashMap Nat Nat := {}
  /-- When something was last told at each thing or at one beside it; and when each rule was last looked at for these only. -/
  near : Array Nat := #[]
  /-- The same for what is two and three lines away, and how far away it is told: as far as a rule looks. -/
  wider : Array (Array Nat) := #[#[], #[]]
  reach : Nat := 1
  glanced : Std.HashMap Nat Nat := {}
  /-- When it was last looked whether two of them are one. -/
  joined : Nat := 0
  /-- What a thing is told to lack, and what is around it, where that is seen only when all else is told. -/
  barring : Array (Nat × Dif × List Nat) := #[]
  /-- When it was last looked what each rule has to have made; one that is made last has the odd number. -/
  sought : Std.HashMap Nat Nat := {}
  /-- The things by what they are, and how many of them were laid out so. -/
  sorts : Std.HashMap Name (Array Nat) := {}
  laid : Nat := 0
  /-- The things that have such a line, each since it got the first of them: a rule that asks for one has nothing to look for elsewhere. -/
  bearing : Std.HashMap (Name × Bool) (Array Nat) := {}
  /-- Two that have to be one are left as two: so it is seen what each was built for, where they cannot be one. -/
  apart : Bool := false
  /-- What is found is to be the only one by the rules: nothing is guessed from what happens to be built, as long as there is a way that is sure. -/
  strict : Bool := false

/-- `traced`: what was there before a rule first told something is kept, in `first`: from there it can be built again without that rule. -/
structure PartialModel extends Snapshot where
  traced : Bool := false
  first : Array (Nat × Snapshot) := #[]

def PartialModel.touch (d : PartialModel) (r : Name) : PartialModel := { d with clock := d.clock + 1, changed := d.changed.insert r (d.clock + 1) }
/-- Beside more than so many, one is not gone on from: a file is beside each of its bytes. What is right beside it is marked with more of them:
a command has two dozen lines, and what is told along a row of commands would otherwise be passed on by one only each time all is looked at. -/
def besideLimit : Nat := 16
def firstLimit : Nat := 64
/-- Something is told at `i`: it is marked, and so are those from which it is seen, each with how far away it is. -/
def PartialModel.mark (d : PartialModel) (i : Nat) : PartialModel := Id.run do
  let fit (l : Array Nat) := if l.size < d.elements.size then l ++ Array.replicate (d.elements.size - l.size) 0 else l
  let beside (k : Nat) : Array (Name × Bool × Nat) := let here := d.lines.getD k #[]; if here.size ≤ besideLimit then here else #[]
  let clock := d.clock
  let mut near := (fit d.near).setIfInBounds i clock
  let here := d.lines.getD i #[]
  let first := if here.size ≤ firstLimit then here else #[]
  for (_, _, j) in first do near := near.setIfInBounds j clock
  if d.reach ≤ 1 then return { d with near }
  let mut wider := d.wider.map fit
  for (_, _, j) in first do
    for (_, _, k) in beside j do
      wider := wider.modify 0 (·.setIfInBounds k clock)
      if 2 < d.reach then for (_, _, l) in beside k do wider := wider.modify 1 (·.setIfInBounds l clock)
  return { d with near, wider }
/-- When something was last told so far away from `i` or nearer. -/
def PartialModel.toldNear (d : PartialModel) (reach i : Nat) : Nat :=
  let one := d.near.getD i 0
  if reach ≤ 1 then one else
  let two := max one ((d.wider.getD 0 #[]).getD i 0)
  if reach == 2 then two else max two ((d.wider.getD 1 #[]).getD i 0)
/-- Everything may have changed. -/
def PartialModel.anew (d : PartialModel) : PartialModel := { d with clock := d.clock + 1, base := d.clock + 1 }
/-- What was said to be done near `i` may not be so any more. -/
def PartialModel.lose (d : PartialModel) (i : Nat) : PartialModel := Id.run do
  let clock := d.clock
  let beside (k : Nat) : Array (Name × Bool × Nat) := let here := d.lines.getD k #[]; if here.size ≤ besideLimit then here else #[]
  let mut lost := if d.lost.size < d.elements.size then d.lost ++ Array.replicate (d.elements.size - d.lost.size) 0 else d.lost
  lost := lost.setIfInBounds i clock
  -- Those right beside it have one line less, however many they are.
  for (_, _, j) in d.lines.getD i #[] do lost := lost.setIfInBounds j clock
  if d.reach ≤ 1 then return { d with lost }
  for (_, _, j) in beside i do
    for (_, _, k) in beside j do
      lost := lost.setIfInBounds k clock
      if 2 < d.reach then for (_, _, l) in beside k do lost := lost.setIfInBounds l clock
  return { d with lost }
/-- Is this rule done at this thing? `close`: what was found to be one far away is not looked at. -/
def PartialModel.isDone (d : PartialModel) (k i : Nat) (close : Bool) : Bool :=
  match d.done[(k, i)]? with | some t => (if close then d.lost.getD i 0 else d.unified) ≤ t | none => false
def PartialModel.isWhole (d : PartialModel) (i : Nat) (r : Name) (u : Bool) : Bool := match d.whole[(i, r, u)]? with | some t => d.lost.getD i 0 ≤ t | none => false
def PartialModel.add (d : PartialModel) (s : ModelElement) : PartialModel × Nat :=
  let d := d.touch (match s with | .thing n => n | _ => .anonymous)
  (({ d with elements := d.elements.push s, lines := d.lines.push #[] } : PartialModel).mark d.elements.size, d.elements.size)
def PartialModel.at' (d : PartialModel) (i : Nat) : Array (Name × Bool × Nat) := d.lines.getD i #[]
/-- Is there such a line among them, from the one at `k` on? -/
def lineFrom (l : Array (Name × Bool × Nat)) (r : Name) (u : Bool) (k : Nat) : Bool :=
  if h : k < l.size then match l[k] with
    | (r', u', _) => if u' == u && r' == r then true else lineFrom l r u (k + 1)
  else false
/-- `i` is about to get such a line. -/
def PartialModel.bears (d : PartialModel) (i : Nat) (r : Name) (u : Bool) : PartialModel :=
  if lineFrom (d.at' i) r u 0 then d else
  let m := d.bearing
  let d := { d with bearing := {} }
  { d with bearing := m.alter (r, u) fun l => some ((l.getD #[]).push i) }
def PartialModel.line (d : PartialModel) (r : Name) (i j : Nat) : PartialModel :=
  if (d.at' i).contains (r, false, j) then d
  else
  let d := (d.bears i r false).bears j r true
  (({ d.touch r with lines := (d.lines.modify i (·.push (r, false, j))).modify j (·.push (r, true, i)) } : PartialModel).mark i).mark j
def PartialModel.number (d : PartialModel) (n : Nat) : PartialModel × Nat := match d.elements.findIdx? (· == .number n) with
  | some j => (d, j)
  | none => d.add (.number n)
/-- A number that is not built: more than all that are. -/
def PartialModel.unused (d : PartialModel) : Nat := d.elements.foldl (fun m s => match s with | .number n => max m (n + 1) | .thing _ => m) 5
/-- How far from an open number those next to it can be. -/
def openSpan : Nat := 9
/-- A number that can be any. -/
def PartialModel.any (d : PartialModel) (above : Nat := 0) : PartialModel × Nat :=
  let n := d.unused + 2 * openSpan
  { d with free := n :: d.free }.number (n + above)

/-- What is built as two is one: all lines at `j` are at `i` now. Only these two and what is beside `j` are changed. -/
def PartialModel.join (d : PartialModel) (i j : Nat) : PartialModel :=
  if i == j then d else
  let goes (k : Nat) := if k == j then i else k
  let once (l : Array (Name × Bool × Nat)) := l.foldl (fun l (r, u, k) => let x := (r, u, goes k); if l.contains x then l else l.push x) #[]
  let there := d.at' j
  let d := there.foldl (fun d (r, u, _) => d.bears i r u) d
  let both := once (d.at' i ++ there)
  let lines := there.foldl (fun ls (_, _, k) => if k == i || k == j then ls else ls.modify k once) d.lines
  let lacks := d.none'.fold (fun l (k, r, _) => if k == j then r :: l else l) []
  let clock := d.clock + 1
  -- Only what is near them can see it: to look at all again each time would grow with how many there are and how often it is done.
  let changed := (there.toList.map (fun (x : Name × Bool × Nat) => x.1) ++ lacks ++ [match d.elements[j]? with | some (.thing n) => n | _ => .anonymous]).foldl (fun m (r : Name) => m.insert r clock) d.changed
  let d : PartialModel := { d with
    clock, changed, unified := clock, elements := d.elements.setIfInBounds j (.thing .anonymous)
    lines := (lines.setIfInBounds i both).setIfInBounds j #[]
    barring := if d.barring.isEmpty then d.barring else d.barring.map fun (k, e, out) => (goes k, e, out.map goes)
    none' := if lacks.isEmpty then d.none' else d.none'.fold (fun l (k, x) => l.insert (goes k, x)) {} }
  (d.mark i).lose i

/-- Take two for one, if they can be: things of one kind; numbers, if one of them is still open. -/
def PartialModel.unify (d : PartialModel) (i j : Nat) : Option PartialModel := do
  match ← d.elements[i]?, ← d.elements[j]? with
  | .thing r, .thing s => if r == s then return d.join (min i j) (max i j) else none
  | .number m, .number n =>
    let near (x : Nat) := d.free.find? fun f => x ≤ f + openSpan && f ≤ x + openSpan
    let (gone, base, stays) ← match near m, near n with
      | some f, some g => if f == g then none else some (m, f, n)
      | some f, none => some (m, f, n)
      | none, some g => some (n, g, m)
      | none, none => none
    -- Those next to it move with it.
    let group := (List.range d.elements.size).filterMap fun k => match d.elements.getD k (.thing .anonymous) with
      | .number x => if x ≤ base + openSpan && base ≤ x + openSpan then some (k, x) else none | .thing _ => none
    guard (group.all fun (_, x) => gone ≤ x + stays)
    let d := d.anew
    let d := { d with free := d.free.erase base, unified := d.clock, lost := Array.replicate d.elements.size d.clock }
    return group.foldl (fun d (k, x) =>
      let new := x + stays - gone
      match d.elements.findIdx? (· == .number new) with
      | some y => d.join y k
      | none => { d with elements := d.elements.setIfInBounds k (.number new) }) d
  | _, _ => none

def PartialModel.never (d : PartialModel) (i : Nat) (r : Name) (u : Bool) : PartialModel :=
  if d.none'.contains (i, r, u) then d else ({ d.touch r with none' := d.none'.insert (i, r, u) } : PartialModel).mark i

/-- The numbers that are built, and so many below and above each. -/
def PartialModel.nearby (d : PartialModel) (below above : Nat) : List Nat :=
  let all := d.elements.toList.flatMap fun | .number n => (List.range (below + above + 1)).filterMap (fun k => if below ≤ n + k then some (n + k - below) else none) | .thing _ => []
  let (_, found) := all.foldl (init := (({} : Std.HashSet Nat), #[])) fun (seen, found) n => if seen.contains n then (seen, found) else (seen.insert n, found.push n)
  found.toList

/-- With the numbers that come a few steps before those that are built: what comes how many steps after another is seen only where those
between are there. Where it takes more, nothing is said. -/
def PartialModel.numbered (d : PartialModel) : PartialModel :=
  let there := d.elements.foldl (fun s e => match e with | .number n => s.insert n | .thing _ => s) ({} : Std.HashSet Nat)
  -- Each is told of once, so what is added on the way is not met again.
  (d.nearby 8 0).foldl (fun d n => if there.contains n then d else (d.add (.number n)).1) d

/-- The lines of a model, each thing by its concept and its place among those of the concept. -/
def PartialModel.told (d : PartialModel) : List String :=
  let name (i : Nat) := match d.elements[i]? with
    | some (.thing g) => s!"{g.said}.{((List.range i).filter fun j => d.elements[j]? == some (ModelElement.thing g)).length + 1}"
    | some (.number n) => toString n
    | none => ""
  (List.range d.elements.size).flatMap fun i => (d.at' i).toList.filterMap fun (r, u, j) => if u then none else some s!"{r.said}({name i}, {name j})"

end Cscl
