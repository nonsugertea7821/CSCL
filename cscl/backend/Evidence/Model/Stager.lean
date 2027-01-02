import Evidence.Model.Finder
import Evidence.Model.Holder

/-! Takes what is laid down and builds its model in stages: of what was built, only what the next stage can see is gone on from. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- The number that a thing of the model is or is the numeral of, by its lowest digits: `none` where one of these is not told. -/
def Book.valueIn (b : Book) (d : PartialModel) (i : Nat) (digits : Nat) : Option Nat := match (d.elements[i]? : Option ModelElement) with
  | some (.number n) => some n
  | some (.thing g) => (b.numeralsOf g).bind fun w =>
    let rec go (i : Nat) : Nat → Option Nat
      | 0 => some 0
      | k + 1 => do
        let low ← if (d.at' i).any fun (r, u, _) => r == w.sets && !u then some 1 else if d.none'.contains (i, w.sets, false) then some 0 else none
        if k == 0 then return low
        let (_, _, j) ← (d.at' i).find? fun (r, u, _) => r == w.rests && !u
        return low + 2 * (← go j k)
    go i digits
  | none => none
/-- A place is told by two bytes, a value by one. -/
def placeDigits : Nat := 16
def valueDigits : Nat := 8

/-- How many of the same kind a statement writes out, one right beside the other. -/
partial def Book.inRow (b : Book) (kind : Name) (t : Target) : Nat :=
  let (g, _) := b.flat t
  if g != kind then 0 else match t with
  | .con _ ds => 1 + ds.foldl (fun m (.mk q _ _ t) => if 0 < q.bounds.1 then max m (b.inRow kind t) else m) 0
  | _ => 1

/-- What is said of it, without what goes back to the thing it is said for. -/
def Target.untied : Target → Target
  | .con g ds => .con g (ds.filter fun d => !d.tiedOut 1)
  | t => t

/-- The things by which it is seen that one falls under it, which it does. Where one line only can be what is asked for, it is: to look again at each depth would grow with
the square of how deep it is told. -/
partial def Sight.witnesses (b : Sight) (d : PartialModel) (i : Nat) : Target → List Nat
  | .con _ ds => i :: ds.flatMap fun (.mk q r u t) => if q.bounds.1 == 0 then [] else
    let ends := (d.at' i).toList.filterMap fun (r', u', j) => if r == r' && u == u' then some j else none
    match ends with
    | [j] => b.witnesses d j t
    | _ => (ends.find? fun j => b.counts d t j [i] == some true).elim [] (b.witnesses d · t)
  | _ => [i]

/-- Only these things are left of it, in the order they stood in. -/
def Snapshot.only (d : Snapshot) (keep : Array Bool) : Snapshot := Id.run do
  let mut moved : Array (Option Nat) := #[]
  let mut n := 0
  for i in [0:d.elements.size] do
    if keep.getD i false then
      moved := moved.push (some n)
      n := n + 1
    else moved := moved.push none
  let at' (i : Nat) : Option Nat := (moved[i]?).join
  let some' {α : Type} (l : Array α) : Array α := (l.zipIdx.filter fun (_, i) => keep.getD i false).map (·.1)
  return { d with
    elements := some' d.elements
    lines := (some' d.lines).map fun l => l.filterMap fun (r, u, j) => (at' j).map (r, u, ·)
    none' := d.none'.fold (fun m (i, r, u) => match at' i with | some i => m.insert (i, r, u) | none => m) {}
    without := d.without.fold (fun m i l => match at' i with | some i => m.insert i l | none => m) {}
    doubled := d.doubled.fold (fun m i l => match at' i with | some i => m.insert i l | none => m) {}
    numbers := d.numbers.fold (fun m k i => match at' i with | some i => m.insert k i | none => m) {}
    kept := n
    barring := d.barring.filterMap fun (i, e, out) => do return (← at' i, e, ← out.mapM at')
    whole := d.whole.fold (fun m (i, r, u) c => match at' i with | some i => m.insert (i, r, u) c | none => m) {}
    done := d.done.fold (fun m (k, i) c => match at' i with | some i => m.insert (k, i) c | none => m) {}
    lost := some' d.lost, near := some' d.near, wider := some' d.wider, widest := some' d.widest
    trail := #[], times := #[], posed := {}, sorts := {}, laid := 0
    bearing := d.bearing.fold (fun m k l => m.insert k (l.filterMap at')) {} }

/-- What a stage built is put to what was built before. `of`: what each thing it began with is there. What is left out of a stage stays as it is, so
none that it goes to may turn out to be another. -/
def PartialModel.gluing (all : PartialModel) (of : Array Nat) (e : Snapshot) : Option (PartialModel × Array Nat) := Id.run do
  let first := all.elements.size
  let of' := of ++ (Array.range (e.elements.size - of.size)).map (· + first)
  let inside := Std.HashSet.ofArray of
  let (held, heldLines) := (all.elements, all.lines)
  let mut elements := held ++ e.elements.extract of.size e.elements.size
  let mut lines := heldLines
  for h : i in [0:e.elements.size] do
    let here := (e.lines.getD i #[]).map fun (r, u, j) => (r, u, of'.getD j 0)
    if i < of.size then
      let g := of.getD i 0
      let beyond := (lines.getD g #[]).filter fun (_, _, j) => !inside.contains j
      if e.elements[i]! == .thing .anonymous && !beyond.isEmpty then return none
      elements := elements.setIfInBounds g e.elements[i]!
      lines := lines.setIfInBounds g (beyond ++ here)
    else lines := lines.push here
  let none' := e.none'.fold (fun m (i, r, u) => m.insert (of'.getD i 0, r, u)) all.none'
  return some ({ e with elements, lines, none' }, of')

/-- What was left out and came again is one with what was there, where the laws allow one only. The rest is as at the end of any model: there is a number
beyond all that are told of. -/
def Sight.congruenceClosure (b : Sight) (d : PartialModel) : PartialModel := Id.run do
  let mut doubled : Std.HashMap Nat (List (Name × Bool)) := {}
  for h : i in [0:d.lines.size] do
    let mut seen : List (Name × Bool) := []
    let mut twice := []
    for (r, u, _) in d.lines[i] do
      if seen.contains (r, u) then
        if b.limits.contains (r, u) && !twice.contains (r, u) then twice := (r, u) :: twice
      else if b.limits.contains (r, u) then seen := (r, u) :: seen
    unless twice.isEmpty do doubled := doubled.insert i twice
  let without := d.none'.fold (fun (m : Std.HashMap Nat (List (Name × Bool))) (i, r, u) => m.insert i ((r, u) :: m.getD i [])) {}
  let numbers := d.elements.zipIdx.foldl (fun (m : Std.HashMap Nat Nat) (x, i) => match x with | .number n => m.insertIfNew n i | _ => m) {}
  let empty := Array.replicate d.elements.size 0
  let d := { d with doubled, without, numbers, kept := d.elements.size, sorts := {}, laid := 0, bearing := {}, near := empty, wider := empty, widest := empty, lost := empty, trail := #[], times := #[], whole := {}, joined := 0 }
  let d := b.merge d
  return (d.add (.number (d.elements.foldl (fun m x => match x with | .number n => max m n | .thing _ => m) 0 + 1))).1

/-- How far from what is gone on from a thing can be and still be seen. -/
def sightAcross : Nat := 3
/-- How many things of one kind are worth a stage of their own. -/
def rowAtOnce : Nat := 8

/-- What a stage begins with: what was built so far and where the things of the stage are in it, what the stage goes on from, the laws that are asked for the first time,
those that wait, and those that told something before. `first`: what was there in the stage before each of them first told something in it. -/
structure Checkpoint where
  whole : PartialModel := {}
  of : Array Nat := #[]
  since : Option Snapshot := none
  got : Std.HashSet Nat := {}
  now : List Nat := []
  waiting : List Nat := []
  sends : List Nat := []
  acted : Std.HashSet Nat := {}
  first : Array (Nat × Snapshot) := #[]
  deriving Inhabited

/-- What was built, to be gone on from with these laws: of what was seen to be done, nothing was seen of them. -/
def Snapshot.reopened (d : Snapshot) (new : List Nat) : Snapshot := { d with
  done := d.done.filter fun (k, _) _ => !new.contains k
  looked := d.looked.filter fun k _ => !new.contains k
  glanced := d.glanced.filter fun k _ => !new.contains k
  sought := d.sought.filter fun k _ => !new.contains (k / 2) }

/-- The laws in the order in which they are asked for: `all`, written out; `sent`, to which things each sends its subject, for those (`sends`) that wait until these are there;
`goals`, those by which there is something a jump goes to; `waiting`, those that wait until all else is built; `more`, how much they add. -/
structure Stratification where
  all : Array (Target × List Dif)
  more : Nat
  sent : Array (List Target)
  sends : List Nat
  goals : List Nat
  waiting : List Nat

/-- Which of them wait: a law by which many of one kind come at once, and one that tells of a thing by many others. It is seen from the laws alone, once for all models. -/
def Book.stratified (b : Book) (w : Name) (facts : Array Record) : Stratification :=
  let count := (facts.filter fun r => r.what.all && !r.what.denied).size
  let all := ((Book.rules facts b true).map fun (s, ds) => (b.deep s, ds.map b.deepDif)).toArray
  let same (x y : Dif) := (Target.con .anonymous [x]).beq (.con .anonymous [y])
  -- What a law adds to what its subject has by itself.
  let told (k : Nat) : List Target := (all[k]?).elim [] fun (s, ds) => if b.isWord s || b.numeric s then [] else
    (ds.filter fun d => !(b.flat s).2.any (same d)).filterMap fun (.mk q _ _ t) => if 0 < q.bounds.1 then some t else none
  -- It is another part of the whole that the subject is a part of: a jump goes to such a one, near or far, before or behind.
  let fellow (t : Target) := (b.flat t).2.any fun (.mk q r u t) => 0 < q.bounds.1 && !u && match t with
    | .con _ [.mk _ r' true (.outer ..)] => r == r'
    | _ => false
  let sent (k : Nat) := ((told k).filter fun t => t.tiedOut && (fellow t && !(b.flat t.untied).2.isEmpty || rowAtOnce ≤ b.inRow (b.flat t).1 t.untied)).map (·.untied)
  let long (k : Nat) := (told k).any fun t => !t.tiedOut && (all[k]?).any fun (s, _) => rowAtOnce ≤ b.inRow (b.flat s).1 t
  let sent := (Array.range count).map sent
  let sends := (List.range count).filter fun k => !(sent.getD k []).isEmpty
  -- More jumps to the same may come in any stage that follows: what tells it apart is kept for as long as there are any.
  let goals := (List.range count).filter fun k => (told k).any fun t => t.tiedOut && fellow t && !(b.flat t.untied).2.isEmpty
  let waiting := (List.range count).filter fun k => long k && (sent.getD k []).isEmpty
  { all, more := b.toldByLaws w facts, sent, sends, goals, waiting }

/-- The model of `w` by all of them, built in stages, and how many bytes the largest of them had. A law by which many of one kind come at once waits
until all else is built; one that tells of a thing by many others waits until that is there. Of each stage only this is gone on from: what the next
law is about, what a law that waits is told by, the bytes whose value is not told yet, and what lies near these. `none`, where there is one stage only, unless `single`. Told is also what each stage
began with. `left`: this law tells nothing, and it is gone on from there, by `same_since`; the model
of that stage is given where it is known. `strata`: how all of them are ordered, where that is known. -/
def Book.stagedFrom (b : Book) (w : Name) (facts : Array Record) (has at' worth : Name) (left : Option (Nat × Checkpoint × Option PartialModel) := none) (single := false)
    (strata : Option Stratification := none) :
    Option (PartialModel × Nat × Array Checkpoint) := do
  let sight := b.roots.sight
  let strata := match strata with | some l => l | none => b.stratified w facts
  let all := match left with | some (k, _, _) => strata.all.modify k fun (s, _) => (s, []) | none => strata.all
  let (more, goals) := (strata.more, strata.goals)
  let sent (k : Nat) := if left.any (·.1 == k) then [] else strata.sent.getD k []
  let mut sends := strata.sends
  let mut waiting := strata.waiting
  guard (single || !waiting.isEmpty)
  let number (d : PartialModel) (i : Nat) (r : Name) (n : Nat) : Option Nat := (d.at' i).toList.findSome? fun (r', u, j) => if r == r' && !u then b.valueIn d j n else none
  let mut whole : PartialModel := {}
  let mut of : Array Nat := #[]
  let mut since : Option Snapshot := none
  let mut got : Std.HashSet Nat := {}
  let mut now : List Nat := []
  let mut most := 0
  let mut points : Array Checkpoint := #[]
  let mut known := left.bind (·.2.2)
  if let some (k, p, _) := left then
    let but (l : List Nat) := l.filter (· != k)
    (whole, of, since, got, now) := (p.whole, p.of, p.since, p.got, but p.now)
    (waiting, sends) := (but p.waiting, but p.sends)
  for _ in [0:waiting.length + sends.length + 1] do
    points := points.push { whole, of, since, got, now, waiting, sends, acted := whole.acted }
    let out := waiting ++ sends
    let new := now
    let rules := all.toList.mapIdx fun k (s, ds) => if out.contains k then (s, []) else (s, ds)
    let e ← match known with
      | some e => pure e
      | none => b.findModelBy sight [.word w] rules (more := more) (partway := true) (traced := left.isNone) (since := since.map (·.reopened new))
    known := none
    points := points.modify (points.size - 1) fun p => { p with first := e.first }
    guard (!e.torn)
    let (whole', of') ← whole.gluing of e.toSnapshot
    whole := { whole' with met := e.met.fold (·.insert ·) whole.met, acted := e.acted.fold (·.insert ·) whole.acted, made := e.made, exhausted := whole.exhausted || e.exhausted }
    let bytes := (e.at' 0).toList.filterMap fun (r, u, i) => if r == has && u then some (i, number e i at' placeDigits, (number e i worth valueDigits).isSome) else none
    most := max most bytes.length
    got := bytes.foldl (fun m (_, p, v) => match p with | some p => if v then m.insert p else m | none => m) got
    let openBytes := bytes.filterMap fun (i, p, _) => if p.any got.contains then none else some i
    let under (t : Target) := (List.range e.elements.size).filter fun i => sight.counts e t i [] == some true
    -- What each of them is about and where it sends that is looked for among all things: once.
    let casesOf : Std.HashMap Nat (List Nat) := .ofList ((waiting ++ sends).map fun k => (k, (all[k]?).elim [] fun (s, _) => (under s).flatMap (sight.witnesses e · s)))
    let cases (k : Nat) := casesOf.getD k []
    let thereOf : Std.HashMap Nat (List (List Nat)) := .ofList ((sends ++ goals.filter (!sends.contains ·)).map fun k => (k, (sent k).map fun t => (under t).flatMap (sight.witnesses e · t)))
    let there (k : Nat) := thereOf.getD k []
    let (go, stay) := sends.partition fun k => !(cases k).isEmpty && (there k).all (!·.isEmpty)
    now := (waiting.filter fun k => !(cases k).isEmpty) ++ go
    if now.isEmpty then return ({ (sight.sorted all.toList).congruenceClosure whole with made := whole.made }, most, points)
    let mut row := 0 :: openBytes ++ now.flatMap cases ++ (go ++ stay ++ goals.filter fun k => !go.contains k && !stay.contains k).flatMap (fun k => (there k).flatten) ++ stay.flatMap cases
    sends := stay
    let released := now
    waiting := waiting.filter fun k => !released.contains k
    let mut keep := Array.replicate e.elements.size false
    for i in row do keep := keep.setIfInBounds i true
    for _ in [0:sightAcross] do
      let mut next := []
      for i in row do
        let here := e.lines.getD i #[]
        -- A file is beside each of its bytes, and beside the one process that runs it: how many there are is counted along each morphism.
        let crowded := if here.size ≤ besideLimit then [] else (here.foldl (fun (m : List ((Name × Bool) × Nat)) (r, u, _) => match m.lookup (r, u) with
          | some n => ((r, u), n + 1) :: m.filter (·.1 != (r, u)) | none => ((r, u), 1) :: m) []).filterMap fun (x, n) => if x.2 && besideLimit < n then some x else none
        for (r, u, j) in here do if !crowded.contains (r, u) && !keep.getD j true then
          keep := keep.setIfInBounds j true
          next := j :: next
      row := next
    -- A numeral is told by all its digits.
    row := (List.range keep.size).filter (keep.getD · false)
    for _ in [0:placeDigits + valueDigits] do
      let mut next := []
      for i in row do if (match e.elements[i]? with | some (.thing g) => (b.numeralsOf g).isSome | _ => false) then
        for (_, u, j) in e.lines.getD i #[] do if !u && !keep.getD j true then
          keep := keep.setIfInBounds j true
          next := j :: next
      row := next
    since := some (e.toSnapshot.only keep)
    of := (of'.zipIdx.filter fun (_, i) => keep.getD i false).map (·.1)
  none

def Book.stagedModel (b : Book) (w : Name) (facts : Array Record) (has at' worth : Name) : Option (PartialModel × Nat) :=
  (b.stagedFrom w facts has at' worth).map fun (d, n, _) => (d, n)

end Cscl
