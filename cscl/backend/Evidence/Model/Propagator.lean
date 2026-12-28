import Lean.Util.SCC
import Evidence.Model.Viewer

/-! Takes a model and builds what the rules ask for, until nothing is asked for any more. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- How many lines it speaks of, one after the other. -/
partial def Target.depth : Target → Nat
  | .con _ ds => ds.foldl (fun m (.mk _ _ _ t) => max m (1 + t.depth)) 0
  | .said _ _ _ s t => max s.depth t.depth
  | _ => 0

/-- The rules laid out by the lines they give a limit to. -/
def Sight.sorted (b : Sight) (rules : List (Target × List Dif)) : Sight :=
  let lines (ds : List Dif) := (ds.filterMap fun (.mk q r u _) => if q.bounds.2.isSome then some (r, u) else none).eraseDups
  let limits : Std.HashMap (Name × Bool) (List (Nat × Target × List Dif)) := rules.zipIdx.foldr (init := {}) fun ((s, ds), k) m =>
    (lines ds).foldl (fun m x => m.insert x ((k, s, ds) :: m.getD x [])) m
  let own := rules.map fun (s, ds) => (b.view s ++ ds.flatMap b.viewDif).eraseDups
  -- Whether a line can be built hangs on the rules that give it a limit too.
  let views := own.map fun ns => (ns ++ ns.flatMap fun r => [true, false].flatMap fun u => (limits.getD (r, u) []).flatMap fun (_, s, _) => b.view s).eraseDups
  let shares (t : Target) : Option Name := match t with
    | .con _ es => es.findSome? fun | .mk .some r false (.con _ fs) => if fs.any (fun | .mk .some r' true (.outer 2 _) => r == r' | _ => false) then some r else none
                                    | _ => none
    | _ => none
  let fellows : Std.HashMap (Name × Bool) (List (Target × Name)) := rules.foldl (init := {}) fun m (s, ds) => ds.foldl (init := m) fun m (.mk q r u t) =>
    match shares t with | some r' => if 0 < q.bounds.1 then m.insert (r, u) ((s, r') :: m.getD (r, u) []) else m | none => m
  -- What one rule tells, another may look at: those that wait for one another in a ring are one component.
  let readers : Std.HashMap Name (List Nat) := views.zipIdx.foldr (init := {}) fun (ns, k) m => ns.foldl (fun m r => m.insert r (k :: m.getD r [])) m
  let told := (rules.map fun (_, ds) => (ds.map fun (.mk _ r _ _) => r).eraseDups).toArray
  let components := (SCC.scc (List.range rules.length) fun k => (told.getD k []).flatMap (readers.getD · [])).map (·.toArray.qsort (· < ·))
  let reaches := rules.map fun (s, ds) => max 1 (min 3 (max s.depth (ds.foldl (fun m (.mk _ _ _ t) => max m (1 + t.depth)) 0) - 1))
  let needs := rules.map fun (s, _) => (b.flat s).2.filterMap fun (.mk q r u _) => if q.wantsSome && !b.isGiven r then some (r, u) else none
  { b with limits, needs := needs.toArray, reaches := reaches.toArray, views := views.toArray, fellows, components := components.toArray.qsort fun x y => x.getD 0 0 < y.getD 0 0 }

/-- The things by what they are; numbers are under no name. One that was taken for another since stays where it was: nothing holds of it. -/
def PartialModel.sorted (d : PartialModel) : PartialModel :=
  if d.laid == d.elements.size then d else
  let (from', m) := if d.laid ≤ d.elements.size then (d.laid, d.sorts) else (0, {})
  let elements := d.elements
  let d := { d with sorts := {}, laid := elements.size }
  { d with sorts := (List.range' from' (elements.size - from')).foldl (init := m) fun m i =>
    let k := match elements[i]? with | some (.thing n) => n | _ => .anonymous
    -- Taken out and put back: an array that the map still held would be copied each time.
    m.alter k fun l => some ((l.getD #[]).push i) }
/-- Where the rule may have something to tell: of the lines that it asks for, the things that have the rarest. Those that lack it fall under it only once
they have it, and then they are among these. `close`: where only what was told of since is looked at, all are gone by, which costs less than to put them in order. -/
def Sight.places (b : Sight) (d : PartialModel) (k : Nat) (s : Target) (close : Bool := false) : Array Nat :=
  let all := d.sorts.getD (if b.numeric s then .anonymous else (b.flat s).1) #[]
  if close then all else
  let (few, rarer) := (b.needs.getD k []).foldl (init := (all, false)) fun (few, rarer) x =>
    let l := d.bearing.getD x #[]
    if l.size < few.size then (l, true) else (few, rarer)
  if rarer then few.qsort (· < ·) else few

mutual
/-- Is a thing of this kind for what it does not have? -/
partial def Sight.lacking (b : Sight) (t : Target) : Bool := match t with
  | .word _ | .con .. => (b.flat t).2.any b.lackingDif
  | _ => false
partial def Sight.lackingDif (b : Sight) : Dif → Bool
  | .mk q _ _ t => (q == .no && b.isWord t && !b.numeric t) || b.lacking t
end

/-- Are as many lines there as the rules allow? Then what is asked is asked of the one that is there, and no line is added. -/
def Sight.fullAt (b : Sight) (_rules : List (Target × List Dif)) (d : PartialModel) (i : Nat) (r : Name) (u : Bool) : Bool :=
  let here := ((d.at' i).filter fun (x, y, _) => x == r && y == u).size
  0 < here && (b.limits.getD (r, u) []).any fun (_, s, ds) => b.counts d s i [] == some true && ds.any fun (.mk q r' u' t) =>
    r' == r && u' == u && b.isWord t && q.bounds.2.any (· ≤ here)

/-- The one that is there already, where the rules allow no other that is such: "exactly one cell that is placed at 3". -/
def Sight.theOne (b : Sight) (_rules : List (Target × List Dif)) (d : PartialModel) (i : Nat) (r : Name) (u : Bool) (t : Target) : Option Nat :=
  if b.isWord t then none else
  let has := (b.flat t).2
  let same (x y : Dif) := (Target.con (b.flat t).1 [x]).beq (.con (b.flat t).1 [y])
  (b.limits.getD (r, u) []).findSome? fun (_, s, ds) => ds.findSome? fun (.mk q r' u' t') =>
    if r' == r && u' == u && q.bounds.2 == some 1 && !b.isWord t' && (b.flat t').2.all (fun x => has.any (same x)) && b.counts d s i [] == some true then
      (d.at' i).toList.findSome? fun (x, y, j) => if x == r && y == u && b.counts d t' j [i] (b.lacking t') == some true then some j else none
    else none

/-- What a line leads to shares a third thing with where it comes from, and of its kind the rules allow that thing one only: if it is
there, it is the one. Told is also by which lines it was found. -/
def Sight.theFellow (b : Sight) (d : PartialModel) (i : Nat) (out : List Nat) (r : Name) (u : Bool) (t : Target) : Option (Nat × Name × Target) :=
  if b.isWord t || d.taken i r u then none else
  (b.fellows.getD (r, u) []).findSome? fun (s, r') => do
    let k ← b.kindOf t r' true
    let [z] := (d.at' i).toList.filterMap (fun (x, y, z) => if x == r' && !y then some z else none) | none
    let j ← (d.at' z).toList.findSome? fun (x, y, j) => if x == r' && y && b.counts d t j (i :: out) true == some true then some j else none
    -- The rule may speak only of what has such a line, so it is looked at with the line built.
    guard (b.counts (if u then d.line r j i else d.line r i j) s i [] true == some true)
    return (j, r', k)

/-- Merging: where the rules allow one line only and there are two, the two things they go to are one. After
that it is gone on from the first of what was changed; when the end is reached, all is looked at once more, until nothing is one with another.
`late`: what a thing does not have by now it is without. -/
partial def Sight.merge (b : Sight) (rules : List (Target × List Dif)) (d : PartialModel) (tries : Nat := 100 + d.elements.size) (first : Nat := 0) (again : Bool := false) (close : Bool := false) (late : Bool := false) : PartialModel := Id.run do
  if tries == 0 || d.apart then return d
  let close := close && 0 < d.joined && d.base ≤ d.joined
  for i in [first:d.elements.size] do
    -- Two lines are where there was one only if one was told there since.
    if close && d.near.getD i 0 ≤ d.joined then continue
    let here := d.at' i
    if here.size < 2 then continue
    -- However many lines there are at a thing, they are of few morphisms.
    let (_, twice) := here.foldl (init := (([] : List (Name × Bool)), ([] : List (Name × Bool)))) fun (seen, twice) (r, u, _) =>
      if seen.contains (r, u) then (seen, if twice.contains (r, u) then twice else (r, u) :: twice) else ((r, u) :: seen, twice)
    let twice := twice.filter b.limits.contains
    if twice.isEmpty then continue
    let bound := (twice.flatMap fun x => b.limits.getD x []).toArray.qsort (·.1 < ·.1)
    for (_, s, ds) in bound do
      for .mk q r u t in ds do
        if q.bounds.2 != some 1 || !twice.contains (r, u) then continue
        let ends := here.filter fun (x, y, _) => x == r && y == u
        if ends.size < 2 || b.counts d s i [] != some true then continue
        -- What is one of them only for not having something is so once that is told: as yet it may still come to have it.
        let ends := if b.isWord t then ends else ends.filter fun (_, _, j) => b.counts d t j [i] (!late && b.lacking t) == some true
        if let x :: ys := ends.toList then
          if let some (d', j) := ys.findSome? fun y => (d.unify x.2.2 y.2.2).map (·, min x.2.2 y.2.2) then return b.merge rules d' (tries - 1) (min i j) true close late
  return if again then b.merge rules d (tries - 1) (close := close) (late := late) else { d with joined := d.clock }

mutual
/-- Is it told of by something outside of it? -/
partial def Target.tiedOut (deep : Nat := 0) : Target → Bool
  | .outer k _ => deep ≤ k
  | .said .. => true
  | .con _ ds => ds.any (Dif.tiedOut (deep + 1))
  | _ => false
partial def Dif.tiedOut (deep : Nat) : Dif → Bool
  | .mk _ _ _ t => t.tiedOut deep
end

/-- How many numbers come before what is told of. -/
partial def Sight.above (b : Sight) (t : Target) : Nat :=
  ((b.flat t).2.filterMap fun (.mk q r u t) => if u && b.isNext r && 0 < q.bounds.1 then some (1 + b.above t) else none).foldl max 0

/-- A number to begin with for what is told of: the least that comes before and after what it is told to. -/
partial def Sight.least (b : Sight) (t : Target) : Nat :=
  let (above, told) := (b.above t, (b.flat t).2.filter fun (.mk _ r _ _) => b.isOrder r)
  let most := (told.filterMap fun (.mk _ _ _ t) => match t with | .lit k => some k | _ => none).foldl max 0
  let fits (n : Nat) := told.all fun e => b.countsDif { elements := #[.number n], lines := #[#[]] } e 0 [] false == some true
  ((List.range (most + 2)).find? fun n => above ≤ n && fits n).getD above
/-- Any number, or the least where it is told how it stands to others. -/
def Sight.anyFor (b : Sight) (d : PartialModel) (t : Target) : PartialModel × Nat :=
  if (b.flat t).2.any fun (.mk _ r _ _) => b.isOrder r then d.number (b.least t) else d.any (b.above t)

/-- Build the thing `i` with what is told of it. `branching`: this is to be one case of many, so what is there already may be taken for
what is told of, and a number that is left open may be any. -/
partial def Sight.construct (b : Sight) (t : Target) (i : Nat) (out : List Nat) (d : PartialModel) (branching fresh : Bool := false) (rules : List (Target × List Dif) := []) : Option PartialModel :=
  let (plain, told) := (b.flat t).2.partition fun (.mk q _ _ t) => q == .some && b.isWord t
  -- Numbers that are told outright come first: the rest can speak of them.
  let (exact, told) := told.partition fun | .mk _ _ _ (.lit _) => true | _ => false
  -- How many numbers there are is told last: those that are told of count among them.
  let (counted, told) := told.partition fun (.mk q _ _ t) => 0 < q.bounds.1 && b.isWord t && b.numeric t
  let lacks := (b.flat t).2.filter fun (.mk q _ _ t) => q == .no && !b.isWord t
  let open' := lacks.filter fun (.mk _ _ _ t) => !b.numeric t && b.lacking t
  let d := if branching && !open'.isEmpty then { d with barring := d.barring ++ open'.toArray.map (i, ·, out) } else d
  (exact ++ told ++ counted ++ plain).foldlM (init := d) fun d (.mk q r u t) => do
    guard (b.ends.contains r)
    if b.isOrder r then
      guard (b.countsDif d (.mk q r u t) i out false == some true)
      return d
    let join (d : PartialModel) (j : Nat) := if u then d.line r j i else d.line r i j
    match q.bounds.1, t with
    | 0, _ => return if q == .no && b.isWord t then d.never i r u else d
    | _, .itself => return d.line r i i
    | _, .outer k _ => return join d (← (i :: out)[k]?)
    | _, .lit n => let (d, j) := d.number n; return join d j
    | _, .said .. => none
    | n, t =>
      -- What is told as an exact number may be built already. A number that is only told of is found by propagation.
      if b.numeric t then
        if !branching then return d
        if b.isNext r then
          -- The number before it is there of itself; what else is told of that one is built.
          if !u then return d
          let some (.number n) := d.elements[i]? | return d
          let some m := beside n u | none
          if b.isWord t then return d
          let (d, j) := d.number m
          return ← b.construct t j (i :: out) d branching fresh rules
        if b.isWord t then
          if n ≤ ((d.at' i).filter fun (r', u', _) => r' == r && u' == u).size then return d
          let (d, j) := if fresh then d.any else d.number 0
          return join d j
        let (ys, d') := (b.solve t (some i :: out.map some)).run d
        -- Not one that it is told to go to in no case: then it is one that is not there yet.
        let barred (d : PartialModel) (y : Nat) := lacks.any fun (.mk _ r' u' t') => r == r' && u == u' && b.counts d t' y (i :: out) == some true
        let free := ys.filter (!barred d' ·)
        if let [y] := free then return join d' y
        let (d, j) := if fresh || (free.isEmpty && !ys.isEmpty) then b.anyFor d t else d.number (b.least t)
        return ← b.construct t j (i :: out) (join d j) branching fresh rules
      if branching && n == 1 then
        let (ys, d') := (b.solve t (some i :: out.map some)).run d
        -- Not one that has gone elsewhere already.
        if let [y] := ys then if !b.fullAt rules d y r !u && !(fresh && u && d.taken y r !u) then return join d' y
      let here := (d.at' i).filter fun (r', u', _) => r' == r && u' == u
      if q == .some && b.isWord t && !here.isEmpty then return d
      guard (n ≤ here.size + 8)
      -- What is there counts if it may be what is told of; as one case of many, only if it is that already.
      let there := if q.bounds.2.isSome || b.isWord t then here.size
        else if branching then (here.filter fun (_, _, j) => b.counts d t j (i :: out) == some true).size else 0
      (List.range (n - there)).foldlM (init := d) fun d _ => do
        let (d, j) := d.add (.thing (b.flat t).1)
        b.construct t j (i :: out) (join d j) branching fresh rules

/-- Have the differentia hold of `i`, if there is one way only: the thing the line goes to is found, or there is one already, of which what
the differentia asks is asked in turn. `must`: `i` is the only one it can hold of, so the line is built also where there is one already. -/
partial def Sight.ask (b : Sight) (dif : Dif) (i : Nat) (out : List Nat) (rules : List (Target × List Dif) := []) (fresh : Bool := false) (must : Bool := false) : StateM PartialModel Unit := do
  let .mk q r u t := dif
  let d ← get
  let must := must && !d.apart
  if q == .no && b.isWord t then set (d.never i r u); return
  -- "No state that does not count it is shown as it": of each that is there, what it would have to lack is asked.
  if q == .no then
    for (r', u', y) in d.at' i do
      if r' == r && u' == u then
        let open' := (b.flat t).2.filter fun e => b.countsDif d e y (i :: out) true != some true
        if let [.mk .no r2 u2 t2] := open' then b.ask (.mk .some r2 u2 t2) y (i :: out) rules fresh
        else if open'.isEmpty then
          if let [.mk .no r2 u2 t2] := (b.flat t).2.filter fun (.mk q ..) => q == .no then b.ask (.mk .some r2 u2 t2) y (i :: out) rules fresh
  if q.bounds.1 == 0 || b.isOrder r then return
  if b.isNext r then
    -- What is asked of the number beside it.
    if let (true, some (.number n)) := (must, d.elements[i]?) then
      if let some m := beside n u then
        if (match t with | .con .. => !b.isWord t | _ => false) then
          let (d', y) := d.number m
          set d'
          for e in (b.flat t).2 do b.ask e y (i :: out) rules fresh true
    return
  if b.countsDif d (.mk (.least q.bounds.1) r u t) i out true == some true then return
  if let some y := b.theOne rules d i r u t then
    unless d.steps.contains (r, u) do set { d with steps := d.steps.push (r, u) }
    for e in (b.flat t).2 do b.ask e y (i :: out) rules fresh true
    return
  if let some (y, r', k) := b.theFellow d i out r u t then
    let d := if d.steps.contains (r', false) then d else { d with steps := d.steps.push (r', false) }
    let d := if d.kinds.any fun (x, y, k') => x == r' && y && k.beq k' then d else { d with kinds := d.kinds.push (r', true, k) }
    set (if u then d.line r y i else d.line r i y)
    return
  let told := match t with | .word _ | .con .. => false | _ => !d.apart
  let (ys, d') := if !told && b.fullAt rules d i r u then ([], d) else (b.solve t (some i :: out.map some)).run d
  if let [y] := ys then if must || (!b.fullAt rules d y r !u && !(fresh && u && d.taken y r !u)) then
    set (if u then d'.line r y i else d'.line r i y)
    return
  -- The one that is there is the one asked for only where the rules allow no other.
  if (match t with | .word _ | .con .. => !b.isWord t | _ => false) && b.fullAt rules d i r u then
    if let [(_, _, y)] := ((d.at' i).filter fun (r', u', _) => r' == r && u' == u).toList then
      unless d.steps.contains (r, u) do set { d with steps := d.steps.push (r, u) }
      for e in (b.flat t).2 do b.ask e y (i :: out) rules fresh true

/-- Propagation: build what follows by the rules, as far as each time only one thing is left that a line can go to. Nothing new is thought up:
a thing that is not there yet is not made. `close`: only what lies beside something that was told since is looked at; when that comes to rest, all is
looked at once more, so nothing is missed. `far`: if not, this last look is left to who asked. -/
partial def Sight.propagate (b : Sight) (rules : List (Target × List Dif)) (d : PartialModel) (tries : Nat := 400 + 2 * d.elements.size) (fresh : Bool := false) (close : Bool := d.strict) (far : Bool := true) : PartialModel := Id.run do
  let start := d
  let mut d := d.sorted
  let mut changed := false
  let all := rules.toArray
  -- The rules of one component are looked at until they come to rest, before the next: what is told along a row does not wait for all the others.
  for component in b.components do
    let mut again := false
    for turn in [0:tries + 1] do
      let before := d.clock
      for k in component do
        let some (s, ds) := all[k]? | continue
        d := d.sorted
        let close := close || again
        let last := if close then max (d.looked.getD k 0) (d.glanced.getD k 0) else d.looked.getD k 0
        if let some ns := b.views[k]? then if 0 < last && d.base ≤ last && ns.all (d.changed.getD · 0 ≤ last) then continue
        let beside := close && 0 < last && d.base ≤ last
        d := if close then { d with glanced := d.glanced.insert k d.clock } else { d with looked := d.looked.insert k d.clock }
        -- To and fro: what is told along a row is passed on in one go, whichever way it was built.
        let places := b.places d k s beside
        let reach := b.reaches.getD k 1
        let onward := (tries + turn) % 2 == 0
        for j in [0:places.size] do
          let i := places.getD (if onward then j else places.size - 1 - j) 0
          if beside && d.toldNear reach i ≤ last && d.base ≤ last then continue
          if d.isDone k i close then continue
          unless b.counts d s i [] true == some true do continue
          unless d.met.contains k do d := { d with met := d.met.insert k }
          let still := d.clock
          let prior := if d.traced && !d.acted.contains k then some d.toSnapshot else none
          for dif in ds do d := ((b.ask dif i [] rules fresh).run d).2
          if d.clock != still && !d.acted.contains k then d := { d with acted := d.acted.insert k, first := match prior with | some p => d.first.push (k, p) | none => d.first }
          for .mk q r u t in ds do
            if let some most := q.bounds.2 then
              if 0 < most && b.isWord t && most ≤ ((d.at' i).filter fun (r', u', _) => r' == r && u' == u).size && !d.isWhole i r u then d := { d.touch r with whole := d.whole.insert (i, r, u) (d.clock + 1) }
          -- Where a number may still come, it is looked again whether as many are there as may be: only then is it seen which are not.
          if ds.all fun (.mk q r u t) => if q.bounds.1 == 0 then (if q == .no then b.isWord t && d.none'.contains (i, r, u) else !(b.isWord t && b.numeric t && !u) || d.isWhole i r u)
            else b.isGiven r || b.countsDif d (.mk (.least q.bounds.1) r u t) i [] true == some true then d := { d with done := d.done.insert (k, i) d.clock }
      if d.clock == before then break
      again := true
  d := b.merge rules d (close := close)
  let size (d : PartialModel) := d.whole.size + d.none'.size + d.elements.size + d.lines.foldl (· + ·.size) 0
  changed := size d != size start || d.unified != start.unified
  if tries == 0 then return d
  if changed then return b.propagate rules d (tries - 1) fresh d.strict far
  return if close && far then b.propagate rules d (tries - 1) fresh false else d

/-- A law asks for a thing at a line of which there is at most one, there is no such line yet, and the thing is told by what it is itself:
then there is no choice, and it is built. No more is built once there are more than `most`. One that is told by where it stands is looked for among those that are there, not made.
Each rule looks only beside what was told since it last looked, as in `propagate`; where that asks for nothing, all is looked at. -/
partial def Sight.propagateMaking (b : Sight) (rules : List (Target × List Dif)) (d : PartialModel) (tries : Nat := 60) (most : Option Nat := none) : PartialModel := Id.run do
  -- To look at all once more for each thing that is made would grow with the square of how many are: it is done when nothing is left to make.
  let d := b.propagate rules d (far := false)
  if tries == 0 || most.any (· < d.elements.size) then return b.propagate rules d
  -- What a rule can ever have made is seen from the rule alone.
  let canMake : Dif → Bool := fun (.mk q r u t) => q == .some && !b.isWord t && !t.tiedOut && b.one.contains (r, u) && !b.numeric t
  let asks (late : Bool) := rules.zipIdx.filterMap fun ((s, ds), k) =>
    match ds.filter fun e@(.mk _ r u t) => canMake e && b.fellows.contains (r, u) == late && (match t with | .con .. => true | _ => false) with
    | [] => none | es => some (k, s, es)
  let before := d.sorted
  let mut d := before
  let mut near := false
  -- What may turn out to be one that comes by another way is made last.
  let make (k : Nat) (s : Target) (es : List Dif) (d : PartialModel) (i : Nat) : Option PartialModel := do
    guard (es.any fun (.mk _ r u _) => !d.taken i r u && !d.none'.contains (i, r, u))
    guard (b.counts d s i [] true == some true)
    es.findSome? fun (.mk _ r u t) => do
      guard (!d.taken i r u && !d.none'.contains (i, r, u))
      let (d', j) := { d with acted := d.acted.insert k, first := if d.traced && !d.acted.contains k then d.first.push (k, d.toSnapshot) else d.first, made := if d.made.contains (r, u) then d.made else d.made.push (r, u) }.add (.thing (b.flat t).1)
      b.construct t j [i] (if u then d'.line r j i else d'.line r i j) (rules := rules)
  -- What one rule asks of many is made for all of them before it is looked again.
  for late in [false, true] do
    for (k, s, es) in asks late do
      let key := 2 * k + if late then 1 else 0
      let last := d.sought.getD key 0
      let close := 0 < last && d.base ≤ last
      near := near || close
      let reach := b.reaches.getD k 1
      let (e, left) := (b.places before k s close).foldl (init := ({ d with sought := d.sought.insert key before.clock }, tries)) fun so i =>
        if so.2 == 0 || (close && so.1.toldNear reach i ≤ last) then so else match make k s es so.1 i with | some d => (d, so.2 - 1) | none => so
      d := e
      if left < tries then return b.propagateMaking rules d left most
  if near then return b.propagateMaking rules { d with sought := {} } tries most
  let e := b.propagate rules d
  return if e.clock == d.clock then e else b.propagateMaking rules { e with sought := {} } (tries - 1) most

def Sight.numericEnd (b : Sight) (r : Name) (u : Bool) : Bool :=
  !u && (b.ends[r]?).any fun (_, y) => b.numeric (.word y)

/-- Of what `i` falls under it only for not having it: at which thing, and along which line. -/
partial def Sight.lacks (b : Sight) (d : PartialModel) (t : Target) (i : Nat) : List (Nat × Name × Bool) := match t with
  | .word _ | .con .. => (b.flat t).2.flatMap fun (.mk q r u t) =>
    if q == .no && b.isWord t && !b.numeric t then [(i, r, u)]
    else if 0 < q.bounds.1 && b.lacking t then (d.at' i).toList.flatMap fun (r', u', j) => if r' == r && u' == u then b.lacks d t j else []
    else []
  | _ => []

/-- All that is before `i` along a line, or after it. -/
partial def PartialModel.along (d : PartialModel) (r : Name) (u : Bool) (i : Nat) (seen : List Nat := []) : List Nat :=
  if seen.contains i then seen else
  (d.at' i).foldl (fun s (r', u', j) => if r' == r && u' == u then d.along r u j s else s) (i :: seen)

/-- Is there something at `i` that a rule has none of? -/
def Sight.barred (b : Sight) (rules : List (Target × List Dif)) (d : PartialModel) (i : Nat) : Bool :=
  rules.any fun (s, ds) => (ds.any fun (.mk q ..) => q == .no) && b.counts d s i [] == some true &&
    ds.any fun x => (match x with | .mk .no .. => true | _ => false) && b.countsDif d x i [] false == some false

/-- A rule for what has none of something asks for a place that another has already, or asks for as well: then one of them does have some.
It is given the first that is free and is not in a row with it. -/
def Sight.joined (b : Sight) (rules : List (Target × List Dif)) (d : PartialModel) : Option PartialModel :=
  let elements := List.range d.elements.size
  rules.findSome? fun (s, ds) => do
    guard (b.lacking s)
    -- Those that ask for a place, and the place.
    let asking := (elements.filter fun i => b.counts d s i [] == some true).flatMap fun i => ds.filterMap fun (.mk q r u t) =>
      if 0 < q.bounds.1 && !b.isGiven r && !b.numericEnd r u && b.countsDif d (.mk (.least q.bounds.1) r u t) i [] false == some false then
        match (b.solve t [some i]).run d with | ([y], _) => some (i, y, r, u) | _ => none
      else none
    asking.findSome? fun (i, y, r, u) => do
      guard (b.fullAt rules d y r !u || (asking.any fun (i', y', r', u') => i != i' && y == y' && r == r' && u == u' && b.fullAt rules (if u then d.line r y i' else d.line r i' y) y r !u))
      (b.flat s).2.findSome? fun (.mk q r u t) => do
        guard (q == .no && b.isWord t && !b.numeric t && !d.none'.contains (i, r, u))
        let row := d.along r (!u) i
        let j ← elements.find? fun j => !row.contains j && !d.none'.contains (j, r, !u) && !b.fullAt rules d j r !u && !d.taken j r !u &&
          b.counts d t j [i] == some true && !b.barred rules (if u then d.line r j i else d.line r i j) j
        return if u then d.line r j i else d.line r i j

/-- What is told not to go to such a thing goes to one as long as that does not have something: then it is given the first that it may still have. -/
def Sight.apartBy (b : Sight) (d : PartialModel) : Option PartialModel :=
  d.barring.toList.findSome? fun (i, .mk _ r u t, out) => (d.at' i).toList.findSome? fun (r', u', j) => do
    guard (r' == r && u' == u && b.counts d t j (i :: out) == some true)
    let (y, r2, u2) ← (b.lacks d t j).find? fun x => !d.none'.contains x
    let (x, z) ← b.ends[r2]?
    let (d', n) := d.add (.thing (b.flat (.word (if u2 then x else z))).1)
    return if u2 then d'.line r2 n y else d'.line r2 y n

mutual
/-- Branching: propagate, and where a rule asks for something that nothing tells of, make it up: first by what holds as long as there is no
more than is built, then a new thing, then a number. What comes out is one case of many; it has to be looked at whether the rules hold. -/
partial def Sight.branch (b : Sight) (rules : List (Target × List Dif)) (d : PartialModel) (tries : Nat := 200) (fresh : Bool := false) (most : Nat := 150) : PartialModel := Id.run do
  let d := b.propagate rules d (fresh := fresh)
  if tries == 0 || most < d.elements.size then return d
  let d := d.sorted
  -- What a rule still asks for, and of what. A rule for what has none of something waits until all else is built: till then there may be one.
  let asked (late : Bool) : List (Target × Nat × Dif × List Nat) := rules.zipIdx.flatMap fun ((s, ds), k) => let lacks := b.lacking s
    if late && !lacks then [] else
    -- Only for what is still asked for something is laid down: most are done, and to list them each time would grow with the square of how many are.
    (b.places d k s).foldr (init := []) fun i rest =>
      if !d.isDone k i false && b.counts d s i [] == some true && (!lacks || (b.counts d s i [] true == some true) != late) then
        ds.foldr (init := rest) fun e@(.mk q r u t) rest =>
          if 0 < q.bounds.1 && !b.isGiven r && b.countsDif d (.mk (.least q.bounds.1) r u t) i [] false == some false then (s, i, e, []) :: rest else rest
      else rest
  let first := (asked false).map (·.2)
  if let some d := b.branchOn rules d first tries fresh false most then return d
  let late := asked true
  -- What holds only for something that is not there waits as long as that is asked for as well: else it is laid down and does not hold any more.
  let places := Std.HashSet.ofList (late.map fun (_, i, .mk _ r u _, _) => (i, r, u))
  let ready := late.filter fun (s, i, .mk _ r u _, _) => (b.lacks d s i).all fun x => x == (i, r, u) || !places.contains x
  let late := (if ready.isEmpty then late else ready).map (·.2)
  -- What is told to have none comes before what has none as yet.
  let sure (i : Nat) := rules.any fun (s, _) => b.lacking s && b.counts d s i [] == some true &&
    (b.flat s).2.any fun (.mk q r u t) => q == .no && b.isWord t && !b.numeric t && d.none'.contains (i, r, u)
  let (told, open') := late.partition fun (i, _, _) => sure i
  if let some d := b.branchOn rules d told tries fresh false most then return d
  if let some d := b.joined rules d then return b.branch rules d (tries - 1) fresh most
  if let some d := b.branchOn rules d (first ++ told ++ open') tries fresh (most := most) then return d
  -- Nothing more comes to them: what has not got something by now is without it.
  let e := b.merge rules d (late := true)
  if e.unified != d.unified then return b.branch rules e (tries - 1) fresh most
  return match b.apartBy d with | some d => b.branch rules d (tries - 1) fresh most | none => d
/-- The next choice for what is asked for, and what comes after it. -/
partial def Sight.branchOn (b : Sight) (rules : List (Target × List Dif)) (d : PartialModel) (asks : List (Nat × Dif × List Nat)) (tries : Nat) (fresh : Bool) (numbers : Bool := true) (most : Nat := 150) : Option PartialModel := Id.run do
  let still (d : PartialModel) (i : Nat) (out : List Nat) : Dif → Bool := fun (.mk q r u t) => b.countsDif d (.mk (.least q.bounds.1) r u t) i out false == some false
  -- Where the rules allow no other thing than the one that is there, what is asked of it is asked in its place.
  let there (i : Nat) (r : Name) (u : Bool) (t : Target) : Option Nat := if b.isWord t then none else (b.theOne rules d i r u t).orElse fun _ =>
    if d.apart || !b.fullAt rules d i r u then none else ((d.at' i).find? fun (r', u', _) => r' == r && u' == u).map (·.2.2)
  let rec within (deep : Nat) (i : Nat) (dif : Dif) (out : List Nat) : List (Nat × Dif × List Nat) := match deep, dif with
    | deep + 1, .mk _ r u t =>
      match there i r u t with
      | some y => if b.numericEnd r u then [(i, dif, out)] else
        ((b.flat t).2.filter fun e => (match e with | .mk q r' _ _ => 0 < q.bounds.1 && !b.isGiven r') && still d y (i :: out) e).flatMap (within deep y · (i :: out))
      | none => [(i, dif, out)]
    | 0, _ => [(i, dif, out)]
  -- What it is asked not to have is told of it as well.
  let rec bare (deep : Nat) (i : Nat) (dif : Dif) : List (Nat × Name × Bool) := match deep, dif with
    | deep + 1, .mk _ r u t => match there i r u t with
      | some y => if b.numericEnd r u then [] else (b.flat t).2.flatMap fun e@(.mk q r' u' t') =>
        if q == .no && b.isWord t' && !b.numeric t' then (if d.none'.contains (y, r', u') then [] else [(y, r', u')])
        else if 0 < q.bounds.1 && !b.isGiven r' then bare deep y e else []
      | none => []
    | 0, _ => []
  let bared := asks.flatMap fun (i, dif, _) => bare 9 i dif
  if !bared.isEmpty then return some (b.branch rules (bared.foldl (fun d (y, r, u) => d.never y r u) d) (tries - 1) fresh most)
  let open' := asks.flatMap fun (i, dif, out) => within 9 i dif out
  let one (d : PartialModel) (i : Nat) (out : List Nat) (r : Name) (u : Bool) (t : Target) : Option PartialModel :=
    match (b.solve t (some i :: out.map some)).run d with
    | ([y], e) => if b.fullAt rules d y r !u || (fresh && u && d.taken y r !u) then none else return if u then e.line r y i else e.line r i y
    | _ => none
  let found (numbers : Bool) : Option PartialModel := open'.findSome? fun (i, .mk _ r u t, out) => do
    guard (b.numericEnd r u == numbers && !b.fullAt rules d i r u)
    one d i out r u t
  -- All that was seen to be asked for is built before it is looked again; what was met on the way is left out.
  let mut e := d
  let mut left := tries
  for (i, dif, out) in open' do
    let .mk _ r u t := dif
    if 0 < left && !b.numericEnd r u && still e i out dif && !b.fullAt rules e i r u && (b.theOne rules e i r u t).isNone then
      if let some e' := one e i out r u t then
        e := e'
        left := left - 1
  if left < tries then return some (b.branch rules e left fresh most)
  let plain := open'.filter fun (_, .mk _ _ _ t, _) => b.isWord t
  let full := b.fullAt rules d
  -- What another rule settles is left to that rule: a new thing is built for it only where nothing else is left to build.
  let settled (i : Nat) : Dif → Bool := fun (.mk _ r u t) => b.isWord t && open'.any fun (j, .mk _ r' u' t', _) => i == j && r == r' && u == u' && !b.isWord t'
  for some' in (if d.apart then [] else [open'.filter fun (_, .mk _ _ _ t, _) => !b.isWord t]) ++ [plain.filter fun (i, d, _) => !settled i d, open'] do
    for (i, dif, out) in some' do
      let .mk _ r u t := dif
      if 0 < left && !b.numeric t && (match t with | .word _ | .con .. => true | _ => false) && still e i out dif && !b.fullAt rules e i r u && (b.theOne rules e i r u t).isNone then
        -- `fresh`: each line has its own thing at the end, so that what differs can differ.
        let there := if b.isWord t && !fresh then (e.at' i).find? fun (_, _, j) => e.elements[j]? == some (.thing (b.flat t).1) else none
        let next := match there with
          | some (_, _, j) => some (if u then e.line r j i else e.line r i j)
          | none => (if left < tries then one e i out r u t else none).orElse fun _ =>
            let (d', j) := e.add (.thing (b.flat t).1)
            b.construct t j (i :: out) (if u then d'.line r j i else d'.line r i j) true (rules := rules)
        if let some e' := next then
          e := e'
          left := left - 1
    if left < tries then return some (b.branch rules e left fresh most)
  -- A number is told by a thing that is not there yet: the thing is built, and the number is any until it is told.
  for (i, .mk _ r u t, out) in open' do
    if !d.apart && b.numericEnd r u && !b.isWord t && (b.flat t).2.any (fun (.mk q r' u' t') => 0 < q.bounds.1 && u' && !b.isGiven r' &&
        (match t' with | .con .. => !b.numeric t' && !b.isWord t' | _ => false) && ((b.solve t' (none :: some i :: out.map some)).run d).1.isEmpty) then
      let (d', j) := match (d.at' i).find? fun (r', u', _) => r' == r && u' == u with
        | some (_, _, j) => (d, j)
        | none => b.anyFor d t
      if let some d' := b.construct t j (i :: out) (d'.line r i j) true (rules := rules) then
        if d'.lines != d.lines then return some (b.branch rules d' (tries - 1) fresh most)
  -- What is asked of the one that is there.
  for (i, dif, out) in asks do
    let .mk _ r u t := dif
    if full i r u || (b.theOne rules d i r u t).isSome then
      let d' := ((b.ask dif i out rules fresh).run d).2
      if d'.lines != d.lines then return some (b.branch rules d' (tries - 1) fresh most)
  -- A number is chosen only when nothing else is left to build.
  unless numbers do return none
  if let some d := found true then return some (b.branch rules d (tries - 1) fresh most)
  -- A number that a rule would tell, if only those before it were there, waits for them: it is tried with any number for each.
  let mut tried := d
  for (i, .mk _ r u _, _) in open' do
    if b.numericEnd r u && !tried.taken i r u then
      let (d', j) := tried.any
      tried := d'.line r i j
  let telling := rules.filterMap fun (s, ds) =>
    let rs := ds.filterMap fun (.mk q r u t) => if 0 < q.bounds.1 && !u && !b.isWord t && b.numericEnd r u then some r else none
    if rs.isEmpty then none else some (s, rs)
  let waits (i : Nat) (r : Name) : Bool := telling.any fun (s, rs) => rs.contains r && b.counts tried s i [] == some true
  let free := plain.filter fun (i, .mk _ r _ t, _) => b.numeric t && !waits i r
  let mut told := d
  for (i, .mk _ r u t, _) in (if free.isEmpty then plain else free) do
    -- A number that another rule settles is left to that rule.
    if b.numeric t && !open'.any (fun (j, .mk _ r' _ t', _) => i == j && r == r' && !b.isWord t') && !told.taken i r u then
      let (d', j) := if fresh then told.any else told.number 0
      told := d'.line r i j
  if told.lines != d.lines then return some (b.branch rules told (tries - 1) fresh most)
  -- Last, a number of which more is asked: the one that is there or any, with what is asked of it.
  for (i, .mk _ r u t, out) in open' do
    if b.numericEnd r u && !b.isWord t && (match t with | .con .. => true | _ => false) then
      let (d', j) := match (d.at' i).find? fun (r', u', _) => r' == r && u' == u with
        | some (_, _, j) => (d, j)
        | none => if fresh then b.anyFor d t else d.number (b.least t)
      if let some d' := b.construct t j (i :: out) (d'.line r i j) true (rules := rules) then
        if d'.lines != d.lines then return some (b.branch rules d' (tries - 1) fresh most)
  return none
end

end Cscl
