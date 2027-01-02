import Evidence.Model.Holder
import Evidence.Model.Sampler
import Evidence.Trait.Counter

/-! Takes many statements and gives one model in which all of them hold and each is about something. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- A model in which the premises hold and `s`, said of every thing, does not: then it does not follow from them. -/
def Book.countermodel (b : Book) (rs : Array Record) (s : Statement) : Option PartialModel :=
  if !s.all then none else [false, true].findSome? fun fresh => (b.denying s.subject s.says s.denied).findSome? fun x => b.modelWith rs x (fresh := fresh) fun d => (b.holdsIn d s).map (!·)

def Book.hasCountermodel (b : Book) (rs : Array Record) (s : Statement) : Bool := (b.countermodel rs s).isSome

/-- Is it such a model? To see that takes far less than to find one. -/
def Book.refutes (b : Book) (rs : Array Record) (s : Statement) (d : PartialModel) : Bool :=
  s.all && b.allHold d rs.toList == some true && b.holdsIn d s == some false

/-- Where the laws read a line, by its morphism and its way: how one comes to there from the thing that the law is told of, the last step first, and which
laws read it so. Of those in `whole` this is not told, as they speak of more than lines: they are looked at everywhere. -/
structure InvertedIndex where
  whole : Array Nat := #[]
  readers : Std.HashMap (Name × Bool) (Array (List (Name × Bool) × Array Nat)) := {}

/-- The lines that are read to see whether a thing falls under it, each with the way there; `none` where more than lines is read. -/
partial def Sight.linesRead (b : Sight) (t : Target) (way : List (Name × Bool) := []) : Option (List (Name × Bool × List (Name × Bool))) := match t with
  | .said .. => none
  | t => (b.told t).foldlM (init := []) fun l (.mk _ r u t) =>
    if b.isOrder r then some l else
    if b.isNext r then (if b.isWord t then some l else none) else
    (b.linesRead t ((r, u) :: way)).map fun more => (r, u, way) :: more ++ l

def Sight.invertedIndex (b : Sight) (laws : Array Record) : InvertedIndex := Id.run do
  let mut whole := #[]
  let mut by' : Std.HashMap (Name × Bool × List (Name × Bool)) (Array Nat) := {}
  for (law, k) in laws.zipIdx do
    let read := if law.what.all then (b.linesRead law.what.subject).bind fun l => (b.linesRead law.what.says).map (l ++ ·) else none
    match read with
    | none => whole := whole.push k
    | some l => for x in l do by' := by'.alter x fun ks => let ks := ks.getD #[]; some (if ks.back? == some k then ks else ks.push k)
  return { whole, readers := by'.fold (init := {}) fun m (r, u, way) ks => m.alter (r, u) fun l => some ((l.getD #[]).push (way, ks)) }

/-- A model in which all the laws hold is changed at these lines only, each told by its morphism, its way and the thing it leaves: is there one of the laws
that `counted` takes and that does not hold any more? Only where a changed line is read can that be: at a thing from which a law comes to it. -/
def Sight.brokenNear (b : Sight) (laws : Array Record) (readers : InvertedIndex) (d : PartialModel) (changed : List (Name × Bool × Nat)) (counted : Record → Bool) : Bool :=
  let fails (k i : Nat) : Bool := (laws[k]?).any fun law => match b.counts d law.what.subject i [] with
    | some false => false
    | some true => b.counts d law.what.says i [] != some (!law.what.denied) && counted law
    | none => counted law
  (changed.any fun (r, u, i) => (readers.readers.getD (r, u) #[]).any fun (way, ks) =>
    let starts := way.foldl (init := [i]) fun l (r, u) => l.flatMap fun j => (d.at' j).toList.filterMap fun (r', u', k) => if r' == r && u' == !u then some k else none
    starts.any fun i => ks.any (fails · i)) ||
  readers.whole.any fun k => (laws[k]?).any fun law => counted law && b.holdsIn d law.what != some true

/-- A case in which the statement holds, changed in one place so that it may not: a line it speaks of is taken away, or goes to another thing of the
same kind. To build such a case from nothing for each law would grow with the laws times the size of the case, and so would looking at all of it for each.
Given with each are the thing at which the statement may fail and the lines that are changed. -/
def Sight.altered (sight : Sight) (s : Statement) (d : PartialModel) (tries : Nat := 4) : List (PartialModel × Nat × List (Name × Bool × Nat)) := Id.run do
  if !s.all || s.denied then return []
  let subject := s.subject
  let some x := (List.range d.elements.size).find? fun i => sight.counts d subject i [] == some true | return []
  let mut out := []
  for .mk _ r u t in sight.told s.says do
    if sight.isGiven r then continue
    for (_, _, y) in ((d.at' x).filter fun (r', u', y) => r' == r && u' == u && sight.counts d t y [x] == some true).toList.take 1 do
      let less := { d with lines := (d.lines.modify x (·.erase (r, u, y))).modify y (·.erase (r, !u, x)) }
      let changed := [(r, u, x), (r, !u, y)]
      let mut others := #[]
      for z in [0:d.elements.size] do
        if others.size == tries then break
        if z != y && z != x && d.sameKind y z then others := others.push z
      out := out ++ (less, x, changed) :: others.toList.map fun z => (if u then less.line r z x else less.line r x z, x, (r, !u, z) :: changed)
  return out

/-- Is it a case in which the premises hold and the statement does not? -/
def Sight.refutedNear (b : Sight) (laws : Array Record) (readers : InvertedIndex) (premises : Array Record) (s : Statement) :
    PartialModel × Nat × List (Name × Bool × Nat) → Bool := fun (d, x, changed) =>
  b.counts d s.subject x [] == some true && b.counts d s.says x [] == some false &&
    !b.brokenNear laws readers d changed fun law => premises.any (·.name == law.name)

/-- "Every number": there are numbers in every model, so none has to be made for it. -/
def Book.anyNumber (b : Book) (s : Target) : Bool := b.numeric s && (b.flat s).2.isEmpty

/-- One model in which all of them hold, and each is about something. -/
def Book.satisfiable (b : Book) (rs : Array Record) : Bool :=
  [false, true].any fun fresh =>
    ((b.findModelOf ((rs.toList.map (·.what.subject)).filter fun s => !b.anyNumber s) (Book.rules rs b) (branching := true) (fresh := fresh)).bind fun d => b.allHold d rs.toList).getD false

/-- A key constraint: what is one with a number. Each has one, no two have the same, and nothing else goes out from it. Of these there is one for each number however many models
are laid side by side, so they are shared as numbers are. With each, the morphism that leads to its key. -/
def Book.keyed (b : Book) (rs : Array Record) : List (Name × Name) := (rs.toList.filter fun r => r.what.all && !r.what.denied).flatMap fun r =>
  let (g, own) := b.flat r.what.subject
  let ds := (b.flat r.what.says).2
  if !own.isEmpty then [] else ds.filterMap fun (.mk q m u t) => match t with
    | .con _ [.mk q' m' true w] =>
      if 0 < q.bounds.1 && !u && m == m' && q'.bounds.2 == some 1 && b.numeric t && b.isWord w && (b.flat w).1 == g && (b.flat w).2.isEmpty &&
        ds.any (fun (.mk one m' u' t) => m == m' && !u' && one.bounds == (1, some 1) && b.isWord t) &&
        b.all.all (fun e => e.name == m || e.ends.all fun (x, _) => (b.flat (.word x)).1 != g) then some (g, m) else none
    | _ => none

mutual
/-- Does what is told of the things themselves stay as it is, when another model that shares nothing but the numbers is laid beside it?
A number then has more lines than before, so what is counted along them has to be tied, thing by thing, to one that is spoken of already:
what is tied to it so is in its own model. `keyed`: what is shared with the numbers. -/
partial def Book.alone (b : Book) (keyed : List (Name × Name)) (t : Target) : Bool := match t with
  | .con .. => (b.flat t).2.all fun d => b.aloneDif keyed d
  | .word _ => (b.flat t).2.all fun d => b.aloneDif keyed d
  | .said .. => false
  | _ => true
partial def Book.aloneDif (b : Book) (keyed : List (Name × Name)) : Dif → Bool
  | .mk q r u t =>
    let shared := u && ((b.entry? r).bind (·.ends)).any fun (_, y) => b.numeric (.word y) || keyed.any (·.1 == (b.flat (.word y)).1)
    b.alone keyed t && (!shared || b.isGiven r || keyed.any (·.2 == r) || b.tied t)
partial def Book.tied (b : Book) (t : Target) : Bool := match t with
  | .outer _ n => n != .anonymous && !b.numeric (.word n)
  | .con .. => !b.numeric t && (b.flat t).2.any fun (.mk q _ _ t) => 0 < q.bounds.1 && b.tied t
  | _ => false
end

mutual
/-- Is it only told that there is something, and not how many at most, or that there is none? Then it stays so with whatever is laid beside it. -/
partial def Book.lasting (b : Book) (t : Target) : Bool := match t with
  | .con .. | .word _ => (b.flat t).2.all b.lastingDif
  | .said .. => false
  | _ => true
partial def Book.lastingDif (b : Book) : Dif → Bool
  | .mk q _ _ t => 0 < q.bounds.1 && q.bounds.2.isNone && b.lasting t
end

mutual
partial def Target.speaksOf (ns : List Name) : Target → Bool
  | .word n => ns.contains n
  | .con g ds => ns.contains g || ds.any (Dif.speaksOf ns)
  | _ => false
partial def Dif.speaksOf (ns : List Name) : Dif → Bool
  | .mk _ _ _ t => t.speaksOf ns
end

/-- Do all hold in the model, and is there an `s` in it? -/
def Book.stillModel (b : Book) (rs : Array Record) (s : Target) (d : PartialModel) : Bool :=
  let s := b.deep s
  let sight := b.sight
  sight.hasCase d s && b.allHold d rs.toList == some true

/-- Is there a case of `s` in which all hold? Built for itself first; else as a part of what is defined by it, the last defined first: what
stands in a row with others may have no case but there. `more`: how much is told of it by laws and not by its words, which is to be built as well. -/
def Book.modelFor (b : Book) (rs : Array Record) (s : Target) (more : Nat := 0) : Option PartialModel :=
  let rules := Book.rules rs b
  let alone := [(false, false), (false, true), (true, false)].findSome? fun (fresh, blocking) => (b.findModel s rules (branching := true) (fresh := fresh) (steps := 200 + 2 * more) (more := more) (blocking := blocking)).bind fun (d, _) =>
    if b.allHold d rs.toList == some true then some d else none
  alone.orElse fun _ => Id.run do
    let head := match s with | .word n | .con n _ => n | _ => .anonymous
    let wider := b.all.foldl (init := [head]) fun ns e => match e.form with
      | some (g, ds) => if (Target.con g ds).speaksOf ns then e.name :: ns else ns
      | none => ns
    return (wider.filter (· != head)).take 2 |>.findSome? fun w => [false, true].findSome? fun branching =>
      (b.findModel (.word w) rules (branching := branching) (steps := 200 + 2 * more) (more := more)).bind fun (d, _) => if b.stillModel rs s d then some d else none

/-- The same words, telling the same: a name can be given again after what had it was refused. -/
def Record.same (r q : Record) : Bool :=
  r.name == q.name && r.what.norm == q.what.norm && r.what.all == q.what.all && r.what.denied == q.what.denied &&
    r.what.subject.beq q.what.subject && r.what.says.beq q.what.says

/-- Cases that were built before, by the word they were built for. Each is held against all that is laid down whenever it is used. -/
initialize modelsFound : IO.Ref (Std.HashMap String (PartialModel × List Record)) ← IO.mkRef {}

/-- Models that served an earlier version of what is read, by the law: a case of its subject under its name, and one in which it fails under the name after `¬`.
Words and laws may have changed since, so each is looked at as a whole before it is used: it only spares the search. -/
initialize modelsBefore : IO.Ref (Std.HashMap String PartialModel) ← IO.mkRef {}
/-- The models found here in which a law fails that is laid down. -/
initialize countermodels : IO.Ref (Std.HashMap String PartialModel) ← IO.mkRef {}

/-- Those of them that are not among what was seen. -/
def unseen (rs : Array Record) (seen : List Record) : List Record :=
  let by' : Std.HashMap Name (List Record) := seen.foldl (fun m r => m.insert r.name (r :: m.getD r.name [])) {}
  rs.toList.filter fun r => !(by'.getD r.name []).any r.same

unsafe def oneList' (a b : List Record) : Bool := ptrAddrUnsafe a == ptrAddrUnsafe b
/-- Is it one list, in one place? `false` says nothing. -/
@[implemented_by oneList'] opaque oneList (a b : List Record) : Bool

/-- What was seen in a case, what is laid down since, and both together. -/
structure Checked where
  seen : List Record
  new : List Record
  all : List Record
/-- Most cases were seen with the same laws: what is new since is gathered once for all of these, not once for each. It would grow with the words
times the laws else. -/
def Checked.of (known : Array Checked) (rs : Array Record) (seen : List Record) : Array Checked × Checked :=
  match known.find? fun k => oneList k.seen seen with
  | some k => (known, k)
  | none =>
    let new := unseen rs seen
    let k : Checked := { seen, new, all := if new.isEmpty then seen else seen ++ new }
    (known.push k, k)

unsafe def modelAddress' (d : PartialModel) : USize := ptrAddrUnsafe d
/-- Where a model is kept, as long as it is: two at one place are one. `0` says nothing. -/
@[implemented_by modelAddress'] opaque modelAddress (d : PartialModel) : USize

/-- What was found of the models that were looked at, by where they are kept: one model is a case of many laws, and is looked at once for all of them. Each
is held here, so that no other can come to its place. -/
abbrev Evaluated := Std.HashMap USize (Array (PartialModel × List Record × Bool))

/-- Do these laws hold in the model? What was looked at before is not looked at again. -/
def Sight.holdOnce (b : Sight) (evaluated : Evaluated) (d : PartialModel) (new : List Record) : Evaluated × Bool :=
  if new.isEmpty then (evaluated, true) else
  let at' := modelAddress d
  match if at' == 0 then none else (evaluated.getD at' #[]).find? fun (_, l, _) => oneList l new with
  | some (_, _, held) => (evaluated, held)
  | none =>
    let held := b.allHold d new == some true
    (evaluated.insert at' ((evaluated.getD at' #[]).push (d, new, held)), held)

/-- Has each of them a case in which all hold, and can these cases be laid side by side? Then there is one of all. -/
def Book.satisfiableByParts (b : Book) (rs : Array Record) : CommandElabM Bool := do
  let before ← modelsFound.get
  let keyed := b.keyed rs
  unless rs.all (fun r => (before[toString r.name]?.any fun (_, seen) => seen.any r.same) || r.what.all && !r.what.denied && !b.numeric r.what.subject && b.alone keyed r.what.subject && !(r.what.says matches .said ..) && (b.flat r.what.says).2.all fun d => b.aloneDif keyed d || b.lastingDif d) do return false
  let (sight, earlier) := (b.sight, ← modelsBefore.get)
  -- What was seen to hold in a case holds: only what is laid down since is looked at.
  let mut good : Array PartialModel := #[]
  let mut kept : Array PartialModel := #[]
  let mut left : Array Record := #[]
  let mut looked : Array Checked := #[]
  let mut evaluated : Evaluated := {}
  let whole := rs.toList
  for r in rs do
    match (← modelsFound.get)[toString r.name]? with
    | some (d, seen) =>
      let (more, { new, all, .. }) := Checked.of looked rs seen
      looked := more
      let (more, held) := sight.holdOnce evaluated d new
      evaluated := more
      if held then
        unless new.isEmpty do
          modelsFound.modify (·.insert (toString r.name) (d, all))
          good := good.push d
        kept := kept.push d
      else left := left.push r
    | none =>
      -- One case serves many: what was seen here already is not looked at for each of them.
      let there (d : PartialModel) := sight.hasCase d r.what.subject
      let some d := (good.find? there).orElse fun _ => (earlier[toString r.name]?).filter fun d => b.stillModel rs r.what.subject d | left := left.push r
      unless good.any there do good := good.push d
      modelsFound.modify (·.insert (toString r.name) (d, whole))
  -- What the word that stands on the most words stands for is built as it is, with nothing chosen: if all holds in it, it is a case of all that it is about.
  if 1 < left.size then
    let (env, ws) := (← getEnv, b.all.map (·.name))
    let sizes := (b.all.filter (·.form.isSome)).map fun e => ((reach env ws e.name).size, (b.deep (.word e.name)).parts, e.name)
    -- One that goes on without end has no such case: it is left when it is far larger than what the word speaks of.
    if let some (_, n, w) := sizes.foldl (init := none) fun (m : Option (Nat × Nat × Name)) x => if m.any (fun y => x.1 < y.1 || x.1 == y.1 && x.2.1 ≤ y.2.1) then m else some x then
      let more := b.toldByLaws w rs
      if let some (d, _) := b.findModel (.word w) (Book.rules rs b true) (bound := some (200 + 8 * (n + more))) (more := more) then
        if sight.allHold d rs.toList == some true then good := good.push d
  -- One case has room for many: the last laid down is built first, for it stands on the most, and the others are looked for in it.
  for r in left.reverse do
    let there (d : PartialModel) := sight.hasCase d r.what.subject
    let some d := (good.find? there).orElse fun _ => (b.modelFor rs r.what.subject (b.toldByLaws r.name rs)).orElse fun _ =>
      -- One that has no case for itself may have one in a case of another that was kept.
      kept.find? there | return false
    unless good.any there do good := good.push d
    modelsFound.modify (·.insert (toString r.name) (d, whole))
  return true

/-- Is there a case in which all of them hold, and each is about something? Then they do not go against each other. -/
def agree (rs : Array Record) : CommandElabM Bool := do
  let b : Book := entries.getState (← getEnv)
  let there (w : FiniteModel) := rs.toList.mapM fun r => do return Constraint.or (← (w.things r.what.subject).mapM (w.fits r.what.subject))
  -- Each for itself first: that is one small case more, and one large case only where they cannot be laid side by side.
  if (← b.satisfiableByParts rs) || b.satisfiable rs then return true
  return (FiniteModel.find b (rs.map (·.what)) there []).isSome

end Cscl
