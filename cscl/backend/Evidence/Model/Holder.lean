import Evidence.Model.Finder
import Meaning.Statement

/-! Takes a model and tells whether statements hold in it; gives one in which they do. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

def Book.rules (rs : Array Record) (b : Book) (each : Bool := false) : List (Target × List Dif) :=
  let all := (rs.toList.filter fun r => r.what.all && !r.what.denied).map fun r => (r.what.subject, (b.flat r.what.says).2)
  -- Where there is at most one thing to go to, all that is told of it is told of the same: it is looked for by all of it together.
  let one (r : Name) (u : Bool) := all.any fun (_, ds) => ds.any fun (.mk q r' u' t) => r == r' && u == u' && b.isWord t && q.bounds.2 == some 1
  -- `each`: after that by each alone, where nothing is chosen: what one of them finds is the one of which the others are asked.
  let joined := all.map fun (s, ds) => (s, ds.flatMap fun
    | .mk .some r u (.con g es) => if !one r u then [.mk .some r u (.con g es)] else
      let whole := all.flatMap fun (s', ds') => if !s.beq s' then [] else ds'.flatMap fun
        | .mk .some r' u' (.con g' es') => if r == r' && u == u' && (b.flat (.word g)).1 == (b.flat (.word g')).1 then (b.flat (.con g' es')).2 else []
        | _ => []
      .mk .some r u (.con g whole) :: if !each || whole.length == (b.flat (.con g es)).2.length then [] else [.mk .some r u (.con g es)]
    | d => [d])
  joined

/-- How much is told of `w` by the laws of its own domain: a long program is told in parts, and one part is joined to the next by such a law. -/
def Book.toldByLaws (b : Book) (w : Name) (facts : Array Record) : Nat :=
  (facts.filter fun r => r.name.getPrefix == w.getPrefix && r.what.all && !r.what.norm).foldl (fun n r => n + (b.deep r.what.says).things) 0

/-- Does the statement, its words written out, hold in the model? -/
def Sight.holdsIn (b : Sight) (d : PartialModel) (s : Statement) : Option Bool := do
  let (g, number) := (b.head s.subject, b.numeric s.subject)
  -- That all are so holds where no case is, that some is not.
  let mut held := s.all
  for h : i in [0:d.elements.size] do
    -- What is of another kind does not fall under it: of most that is laid down there is no case at all.
    if !(match d.elements[i] with | .thing k => k == g | .number _ => number) then continue
    if !(← b.counts d s.subject i []) then continue
    let one := (← b.counts d s.says i []) != s.denied
    held := if s.all then held && one else held || one
  return held

/-- Is there a thing in the model that falls under it, and of which `also` is so? -/
def Sight.hasCase (b : Sight) (d : PartialModel) (t : Target) (also : Nat → Bool := fun _ => true) : Bool := Id.run do
  let (g, number) := (b.head t, b.numeric t)
  for h : i in [0:d.elements.size] do
    if (match d.elements[i] with | .thing k => k == g | .number _ => number) && b.counts d t i [] == some true && also i then return true
  return false

/-- Does the statement hold in the model? -/
def Book.holdsIn (b : Book) (d : PartialModel) (s : Statement) : Option Bool :=
  b.sight.holdsIn d { s with subject := b.deep s.subject, says := b.deep s.says }

/-- Do they all hold in it? What the words stand for is looked up once for all of them. -/
def Sight.allHold (sight : Sight) (d : PartialModel) (rs : List Record) : Option Bool := rs.allM fun r => sight.holdsIn d r.what
def Book.allHold (b : Book) (d : PartialModel) (rs : List Record) : Option Bool := b.sight.allHold d rs

mutual
/-- What is told, with "some" in place of "no". -/
partial def Target.unbarred : Target → Target
  | .con g ds => .con g (ds.map Dif.unbarred)
  | t => t
partial def Dif.unbarred : Dif → Dif
  | .mk q r u t => .mk (if q == .no then .some else q) r u t.unbarred
end

/-- Where laws tell two cases apart of which one denies what the other says, a model falls into the one that denies, as nothing is built
that is not asked for. These are the other ones: what is of the genus is of that kind. -/
def Book.cases (b : Book) (rs : Array Record) : List (Target × List Dif) :=
  let heads := (rs.toList.filter (·.what.all)).filterMap fun r => match r.what.subject with
    | .word n | .con n _ => (b.form? n).map fun (g, ds) => (g, ds)
    | _ => none
  heads.filterMap fun (g, ds) =>
    let one := Target.con g ds
    if heads.any fun (h, es) => !one.beq (.con h es) && one.beq (Target.con h es).unbarred then some (.word g, ds) else none

/-- "Every file is a file in which at most one such piece lies": by which of these does it follow, by `Sight.single`? -/
def Book.singleBy (b : Book) (rs : Array Record) (s : Statement) : Option (Array Record) := do
  guard (s.all && !s.denied && (b.flat s.subject).2.isEmpty)
  let ds := (b.flat s.says).2
  guard (!ds.isEmpty && ds.all fun (.mk q _ u t) => u && q.bounds == (0, some 1) && !b.numeric t && !(b.flat t).2.isEmpty)
  let ruling := rs.filter fun r => r.what.all && !r.what.denied
  let rules := ruling.toList.map fun r => (b.deep r.what.subject, (b.flat r.what.says).2.map b.deepDif)
  let sight := b.roots.sight
  let by' ← ds.mapM fun (.mk _ r _ t) => sight.single (sight.singling rules) r (b.deep t)
  return by'.flatten.eraseDups.toArray.filterMap (ruling[·]?)

/-- A model of a thing that is `s`, in which all of them hold, and what else is asked. That there is none says nothing. `suppose` only
guides the model: that it holds is not asked. -/
def Book.modelWith (b : Book) (rs : Array Record) (s : Target) (more : PartialModel → Option Bool := fun _ => some true) (fresh : Bool := false)
    (suppose : List (Target × List Dif) := []) : Option PartialModel :=
  -- One that is left half built is thrown away whole, and the next way is tried: a few more steps cost less than that.
  (b.findModel s (suppose ++ Book.rules rs b) (branching := true) (fresh := fresh) (steps := 400)).bind fun (d, _) => do if (← b.allHold d rs.toList) && (← more d) then some d else none

def Book.hasModelWith (b : Book) (rs : Array Record) (s : Target) (more : PartialModel → Option Bool := fun _ => some true) (fresh : Bool := false)
    (suppose : List (Target × List Dif) := []) : Bool := (b.modelWith rs s more fresh suppose).isSome

/-- What does not hold in the case that comes nearest: those of `rs`, and whether what else is asked does not. Nothing, if none can be built. -/
def Book.breaks (b : Book) (rs : Array Record) (s : Target) (also : Statement) : Option (List Name × Bool × PartialModel) :=
  let found := [false, true].filterMap fun fresh => (b.findModel s (Book.rules rs b) (branching := true) (fresh := fresh) (apart := true)).map fun (d, _) =>
    ((rs.toList.filter fun r => b.holdsIn d r.what != some true).map (·.name), b.holdsIn d also != some true, d)
  found.foldl (fun least x => match least with | some y => if x.1.length < y.1.length then some x else least | none => some x) none

end Cscl
