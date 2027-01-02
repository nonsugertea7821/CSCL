import Evidence.Model.Holder

/-! Takes what was seen and tells whether there is a case of it in which all that is claimed holds. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- What was seen, as one thing in which all of it is so: of "some a is b", one thing that is both. -/
def Book.seen (b : Book) (s : Statement) : Target :=
  if s.all || s.denied then s.subject else let (g, ds) := b.flat s.subject; .con g (ds ++ (b.flat s.says).2)

/-- Is there a case of what was seen in which all that is claimed holds? -/
def Book.fits (b : Book) (facts : Array Record) (s : Statement) : Bool :=
  let built (suppose : List (Target × List Dif)) := [false, true].any fun fresh => b.hasModelWith facts (b.seen s) (fun d => b.holdsIn d s) fresh suppose
  built [] || (b.cases facts).any fun c => built [c]

/-- What is the same for all that was seen, held against the same laws: it is found once. What grows with the laws is not done anew for each. -/
structure Observer where
  book : Book
  facts : Array Record
  rules : List (Target × List Dif)
  roots : Sight
  /-- As the words stand in the laws: by this it is seen whether the laws hold in a case. -/
  whole : Sight
  /-- What is of the genus is of that kind: the other ones of the cases that the laws tell apart. -/
  cases : List (Target × List Dif)
  /-- The rules that can have something to tell, by the words of what was seen; with each of the cases supposed, by its place, from 1 on. -/
  compiled : Std.HashMap (Nat × List Name) CompiledRules := {}

def Book.observer (b : Book) (facts : Array Record) : Observer :=
  { book := b, facts, rules := Book.rules facts b, roots := b.roots.sight, whole := b.sight, cases := b.cases facts }

def Observer.compiledFor (o : Observer) (seen : Target) (place : Nat) (suppose : List (Target × List Dif)) : CompiledRules × Observer :=
  let b := o.book
  let words := ((Std.HashSet.ofList (seen.wordsIn [])).toArray.qsort Name.quickLt).toList
  match o.compiled[(place, words)]? with
  | some c => (c, o)
  | none =>
    let c := b.compile o.roots ((b.rulesFor [seen] (suppose ++ o.rules)).map fun ((s, ds) : Target × List Dif) => (b.deep s, ds.map b.deepDif)) [] true
    (c, { o with compiled := o.compiled.insert (place, words) c })

/-- As `Book.fits`. -/
def Observer.fits (o : Observer) (s : Statement) : Bool × Observer := Id.run do
  -- Written out: of each number that is written the same is told, whichever it is.
  let seen := o.book.deep (o.book.seen s)
  let claimed := { s with subject := o.book.deep s.subject, says := o.book.deep s.says }
  let mut o := o
  for (suppose, place) in ([] :: o.cases.map ([·])).zipIdx do
    let (c, next) := o.compiledFor seen place suppose
    o := next
    for fresh in [false, true] do
      if let some d := o.book.findModelBy o.roots [seen] c.source (branching := true) (fresh := fresh) (steps := 400) (compiled := some c) then
        if (o.whole.allHold d o.facts.toList) == some true && o.whole.holdsIn d claimed == some true then return (true, o)
  return (false, o)

/-- As `Book.breaks`, of what was seen. -/
def Observer.breaks (o : Observer) (s : Statement) : Option (List Name × Bool × PartialModel) :=
  let seen := o.book.deep (o.book.seen s)
  let claimed := { s with subject := o.book.deep s.subject, says := o.book.deep s.says }
  let (c, _) := o.compiledFor seen 0 []
  let found := [false, true].filterMap fun fresh => (o.book.findModelBy o.roots [seen] c.source (branching := true) (fresh := fresh) (apart := true) (compiled := some c)).map fun d =>
    ((o.facts.toList.filter fun r => o.whole.holdsIn d r.what != some true).map (·.name), o.whole.holdsIn d claimed != some true, d)
  found.foldl (fun least x => match least with | some y => if x.1.length < y.1.length then some x else least | none => some x) none

end Cscl
