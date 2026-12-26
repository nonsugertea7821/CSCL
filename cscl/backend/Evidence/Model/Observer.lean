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

end Cscl
