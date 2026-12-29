import Evidence.Model.Joiner

/-! The model that is found for a law keeps all the laws, also where what holds of one thing hangs on what another does not have. Rows are counted
up in twos: each is told apart by its lowest mark and by the row above it. -/

set_option autoImplicit false

open Lean Cscl

namespace Cscl.LawKept

def con (g : Name) (ds : List Dif) : Target := .con g ds
def odd (more : List Dif := []) : Target := con `row (.mk .some `sets false (.word `mark) :: more)
def even (more : List Dif := []) : Target := con `row (.mk .no `sets false (.word `mark) :: more)
def after (t : Target) (more : List Dif := []) : Target := con `row (.mk .some `goes_to true t :: more)

def book : Book := [
  { name := `row }, { name := `mark }, { name := `place },
  { name := `rests_on, ends := some (`row, `row) }, { name := `goes_to, ends := some (`row, `row) }, { name := `sets, ends := some (`row, `mark) },
  { name := `stands_at, ends := some (`place, `row) }, { name := `leads, ends := some (`place, `place) }].foldl (fun (b : Book) (e : Entry) => b.push e) {}

def law (name : Name) (subject says : Target) : Record := { name, what := { norm := false, all := true, denied := false, subject, says } }
def one (r : Name) (u : Bool) (t : Name) : Dif := .mk (.most 1) r u (.word t)

def above (t : Target) : Target := con `row [.mk .some `rests_on true t]
def laws : Array Record := #[
  law `one_row (.word `row) (con `row [one `rests_on false `row, one `goes_to false `row, one `goes_to true `row, one `sets false `mark]),
  law `one_mark (.word `mark) (con `mark [one `sets true `row]),
  law `up (after even) (con `row [.mk .some `sets false (con `mark [.mk .some `sets true (.word `row)])]),
  law `kept (after (even [.mk .some `rests_on false (.word `row)])) (con `row [.mk .some `rests_on false (above (con `row [.mk .some `goes_to false (.outer 2 `row)]))]),
  law `down (after odd) (con `row [.mk .no `sets false (.word `mark)]),
  law `carried (after odd) (con `row [.mk .some `rests_on false (after (above (con `row [.mk .some `goes_to false (.outer 3 `row)])))]),
  law `one_place (.word `place) (con `place [.mk (.just 1) `stands_at false (.word `row), one `leads false `place, one `leads true `place]),
  law `counted (con `place [.mk .some `leads true (.word `place)])
    (con `place [.mk .some `stands_at false (after (con `row [.mk .some `stands_at true (con `place [.mk .some `leads false (.outer 3 `place)])]))]),
  law `first (con `place [.mk .no `leads true (.word `place)]) (con `place [.mk .some `stands_at false (even [.mk .some `rests_on false (even [.mk .some `rests_on false even])])])]

/-- So many places in a row. -/
def chain : Nat → Target
  | 0 => .word `place
  | n + 1 => con `place [.mk .some `leads false (chain n)]

def broken (n : Nat) : Option (List Name) := (book.findModel (chain n) (Book.rules laws book) (branching := true)).map fun (d, _) =>
  (laws.toList.filter fun r => book.holdsIn d r.what != some true).map (·.name)

/-- info: [some [], some [], some [], some [], some []] -/
#guard_msgs in #eval (List.range 5).map fun n => broken (n + 1)

end Cscl.LawKept
