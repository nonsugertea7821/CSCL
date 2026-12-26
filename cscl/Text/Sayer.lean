import Text.Hearer

/-! Takes a statement and gives its text, if that is read back as this statement and as nothing else. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

def Target.whole (b : Book) (t : Target) : Target := match b.openTarget t with
  | .word n => .con n []
  | t => t

/-- The text of a statement, if it is read back as this statement and as nothing else. -/
def Book.say (b : Book) (s : Statement) : Except String String := do
  let t := b.surface (← b.tellSaid s.norm s.all s.denied s.subject s.says)
  let same (r : Statement) := r.norm == s.norm && r.all == s.all && r.denied == s.denied &&
    Target.beq r.subject (s.subject.whole b) && Target.beq r.says (s.says.whole b)
  match b.hear t with
  | [r] => if same r then return t else throw s!"read_differently / text:\"{t}\""
  | l => throw s!"readings / count:{l.length} / text:\"{t}\""

end Cscl
