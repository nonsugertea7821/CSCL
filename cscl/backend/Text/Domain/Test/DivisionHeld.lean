import Text.Domain.Placer

/-! How the species of a genus are told apart, asked by itself: over how many axes, and for each count of the one there is, which species allow
it. To be divided well is to have one axis and to have each count allowed by just one. -/

set_option autoImplicit false

open Lean Cscl

namespace Cscl.DivisionHeld

def asks (q : Quant) : Dif := .mk q `asks false (.word `domain)
def writes (q : Quant) : Dif := .mk q `writes false (.word `file)

def told (species : List (List Dif)) : Nat × List (Nat × List Nat) := ((division species).1.length, (division species).2)

-- Without and with.
/-- info: (1, [(0, [0]), (1, [1]), (2, [1])]) -/
#guard_msgs in #eval told [[asks .no], [asks .some]]
-- By two morphisms.
/-- info: (2, []) -/
#guard_msgs in #eval told [[asks .no, writes .no], [asks .some], [writes .some]]
-- The other side of one morphism is another axis.
/-- info: (2, []) -/
#guard_msgs in #eval told [[asks .no], [.mk .some `asks true (.word `domain)]]
-- Two that overlap at 2.
/-- info: (1, [(0, [0]), (1, [0]), (2, [0, 1]), (3, [1])]) -/
#guard_msgs in #eval told [[asks (.most 2)], [asks (.least 2)]]
-- Three that leave 2 out.
/-- info: (1, [(0, [0]), (1, [1]), (2, []), (3, [2]), (4, [2])]) -/
#guard_msgs in #eval told [[asks .no], [asks (.just 1)], [asks (.least 3)]]

end Cscl.DivisionHeld
