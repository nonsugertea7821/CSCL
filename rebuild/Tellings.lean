import Telling

/-! Five concepts and their sentences, from a dictionary of two words. -/

set_option autoImplicit false

namespace Cscl.Tellings

@[word] def number (_ : Nat) : Prop := True
@[word] def after (a b : Nat) : Prop := a > b
concept later is number with after number
concept middle is later with after later
concept first is number with not after number
concept second is later with not after later
concept beside_first is number with after first, not after later

def dict : Dictionary := [(``number, .noun "数"), (``after, .relation ("ある", "より後の") ("どの", "より後でもない"))]

/--
info: later: ある数より後の数
middle: ある「ある数より後の数」より後のある数より後の数
first: どの数より後でもない数
second: どの「ある数より後の数」より後でもないある数より後の数
beside_first: ある「どの数より後でもない数」より後のどの「ある数より後の数」より後でもない数
-/
#guard_msgs in
run_meta do
  let mut out := #[]
  for n in [``later, ``middle, ``first, ``second, ``beside_first] do
    out := out.push s!"{n.getString!}: {← tell dict n}"
  Lean.logInfo ("\n".intercalate out.toList)

end Cscl.Tellings
