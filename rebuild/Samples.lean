import Dict

/-! The sources under `samples/` are CSCL alone. Here they are read, and what they answer is checked. -/

set_option autoImplicit false

namespace Cscl

/--
info: [OK] claim:login / of:locked / gives:locked
---
info: [NO] step:inside / at:0
[STEP] step:login / by:"aaa" / at:0 / password:himitsu / failures:1 / limit:0 / locked:false
[STEP] step:login / by:"himitsu" / at:0 / password:himitsu / failures:0 / limit:30 / locked:false
[OK] step:inside / at:29
[NO] step:inside / at:30
[STEP] step:login / by:"a" / at:30 / password:himitsu / failures:1 / limit:30 / locked:false
[STEP] step:login / by:"b" / at:30 / password:himitsu / failures:2 / limit:30 / locked:false
[STEP] step:login / by:"c" / at:30 / password:himitsu / failures:3 / limit:30 / locked:true
[STEP] step:login / by:"himitsu" / at:30 / password:himitsu / failures:4 / limit:30 / locked:true
[NO] step:inside / at:30
-/
#guard_msgs in #cscl "samples/login.cscl"

/--
info: [OK] claim:login / of:barred / gives:locked
---
info: [OK] claim:note / beside:note / of:account
---
info: [OK] claim:note / beside:clear / of:account
---
info: [OK] claim:sell / beside:open / of:shop
-/
#guard_msgs in #cscl "samples/shop.cscl"

/--
error: [FAIL] code:not_cscl / line:1 / column:0
-/
#guard_msgs in #cscl "samples/refused/given.cscl"

/--
error: [FAIL] code:not_cscl / line:1 / column:0
-/
#guard_msgs in #cscl "samples/refused/lean.cscl"

/--
error: line:7 / [FAIL] claim:login / of:locked / gives:locked / code:not_proved
-/
#guard_msgs in #cscl "samples/refused/no_lock.cscl"

/--
error: line:6 / [FAIL] claim:login / beside:login / of:account / code:not_proved
-/
#guard_msgs in #cscl "samples/refused/race.cscl"

/--
error: [FAIL] code:wrong_side / name:Cscl.login / expected:state
-/
#guard_msgs in #cscl "samples/refused/side.cscl"

/--
warning: [WARN] word:Cscl.vague / code:says_nothing
---
warning: [WARN] word:Cscl.vague / code:built_on_empty / reaches:[Cscl.refers]
---
warning: [WARN] word:Cscl.later / code:built_on_empty / reaches:[Cscl.refers, Cscl.vague]
---
warning: [WARN] word:Cscl.ordered / code:says_nothing
-/
#guard_msgs in #cscl "samples/warned/refers.cscl"

/--
warning: [WARN] word:Cscl.torn / code:never_holds
---
warning: [WARN] word:Cscl.edge / code:never_holds
---
warning: [WARN] claim:clear / of:torn / code:holds_of_nothing
-/
#guard_msgs in #cscl "samples/warned/never.cscl"

/--
info: [OK] claim:login / of:locked / gives:locked
---
info: [OK] claim:login / as:login_code / code:4C8D461E4C8D490149C7C2000000004839C74C0F45C24D0F45D14883F9034C0F43C24D0F43D14C89C24C89D1
---
error: line:22 / [FAIL] claim:login / as:login_code / code:not_proved
-/
#guard_msgs in #cscl "samples/x86/login.cscl"

/--
error: line:20 / [FAIL] claim:login_code / of:held / gives:held / code:not_proved
-/
#guard_msgs in #cscl "samples/x86/round.cscl"

end Cscl
