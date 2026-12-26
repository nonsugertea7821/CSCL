import Meaning.Statement
import Text.Reader

/-! Takes a text and gives all statements it can be. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- All statements a text can be. -/
def Book.hear (b : Book) (s : String) (free : Bool := false) : List Statement :=
  ((b.hearSaid (b.normal s free).toList { free }).filter b.sound).filterMap fun t => match t with
    | .said norm all denied subject says => some { norm, all, denied, subject, says }
    | _ => none

end Cscl
