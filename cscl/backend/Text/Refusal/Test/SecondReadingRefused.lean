import Text.Refusal.Garbler
import Text.Source.Namer

/-! A later word must not give an earlier text a second reading. The dictionary refuses most such words before they get here, so the part is
asked by itself. The first of the two words is harmless alone. -/

set_option autoImplicit false

open Lean Cscl

namespace Cscl.SecondReadingRefused

#dictionary "dict/ja.cscl"

def told : Array Entry := #[
  { name := `string, text := some (.noun "文字列") },
  { name := `sentence, text := some (.noun "文") },
  { name := `within, text := some (.relation "の中にある" "の中にもない" none) },
  { name := `piece, form := some (`string, [.mk .some `within false (.word `sentence)]) }]
def middle : Entry := { name := `middle, text := some (.noun "文の中") }
def located : Entry := { name := `located, text := some (.relation "にある" "にもない" none) }

/-- What the last of these does to the ones before it. -/
def broken (l : Array Entry) : Elab.Command.CommandElabM (Option (Name × String)) := do
  let b : Book := entries.getState (← getEnv) ++ told ++ l
  return b.broken l.back?

/-- info: none -/
#guard_msgs in #eval broken #[middle]
/-- info: none -/
#guard_msgs in #eval broken #[located]
/-- info: some (`piece, "readings / count:2 / text:\"ある文の中にある文字列\"") -/
#guard_msgs in #eval broken #[middle, located]

end Cscl.SecondReadingRefused
