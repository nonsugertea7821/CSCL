import Evidence.Proposition.Translator

/-! Sentences that are spoken of are told apart by all that they say: two that say the same of different things are two. -/

set_option autoImplicit false

open Lean Elab Command

namespace Cscl.SentencesApart

def bird : Element → Prop := object 1
def fish : Element → Prop := object 2
def swims : Element → Prop := object 3
def saying (x y : Element) : Prop := morphism 4 x y

/-- The name under which the sentence is laid down that all of `subject` swim. -/
def laid (subject : Name) : CommandElabM Name := do
  let spoken := Target.said false true false (.word subject) (.word ``swims)
  discard <| difTerm (.mk .some ``saying false spoken) (← `(x)) 1 []
  let key := Book.openTarget (entries.getState (← getEnv)) spoken
  return ((saidOnce.getState (← getEnv)).find? (Target.beq ·.1 key)).elim .anonymous (·.2)

/-- info: [true, true, false] -/
#guard_msgs in
run_cmd do
  let (one, other, again) := (← laid ``bird, ← laid ``fish, ← laid ``bird)
  logInfo m!"{[one != other, one == again, one.isAnonymous]}"

end Cscl.SentencesApart
