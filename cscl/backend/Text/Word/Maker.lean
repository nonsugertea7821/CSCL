import Text.Refusal.Garbler
import Text.Refusal.Keeper
import Text.Refusal.Twin
import Evidence.Trait.Digester

/-! Takes a concept and makes it a word, if nothing refuses it. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- Make the word; an error leaves the environment as it was. -/
def make (e : Entry) (cmd : Syntax) (object := false) : CommandElabM Unit := do
  let env ← getEnv
  let e := if e.text.isNone then { e with text := inLexicon env e.name } else e
  if let some t := e.text then newText e.name (match t with
    | .noun t => [t] | .mark t => [t] | .rule _ => [] | .relation y n o => [y, n] ++ (o.map fun (a, b) => [a, b]).getD [])
  let sofar : Book := entries.getState (← getEnv)
  let e := { e with record := e.form.bind fun (g, ds) => sofar.recordOf g ds }
  let before ← getEnv
  let errors := (← get).messages.hasErrors
  let m : Digests := digests.getState before
  let seen := if object then some (m.object e.name) else e.form.bind fun (g, ds) => m.word (entries.getState before) g ds
  modifyEnv (digests.addEntry · (e.name, seen))
  elabCommand cmd
  if (words.getState (← getEnv)).contains e.name then
    modifyEnv (entries.addEntry · e)
    let b : Book := entries.getState (← getEnv)
    if let some (g, ds) := e.form then
      if let .error m := b.tell g ds then setEnv before; throwError "[FAIL] word:{e.name} / code:{m}"
    if e.text.isSome then
      if let some (n, m) := b.broken e then
        setEnv before; throwError "[FAIL] word:{e.name} / code:breaks_earlier_word / of:{n} / code_there:{m}"
    try
      warnEmpty e
      if let some n ← sameByProof e then throwError "[FAIL] word:{e.name} / code:same_by_proof / as:{n}"
    catch x => setEnv before; throw x
  else unless errors do setEnv before

end Cscl
