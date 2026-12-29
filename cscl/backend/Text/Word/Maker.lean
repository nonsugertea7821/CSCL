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
  let seen := if object then some (m.object e.name) else e.form.map fun (g, ds) => m.word g ds
  modifyEnv (digests.addEntry · (e.name, seen))
  elabCommand cmd
  if (words.getState (← getEnv)).contains e.name then
    let mut told := (e.text.map Text.all).getD []
    if let some (g, ds) := e.form then
      match (sofar.push e).tell g ds with
      | .ok s => told := s :: told
      | .error m => setEnv before; throwError "[FAIL] word:{e.name} / code:{m}"
    let e := { e with told := some (told.map sofar.normal) }
    modifyEnv (entries.addEntry · e)
    let b : Book := entries.getState (← getEnv)
    if e.text.isSome then
      if let some (n, m) := b.broken e then
        setEnv before; throwError "[FAIL] word:{e.name} / code:breaks_earlier_word / of:{n} / code_there:{m}"
    try
      let found ← warnEmpty e
      if let some n ← sameByProof e found then throwError "[FAIL] word:{e.name} / code:same_by_proof / as:{n}"
    catch x => setEnv before; throw x
  else unless errors do setEnv before

end Cscl
