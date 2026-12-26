import Evidence.Model.Sampler
import Evidence.Reason.Solver
import Text.Sayer

/-! Takes a sentence and answers with yes, no, or a case. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- A case in which the premises hold, and `s` does (`holds`) or does not. Where there is one, no proof of the opposite can be. -/
def case (rs : Array Record) (s : Statement) (holds : Bool) : CommandElabM (Option (Nat × List String)) := do
  let b : Book := entries.getState (← getEnv)
  return FiniteModel.find b (rs.map (·.what)) (fun w => do let f ← w.says s; return [if holds then f else .not f]) (s.homs b) [s.subject, s.says]

/-- Look for a case against the statement and for one of it; a proof is looked for only where there is none.
`UNPROVED`: no proof was found, which does not say that there is none, unless there is a case in which it fails. -/
def question (s : Statement) : CommandElabM Unit := do
  let b : Book := entries.getState (← getEnv)
  let text ← match b.say s with | .ok t => pure t | .error m => throwError "[FAIL] code:{m}"
  let near ← bearing ((records.getState (← getEnv)).filter (·.what.norm == s.norm)) s
  let t ← s.term
  let against ← case near s false
  if against.isNone then
    if let some g ← grounds near t then logInfo m!"[YES] {text} / from:{names g}"; return
  if (← case near s true).isNone then
    if let some g ← grounds near (← `(¬ $t)) then logInfo m!"[NO] {text} / from:{names g}"; return
  match against with
    | some (_, ls) => logInfo m!"[UNPROVED] {text} / fails_when:[{", ".intercalate ls}]"
    | none => logInfo m!"[UNPROVED] {text}"

end Cscl
