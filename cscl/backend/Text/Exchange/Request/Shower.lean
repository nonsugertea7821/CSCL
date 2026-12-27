import Evidence.Model.Sampler
import Text.Reader

/-! Shows each word as it reads, with the least case of it. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- Each word made since `old`: how it reads, from both ends for a morphism, and the least case of it, by the lines there are. -/
def showWords (old : Environment) : CommandElabM Unit := do
  let b : Book := entries.getState (← getEnv)
  let facts := ((records.getState (← getEnv)).filter (!·.what.norm)).map (·.what)
  let told : Except String String → String := fun | .ok s => s | .error m => m
  for e in b.all do
    if (entries.getState old).all.any (·.name == e.name) then continue
    if let some (x, y) := e.ends then
      let one (g t : Name) (u : Bool) := told (b.tell g [.mk .some e.name u (.word t)])
      logInfo m!"[SHOW] word:{e.name.said} / reads:[{one x y false}, {one y x true}]"
    else if let some (g, ds) := e.form then
      let some' (w : FiniteModel) := return [Constraint.or (← (w.things (.word e.name)).mapM (w.fits (.word e.name)))]
      let such := match FiniteModel.find b facts some' (b.morphismsOf (.word e.name)) [.word e.name] with
        | some (_, ls) => s!" / such_as:[{", ".intercalate ls}]"
        | none => " / such_as:none_found"
      logInfo m!"[SHOW] word:{e.name.said} / reads:{told (b.tell g ds)}{such}"

end Cscl
