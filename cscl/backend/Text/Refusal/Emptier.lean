import Evidence.Model.Finder
import Meaning.Concept.Quoter
import Evidence.Reason.Solver
import Evidence.Trait.Counter

/-! Refuses a word that says nothing, or that nothing can fall under. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- Words that tell nothing apart: they hold of everything they can be said of, or of nothing. Found by proof, not declared. -/
initialize emptyWords : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }

/-- The words to write out in a proof about `n`. A record that it only points at stays folded: it was looked at when it was made. -/
def opened (n : Name) : CommandElabM (Array Name) := do
  let env ← getEnv
  let b : Book := entries.getState env
  let ws := words.getState env
  let texts := b.others n
  return ((reach env (ws.filter fun w => !texts.contains w) n).toArray).push n

/-- Is `goal` provable for all things, by what the word and the words it reaches are? -/
def always (e : Entry) (goal : Array Ident → CommandElabM Term) : CommandElabM Bool := do
  let ws := (← opened e.name).map (mkCIdent ·)
  let k := (← getConstInfo e.name).type.getNumHeadForalls
  let xs := (List.range k).toArray.map fun i => mkIdent (.mkSimple s!"x{i}")
  let all ← xs.foldrM (fun x b => `(∀ $x:ident, $b)) (← goal xs)
  attempt (← `(example : $all := by intros; (try simp only [$[$ws:ident],*] at *) <;> grind))

/-- Does the word say nothing?
A concept: its differentia follows from its genus. A relation: it holds between any two things.
A word of one place over a type of its own (`number`) is that type, which is what it says; over any type it says nothing. -/
def saysNothing (e : Entry) : CommandElabM Bool := do
  match e.form with
  | some (g, _ :: _) =>
    if let (b, [s, t]) := Book.folded (entries.getState (← getEnv)) [.word g, .word e.name] then if b.hasModelApart s t then return false
    always e fun xs => `($(mkCIdent g) $xs* → $(mkCIdent e.name) $xs*)
  | some (_, []) => return false
  | none =>
    if (← getConstInfo e.name).type.getNumHeadForalls < 2 then return false
    always e fun xs => `(@$(mkCIdent e.name) $xs*)

/-- Does the word hold of nothing at all, as when its differentia go against each other? -/
def neverHolds (e : Entry) : CommandElabM Bool := do
  if e.form.isSome then if let (b, [t]) := Book.folded (entries.getState (← getEnv)) [.word e.name] then if (b.findModel t).isSome then return false
  always e fun xs => `(¬ @$(mkCIdent e.name) $xs*)

/-- A word is no surer than the words it reaches, so the warning goes on to every word built on an empty one. -/
def warnEmpty (e : Entry) : CommandElabM Unit := do
  let t := (← getConstInfo e.name).type
  -- A morphism is declared between things that there can be, and nothing more is said of it: some are joined by it in one case, and none in another.
  unless e.ends.isSome && e.form.isNone do if t.isForall && t.getForallBody.isProp then
    let code ← if ← saysNothing e then pure (some "says_nothing")
      else if ← neverHolds e then pure (some "never_holds") else pure none
    -- Nothing can be such a thing, or the differentia adds nothing to the genus: the word is refused.
    if code == some "never_holds" || (code.isSome && e.form.isSome) then
      throwError "[FAIL] word:{e.name} / code:{code.get!}"
    if let some c := code then
      modifyEnv (emptyWords.addEntry · e.name)
      logWarning m!"[WARN] word:{e.name} / code:{c}"
  let env ← getEnv
  let far := reach env (words.getState env) e.name
  let hit := (emptyWords.getState env).filter far.contains
  unless hit.isEmpty do logWarning m!"[WARN] word:{e.name} / code:built_on_empty / reaches:{hit}"

end Cscl
