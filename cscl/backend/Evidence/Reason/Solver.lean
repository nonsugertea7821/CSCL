import Evidence.Proposition.Translator
import Evidence.Trait.Linker

/-! Takes statements and a proposition and looks for a proof by Lean that the one follows from the others. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- What the tasks have allocated: Lean counts it for each thread, and the thread that waits for them does not know of it. -/
initialize allocatedByTasks : IO.Ref Nat ← IO.mkRef 0

@[noinline] def performed {α : Type} (look : Unit → α) : BaseIO α := return look ()

/-- Does it, and adds what that took on this thread to the count. -/
def metered {α : Type} (look : BaseIO α) : BaseIO α := do
  let before ← IO.getNumHeartbeats
  let found ← look
  let after ← IO.getNumHeartbeats
  allocatedByTasks.modify (· + (after - before))
  return found

/-- Looks for it beside other things, and adds what that took to the count. -/
def meteredTask {α : Type} (look : Unit → α) : BaseIO (Task α) := BaseIO.asTask (metered (performed look))

/-- How often was something laid down in memory by this thread and by the tasks so far? The same for the same input, however fast the computer is. -/
def allocations : BaseIO Nat := return (← IO.getNumHeartbeats) + (← allocatedByTasks.get)

/-- Elaborate; on an error put the environment back. Says whether it went through. -/
def attempt (stx : TSyntax `command) : CommandElabM Bool := do
  let env ← getEnv
  let msgs := (← get).messages
  modify fun s => { s with messages := {} }
  try elabCommand stx catch e => logError e.toMessageData
  let ok := !(← get).messages.hasErrors
  modify fun s => { s with messages := msgs }
  unless ok do setEnv env
  return ok

def fits (t : Target) (x : Term) : CommandElabM Term := do
  match t with
  | .word n => `($(mkCIdent n) $x)
  | .con g ds => conTerm g ds x 1
  | _ => throwError "[FAIL] code:not_a_concept"

def Statement.term (s : Statement) : CommandElabM Term := do
  let x := mkIdent `x
  let a ← fits s.subject x
  let b ← fits s.says x
  let b ← if s.denied then `(¬ $b) else pure b
  if s.all then `(∀ $x:ident, $a → $b) else `(∃ $x:ident, $a ∧ $b)

/-- Does `goal` follow from the statements given, as far as a proof is found? The search is bounded: norms like "each decision has
its reason in a record" go on for ever. -/
def follows (rs : Array Record) (goal : Term) (more : Array Term := #[]) : CommandElabM Bool := do
  let env ← getEnv
  let ws := (words.getState env).filter fun w => (env.find? w).any fun i => i.type.isForall && i.type.getForallBody.isProp
  let ids := (ws ++ #[``object, ``Number, ``Sentence]).map (mkCIdent ·)
  let hyps := (← rs.mapM (·.what.term)) ++ more
  let all ← hyps.foldrM (fun h g => `($h → $g)) goal
  attempt (← `(set_option maxHeartbeats 30000 in example : $all := by intros; simp only [$[$ids:ident],*] at *; grind (instances := 300) [objectOf]))

/-- The fewest statements from which it follows, taking away one after the other. `never`: from these it does not, a case against it is known. `of`:
the statement it is asked of. Where there are many, one alone is tried only if it speaks of the same as that. `together`: all of them are tried at once
first; without it only what follows from a few is found. -/
def grounds (rs : Array Record) (goal : Term) (never : Array Record → Bool := fun _ => false) (of' : Option Statement := none) (together : Bool := true) : CommandElabM (Option (Array Record)) := do
  let mut rs := rs
  unless ← (if together then follows rs goal else pure false) do
    -- Premises that have no part in it can use up the search, so the few are tried for themselves.
    let l := rs.toList.filter fun r => rs.size ≤ 40 || of'.all fun s => r.what.direct.any s.direct.contains
    let few := l.map (#[·]) ++ (if l.length ≤ 6 then l.zipIdx.flatMap fun (a, i) => (l.drop (i + 1)).map (#[a, ·]) else [])
    let mut hit := none
    for f in (if rs.size < 2 then [] else few.filter (·.size < rs.size)) do
      if never f then continue
      if ← follows f goal then hit := some f; break
    let some f := hit | return none
    rs := f
  let mut keep := rs
  for r in rs do
    let less := keep.filter (·.name != r.name)
    if !never less then if ← follows less goal then keep := less
  return some keep

def names (rs : Array Record) : String := "[" ++ ", ".intercalate (rs.toList.map (·.name.said)) ++ "]"

def Statement.there (s : Statement) : CommandElabM Term := do
  let x := mkIdent `x; `(∃ $x:ident, $(← fits s.subject x))

end Cscl
