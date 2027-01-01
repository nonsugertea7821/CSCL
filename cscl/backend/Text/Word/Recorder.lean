import Text.Refusal.Keeper
import Text.Refusal.Namesake
import Text.Sayer
import Evidence.Model.Observer
import Evidence.Reason.Prover
import Evidence.Trait.Digester

/-! Takes a statement and lays it down under a name, if nothing refuses it. A statement is a content of its own, so the same thing cannot be laid down
twice under two names. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- What is claimed in one source can be held against each other when all of it is laid down: one case then serves many. Here is what
waits for that, each with what it was laid down after, what holds and what has to; `none` where each is held against what is before it at once. -/
initialize waiting : IO.Ref (Option (Array (Ident × Record × Array Record × Array Record))) ← IO.mkRef none

/-- Does it follow from what was laid down before it? That is but a warning: where there are many, only what follows from one alone is told. -/
def spare (i : Ident) (same : Array Record) (r : Record) : CommandElabM Unit := do
  let b : Book := entries.getState (← getEnv)
  if let some g ← grounds same (← r.what.term) (b.hasCountermodel · r.what) (of' := some r.what) (together := same.size ≤ 40) then
    logWarning m!"[WARN] record:{i.getId} / code:already_follows / from:{names g}"
    modifyEnv (following.addEntry · r.name)

/-- Lay a statement down and give its text: its content must be new, and must not disagree with what is laid down. -/
def enter (i : Ident) (what : Statement) : CommandElabM (Option String) := do
  let new : Record := { name := ← fresh i, what }
  let b : Book := entries.getState (← getEnv)
  let text ← match b.say what with
    | .ok t => pure t
    | .error m => throwError "[FAIL] record:{i.getId} / code:{m}"
  let before ← getEnv
  let t ← what.term
  modifyEnv (digests.addEntry · (new.name, some (Digests.claim (digests.getState before) what)))
  -- The content is a word of its own, so a second one of the same content is refused.
  elabCommand (← `(@[word] def $i : Prop := $(← if what.norm then `(ToHold $t) else pure t)))
  unless (words.getState (← getEnv)).contains new.name do
    setEnv before
    return none
  let near ← bearing (records.getState (← getEnv)) what
  let same := near.filter (·.what.norm == what.norm)
  -- Beside what has to be in the same domain each is looked at by itself: those are few.
  if let some l := (← waiting.get) then if !what.norm && !near.any (fun r => r.what.norm && r.name.getPrefix == new.name.getPrefix) then
    waiting.set (some (l.push (i, new, same, near.filter (·.what.norm))))
    modifyEnv (records.addEntry · new)
    return some text
  -- What is soonest known is asked first: whether there is room for each; then against what is said in the same mood, every subject taken
  -- to be there, or "every" would never disagree; and last whether its denial follows, which is found where the others give out.
  let no ← `(False)
  let denied ← `(¬ $t)
  let against (rs : Array Record) : CommandElabM Bool := do
    if (← crowdedOut (rs.push new)).isSome then return true
    if ← follows (rs.push new) no (← (rs.push new).mapM (·.what.there)) then return true
    -- From those beside which there is a case of it, its denial does not follow.
    let beside (few : Array Record) : Bool := (b.modelFor (few.push new) (b.seen what)).isSome
    return (← grounds rs denied beside (of' := some what)).isSome
  let fine ← agree (same.push new)
  if ← (do if fine then return false else against same) then
    let mut keep := same
    for r in same do
      let less := keep.filter (·.name != r.name)
      if ← (do if ← agree (less.push new) then return false else against less) then keep := less
    setEnv before
    throwError "[FAIL] record:{i.getId} / code:contradicts / of:{names keep}"
  -- Where there is a case against it, it does not follow.
  -- What is found out here is but a warning. Where no case of the many was found, none is looked for against one of them: it would be as large.
  -- Nor are they looked for long where there are many: only what follows from one of them alone is told then.
  let many := 40 < same.size
  let new' := (!fine && many) || b.hasCountermodel same what || !many && (b.without same none what).isSome
  if let some g ← (if new' then pure none else grounds same t (b.hasCountermodel · what) (of' := some what) (together := !many)) then
    logWarning m!"[WARN] record:{i.getId} / code:already_follows / from:{names g}"
    modifyEnv (following.addEntry · new.name)
  unless what.norm do
    let norms := near.filter (·.what.norm)
    -- Where there is a case in which all of them are kept and it holds, it breaks none.
    if let some g ← (do if norms.isEmpty then return none else if ← agree (norms.push new) then return none else grounds norms (← `(¬ $t))) then
      logWarning m!"[WARN] record:{i.getId} / code:breaks / of:{names g}"
  modifyEnv (records.addEntry · new)
  return some text

/-- Is what waited laid down without a fault? If not, or if it cannot be told from one look at all of it, each has to be looked at by itself. -/
def settled : CommandElabM Bool := do
  let some l := (← waiting.get) | return true
  waiting.set none
  if (← get).messages.hasErrors then return false
  let b : Book := entries.getState (← getEnv)
  let facts := (records.getState (← getEnv)).filter (!·.what.norm)
  -- Where there is a case in which all of them hold beside what has to, none breaks it.
  let beside := l.filter fun (_, _, _, norms) => !norms.isEmpty
  let norms := beside.foldl (init := #[]) fun all (_, _, _, norms) => all ++ norms.filter fun n => !all.any (·.name == n.name)
  unless l.isEmpty do unless ← agree facts do return false
  unless norms.isEmpty do unless ← agree (norms ++ beside.map (·.2.1)) do return false
  if (← sameAsAbove ((b.all.filter (·.form.isSome)).map (·.name))).isSome then return false
  let earlier ← modelsBefore.get
  -- What is seen to follow by its neighbours has no case against it: none is looked for.
  let (known, l) := (l.map fun (i, r, same, _) => (i, r, same, b.singleBy same r.what)).partition fun (_, _, _, g) => g.isSome
  for (i, r, _, g) in known do
    logWarning m!"[WARN] record:{i.getId} / code:already_follows / from:{names (g.getD #[])}"
    modifyEnv (following.addEntry · r.name)
  let found ← modelsFound.get
  -- A case that was found is one of all that is laid down: where a line of it is changed, only what reads that line is looked at again.
  let sight := b.sight
  let readers := sight.invertedIndex facts
  let mut looked : Array Checked := #[]
  let mut standing : Std.HashMap Name PartialModel := {}
  for (_, r, _, _) in l do if let some (d, seen) := found[toString r.name]? then
    let (more, { new, .. }) := Checked.of looked facts seen
    looked := more
    if new.isEmpty then standing := standing.insert r.name d
  let cases := standing
  let altered (r : Record) (same : Array Record) := cases[r.name]?.bind fun d => ((sight.altered r.what d).find? (sight.refutedNear facts readers same r.what)).map (·.1)
  let looks ← l.mapM fun (i, r, same, _) => return (i, r, same, ← meteredTask fun _ =>
    ((earlier[s!"¬ {r.name}"]?).filter (b.refutes same r.what)).orElse fun _ => (altered r same).orElse fun _ => (b.countermodel same r.what).orElse fun _ =>
      if same.size ≤ 40 then b.without same none r.what else none)
  for (i, r, same, new) in looks do match new.get with
    | some d => countermodels.modify (·.insert s!"¬ {r.name}" d)
    | none => spare i same r
  return true

end Cscl
