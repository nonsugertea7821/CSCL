import Lexicon

/-! Describing without running: statements about what is outside Lean. A statement is a content of its own, so the same thing
cannot be laid down twice under two names, and what follows from the statements is found by proof. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- `all`: every or some; `denied`: "not"; `norm`: "must be", what is to hold, against "is", what holds.
The two are kept apart: a rule that is broken is no contradiction, and nothing follows about the one from the other. -/
structure Statement where
  norm : Bool
  all : Bool
  denied : Bool
  subject : Target
  says : Target
  deriving Inhabited

/-- A statement laid down under a name. -/
structure Record where
  name : Name
  what : Statement
  deriving Inhabited

initialize records : SimplePersistentEnvExtension Record (Array Record) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }

/-! ## Texts -/

/-- All statements a text can be. -/
def Book.hear (b : Book) (s : String) : List Statement :=
  ((b.hearSaid s.toList).filter b.sound).filterMap fun t => match t with
    | .said norm all denied subject says => some { norm, all, denied, subject, says }
    | _ => none

def Target.whole (b : Book) (t : Target) : Target := match b.openTarget t with
  | .word n => .con n []
  | t => t

/-- The text of a statement, if it is read back as this statement and as nothing else. -/
def Book.say (b : Book) (s : Statement) : Except String String := do
  let t ← b.tellSaid s.norm s.all s.denied s.subject s.says
  let same (r : Statement) := r.norm == s.norm && r.all == s.all && r.denied == s.denied &&
    Target.beq r.subject (s.subject.whole b) && Target.beq r.says (s.says.whole b)
  match b.hear t with
  | [r] => if same r then return t else throw s!"read_differently / text:\"{t}\""
  | l => throw s!"readings / count:{l.length} / text:\"{t}\""

/-! ## Contents and proofs -/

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
  let ids := (ws ++ #[``object, ``Sentence]).map (mkCIdent ·)
  let hyps := (← rs.mapM (·.what.term)) ++ more
  let all ← hyps.foldrM (fun h g => `($h → $g)) goal
  attempt (← `(example : $all := by intros; simp only [$[$ids:ident],*] at *; grind (instances := 300)))

/-- The statements that can bear on another: those that share a morphism with it, or with one that does. Without a morphism in
common, two statements can neither disagree nor follow from one another, unless they say nothing. -/
def bearing (rs : Array Record) (s : Statement) : CommandElabM (Array Record) := do
  let b : Book := entries.getState (← getEnv)
  let links (s : Statement) := b.morphismsOf s.subject ++ b.morphismsOf s.says
  let all := rs.map fun r => (r, links r.what)
  let mut seen := links s
  let mut hit : Array Name := #[]
  for _ in rs do
    let new := all.filter fun (r, l) => !hit.contains r.name && l.any seen.contains
    if new.isEmpty then break
    hit := hit ++ new.map (·.1.name)
    seen := seen ++ new.toList.flatMap (·.2)
  return rs.filter fun r => hit.contains r.name

/-- The fewest statements from which it follows, taking away one after the other. -/
def grounds (rs : Array Record) (goal : Term) : CommandElabM (Option (Array Record)) := do
  unless ← follows rs goal do return none
  let mut keep := rs
  for r in rs do
    let less := keep.filter (·.name != r.name)
    if ← follows less goal then keep := less
  return some keep

def names (rs : Array Record) : String := "[" ++ ", ".intercalate (rs.toList.map (·.name.getString!)) ++ "]"

def Statement.there (s : Statement) : CommandElabM Term := do
  let x := mkIdent `x; `(∃ $x:ident, $(← fits s.subject x))

/-- Lay a statement down and give its text: its content must be new, and must not disagree with what is laid down. -/
def enter (i : Ident) (what : Statement) : CommandElabM (Option String) := do
  let new : Record := { name := ← fresh i, what }
  let b : Book := entries.getState (← getEnv)
  let text ← match b.say what with
    | .ok t => pure t
    | .error m => throwError "[FAIL] record:{i.getId} / code:{m}"
  let before ← getEnv
  let t ← what.term
  -- The content is a word of its own, so a second one of the same content is refused.
  elabCommand (← `(@[word] def $i : Prop := $(← if what.norm then `(ToHold $t) else pure t)))
  unless (words.getState (← getEnv)).contains new.name do
    setEnv before
    return none
  let near ← bearing (records.getState (← getEnv)) what
  let same := near.filter (·.what.norm == what.norm)
  -- First whether its denial follows, which is found where the longer way below gives out; then against what is said in the same mood,
  -- every subject taken to be there, or "every" would never disagree.
  let no ← `(False)
  let denied ← `(¬ $t)
  let against (rs : Array Record) : CommandElabM Bool := do
    if ← follows rs denied then return true
    follows (rs.push new) no (← (rs.push new).mapM (·.what.there))
  if ← against same then
    let mut keep := same
    for r in same do
      let less := keep.filter (·.name != r.name)
      if ← against less then keep := less
    setEnv before
    throwError "[FAIL] record:{i.getId} / code:contradicts / of:{names keep}"
  if let some g ← grounds same t then
    logWarning m!"[WARN] record:{i.getId} / code:already_follows / from:{names g}"
  unless what.norm do
    if let some g ← grounds (near.filter (·.what.norm)) (← `(¬ $t)) then
      logWarning m!"[WARN] record:{i.getId} / code:breaks / of:{names g}"
  modifyEnv (records.addEntry · new)
  return some text

/-- Look for a proof of the statement, or of its denial. `UNPROVED`: neither was found, which does not say that there is none. -/
def question (s : Statement) : CommandElabM Unit := do
  let b : Book := entries.getState (← getEnv)
  let text ← match b.say s with | .ok t => pure t | .error m => throwError "[FAIL] code:{m}"
  let near ← bearing ((records.getState (← getEnv)).filter (·.what.norm == s.norm)) s
  let t ← s.term
  if let some g ← grounds near t then logInfo m!"[YES] {text} / from:{names g}"
  else if let some g ← grounds near (← `(¬ $t)) then logInfo m!"[NO] {text} / from:{names g}"
  else logInfo m!"[UNPROVED] {text}"

end Cscl
