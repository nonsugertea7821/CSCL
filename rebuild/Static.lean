import Lexicon

/-! Describing without running: words for what is outside Lean, and statements that someone decided, measured,
assumed or left open. A statement is a content of its own, so the same thing cannot be recorded twice under two names,
and what follows from the records is found by proof. A draft. -/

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

/-- There are no names for sorts of records: a name would be told apart by the feeling of a natural language only.
What tells them apart is written: `norm` of the statement, `seen`, `claimed`. -/
structure Record where
  name : Name
  who : Option Name
  /-- What it was seen with. Without it, nobody looked. -/
  seen : Option Name
  /-- Is it claimed, or only asked? -/
  claimed : Bool
  what : Statement
  because : Array Name
  replaces : Array Name
  answers : Array Name
  deriving Inhabited

initialize records : SimplePersistentEnvExtension Record (Array Record) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }

/-! ## Grammar -/

declare_syntax_cat cscl_said (behavior := both)

syntax isMood := " is " (&"not ")?
syntax mustMood := " must " (&"not ")? &"be "
syntax mood := isMood <|> mustMood
syntax &"every " cscl_target mood cscl_target : cscl_said
syntax &"some " cscl_target mood cscl_target : cscl_said

declare_syntax_cat cscl_static (behavior := both)

syntax why := &"because " ident,+
syntax instead := &"replaces " ident,+
syntax reply := &"answers " ident,+

syntax (name := outsideStmt) &"outside " (&"kind " <|> &"link ") ident,+ : cscl_static
syntax (name := wordStmt) conceptCmd : cscl_static
syntax (name := recordStmt) &"record " ident &" by " ident (&" from " ident)? " : " (&"whether ")? cscl_said
  (ppSpace why)? (ppSpace instead)? (ppSpace reply)? : cscl_static
syntax (name := askStmt) &"ask " cscl_said : cscl_static

def staticTokens : Parser.TokenTable :=
  [",", "(", ")", ":", "concept", "is", "must", "with", "no", "least", "most", "it", "itself"].foldl (fun t s => t.insert s s) {}

/-! ## Japanese -/

def Book.tellTarget (b : Book) : Target → Except String String
  | .word n => match b.openTarget (.word n) with
    | .con g ds => b.tellCon g ds
    | _ => b.tellCon n []
  | .con g ds => let (g, ds) := b.openCon g ds; b.tellCon g ds
  | _ => throw "not_a_concept"

/-- All statements a text can be. -/
def Book.hear (b : Book) (s : String) : List Statement :=
  (b.hearSaid s.toList).filterMap fun t => match t with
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

/-! ## Contents -/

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

def said : TSyntax `cscl_said → CommandElabM Statement := fun stx => do
  let k := stx.raw
  let word := ((k.getArg 0).reprint.getD "").trimAscii.toString
  let m := ((k.getArg 2).reprint.getD "").trimAscii.toString
  return { norm := m.startsWith "must", all := word == "every", denied := (m.splitOn " ").contains "not",
           subject := ← target ⟨k.getArg 1⟩, says := ← target ⟨k.getArg 3⟩ }

/-- Does `goal` follow from the records given, as far as a proof is found? -/
def follows (rs : Array Record) (goal : Term) (more : Array Term := #[]) : CommandElabM Bool := do
  let env ← getEnv
  let ws := (words.getState env).filter fun w => (env.find? w).any fun i => i.type.isForall && i.type.getForallBody.isProp
  let ids := (ws ++ #[``kind, ``Sentence]).map (mkCIdent ·)
  let hyps := (← rs.mapM (·.what.term)) ++ more
  let all ← hyps.foldrM (fun h g => `($h → $g)) goal
  attempt (← `(example : $all := by intros; simp only [$[$ids:ident],*] at *; grind))

mutual
/-- The links a target speaks with, the words in it written out. -/
partial def Book.linksOf (b : Book) : Target → List Name
  | .word n => match b.form? n with
    | some (g, ds) => b.linksOf (.word g) ++ ds.flatMap b.linksIn
    | none => []
  | .con g ds => b.linksOf (.word g) ++ ds.flatMap b.linksIn
  | .said _ _ _ s t => b.linksOf s ++ b.linksOf t
  | _ => []
partial def Book.linksIn (b : Book) : Dif → List Name
  | .mk _ r _ t => r :: b.linksOf t
end

/-- The records that can bear on a statement: those that share a link with it, or with one that does. Without a link in
common, two statements can neither disagree nor follow from one another, unless they say nothing. -/
def bearing (rs : Array Record) (s : Statement) : CommandElabM (Array Record) := do
  let b : Book := entries.getState (← getEnv)
  let links (s : Statement) := b.linksOf s.subject ++ b.linksOf s.says
  let all := rs.map fun r => (r, links r.what)
  let mut seen := links s
  let mut hit : Array Name := #[]
  for _ in rs do
    let new := all.filter fun (r, l) => !hit.contains r.name && l.any seen.contains
    if new.isEmpty then break
    hit := hit ++ new.map (·.1.name)
    seen := seen ++ new.toList.flatMap (·.2)
  return rs.filter fun r => hit.contains r.name

/-- The records still in force: not replaced by a later one. -/
def inForce : CommandElabM (Array Record) := do
  let rs := records.getState (← getEnv)
  return rs.filter fun r => !rs.any (·.replaces.contains r.name)

/-- The fewest records from which it follows, taking away one after the other. -/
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

/-! ## Statements -/

def idents (stx : Syntax) : Array Ident := ((stx.getArg 0).getArg 1).getSepArgs.map (⟨·⟩)

/-- Take a record in: its content must be new, and must not disagree with those in force. -/
def enter (i : Ident) (new : Record) : CommandElabM Unit := do
  let { name, who := _, seen, claimed, what, because, replaces, answers } := new
  let live ← inForce
  for b in because do
    unless live.any (·.name == b) do throwError "[FAIL] record:{i.getId} / code:reason_replaced / of:{b.getString!}"
  -- What is to hold is not there to be seen.
  if what.norm && seen.isSome then throwError "[FAIL] record:{i.getId} / code:norm_not_seen"
  let b : Book := entries.getState (← getEnv)
  let text ← match b.say what with
    | .ok t => pure t
    | .error m => throwError "[FAIL] record:{i.getId} / code:{m}"
  -- The content is a word of its own, so a second record of the same content is refused.
  let before ← getEnv
  let t ← what.term
  let mark ← if what.norm then `(ToHold $t) else pure t
  elabCommand (← `(@[word] def $i : Prop := $mark))
  unless (words.getState (← getEnv)).contains name do
    setEnv before
    return
  let live := live.filter fun r => !replaces.contains r.name
  let settled := live.filter (·.claimed)
  let settled ← bearing settled what
  let same := settled.filter (·.what.norm == what.norm)
  let rules := settled.filter (·.what.norm)
  let no ← `(False)
  -- Against what is said in the same mood; every subject is taken to be there, or "every" would never disagree.
  if claimed then
    let there ← (same.push new).mapM (·.what.there)
    if ← follows (same.push new) no there then
      let mut keep := same
      for r in same do
        let less := keep.filter (·.name != r.name)
        if ← follows (less.push new) no (← (less.push new).mapM (·.what.there)) then keep := less
      setEnv before
      throwError "[FAIL] record:{i.getId} / code:contradicts / of:{names keep}"
  if claimed then
    if let some g ← grounds same t then
      logWarning m!"[WARN] record:{i.getId} / code:already_follows / from:{names g}"
  if claimed && !what.norm then
    if let some g ← grounds rules (← `(¬ $t)) then
      logWarning m!"[WARN] record:{i.getId} / code:breaks / of:{names g}"
  modifyEnv (records.addEntry · new)
  for a in answers do
    let some q := (records.getState (← getEnv)).find? (·.name == a) | continue
    let g ← q.what.term
    let rs := (← inForce).filter fun r => r.claimed && r.what.norm == q.what.norm
    let rs ← bearing rs q.what
    unless (← follows rs g) || (← follows rs (← `(¬ $g))) do
      setEnv before
      throwError "[FAIL] record:{i.getId} / code:does_not_answer / of:{a.getString!}"
  logInfo m!"[OK] record:{i.getId} / {text}"

def record (stx : Syntax) : CommandElabM Unit := do
  let i : Ident := ⟨stx.getArg 1⟩
  let who ← known ⟨stx.getArg 3⟩
  let opt (k : Nat) := (stx.getArg k).getNumArgs > 0 || (stx.getArg k).isAtom
  let seen ← if opt 4 then some <$> known ⟨(stx.getArg 4).getArg 1⟩ else pure none
  let claimed := !opt 6
  let what ← said ⟨stx.getArg 7⟩
  let find (j : Ident) : CommandElabM Name := do
    let n ← fresh j
    unless (records.getState (← getEnv)).any (·.name == n) do throwErrorAt j "[FAIL] code:no_record / name:{j.getId}"
    return n
  let because ← (idents (stx.getArg 8)).mapM find
  let replaces ← (idents (stx.getArg 9)).mapM find
  let answers ← (idents (stx.getArg 10)).mapM find
  enter i { name := ← fresh i, who := some who, seen, claimed, what, because, replaces, answers }

def question (s : Statement) : CommandElabM Unit := do
  let b : Book := entries.getState (← getEnv)
  let text ← match b.say s with | .ok t => pure t | .error m => throwError "[FAIL] code:{m}"
  let live := (← inForce).filter fun r => r.claimed && r.what.norm == s.norm
  let live ← bearing live s
  let t ← s.term
  let why (g : Array Record) := names g ++ " / by:[" ++ ", ".intercalate (g.toList.map fun r => (r.who.map (·.getString!)).getD "" ++ ((r.seen.map fun s => " from " ++ s.getString!).getD "")).eraseDups ++ "]"
  if let some g ← grounds live t then logInfo m!"[YES] {text} / from:{why g}"
  else if let some g ← grounds live (← `(¬ $t)) then logInfo m!"[NO] {text} / from:{why g}"
  else logInfo m!"[OPEN] {text}"

def static (stx : Syntax) : CommandElabM Unit := do
  let k := stx.getKind
  if k == ``wordStmt then elabCommand (stx.getArg 0)
  else if k == ``recordStmt then record stx
  else if k == ``askStmt then question (← said ⟨stx.getArg 1⟩)
  else if k == ``outsideStmt then
    let link' := ((stx.getArg 1).reprint.getD "").trimAscii == "link"
    for i in (stx.getArg 2).getSepArgs do
      let i : Ident := ⟨i⟩
      -- Each outside word is the next kind or link that nothing has been said of.
      let n := Syntax.mkNumLit (toString ((words.getState (← getEnv)).size + 1))
      make { name := ← fresh i } (← if link' then `(@[word] def $i : Outside → Outside → Prop := link $n)
        else `(@[word] def $i : Outside → Prop := kind $n))
  else throwUnsupportedSyntax

syntax (name := staticCmd) "#static " str (" in " str)? : command

@[command_elab staticCmd] def elabStatic : CommandElab
  | `(#static $p:str $[in $d:str]?) => do
    let env ← getEnv
    if let some d := d then dictionary d.getString
    for (s, l) in ← readFile p.getString `cscl_static staticTokens do
      try withRef p <| static s catch e => logErrorAt p m!"line:{l} / {e.toMessageData}"
    setEnv env
  | _ => throwUnsupportedSyntax

end Cscl
