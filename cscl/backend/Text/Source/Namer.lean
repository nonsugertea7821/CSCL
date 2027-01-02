import Text.Reader

/-! Takes a dictionary and gives each word its text. All of a language is there, that of its grammar too, and one entry is one morpheme. Here is only
how entries are joined. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- The pieces of the dictionary, kinds and all: `o` of kind `particle` with its two texts, and so on. -/
initialize pieces : SimplePersistentEnvExtension (String × String × Array String) (Array (String × String × Array String)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }

declare_syntax_cat cscl_entry (behavior := both)
syntax (name := markEntry) &"mark " ident ppSpace str : cscl_entry
syntax (name := nounEntry) &"noun " ident ppSpace str : cscl_entry
/-- A particle, and what stands for it when the word after it is denied. -/
syntax (name := particleEntry) &"particle " ident ppSpace str &" denied " str : cscl_entry
/-- The endings of a class of verbs: plain, before "not", done, and going on. -/
syntax (name := endingEntry) &"ending " ident ppSpace str &" not " str &" done " str &" while " str (&" passive " str)? : cscl_entry
/-- The same said of the thing at the other end: "holds" of the one, "is held by" of the other. -/
syntax verbTurned := &" turned " ident (&" passive")?
syntax (name := verbEntry) &"verb " ident ppSpace str ident &" after " ident (&" done")? (verbTurned)? : cscl_entry
syntax (name := adjectiveEntry) &"adjective " ident ppSpace str ident &" after " ident : cscl_entry
/-- A noun of degree, said right after a number. -/
syntax (name := degreeEntry) &"degree " ident ppSpace str : cscl_entry
syntax (name := sayEntry) &"say " ident ":" ident,+ : cscl_entry

/-- How a number is written as a thing of this kind: what leads to the row without the lowest digit, what tells that this digit is 1, and what
leads to the row for the next number. -/
syntax (name := numeralEntry) &"numeral " ident &" by " ident ident ident : cscl_entry
/-- What comes after what. -/
syntax (name := orderEntry) &"order " ident ":" ident,+ : cscl_entry
/-- What stands between two words. -/
syntax (name := gapEntry) &"gap " str : cscl_entry
/-- The form a word takes before certain letters. -/
syntax (name := soundEntry) &"sound " str &" before " str str : cscl_entry
/-- A word that is only another way to say one that is there. It is read, and never written. -/
syntax (name := sameEntry) &"same " str &" as " str : cscl_entry
/-- Endings that tell one from more than one, and what stands before the verb when it is denied. `with`: the verb that helps,
said of one, of more, and after "must". -/
syntax (name := numberEntry) &"ending " ident ppSpace str &" many " str (&" not " str)? (&" with " str str str)? : cscl_entry
syntax (name := prepositionEntry) &"preposition " ident ppSpace str : cscl_entry
syntax (name := nounNumberEntry) &"noun " ident ppSpace str &" with " ident : cscl_entry
/-- A word that stands before the noun of its genus: a locked account. -/
syntax (name := nounOfEntry) &"noun " ident ppSpace str &" of " ident : cscl_entry
syntax (name := verbNumberEntry) &"verb " ident ppSpace str ident (&" before " ident)? : cscl_entry

/-- One word of CSCL for one word of Lean. The notation has no words of its own: the marks do the joining, and what a word between
them does is what the Lean word it is tied to does. -/
syntax (name := tieEntry) &"tie " ident &" to " ident : cscl_entry
/-- What a mark means: how many there are, that all of it holds, from which end a line is read. The meaning is a word of Lean. -/
syntax (name := meaningEntry) &"mean " ident &" to " ident : cscl_entry
/-- Which relation of a library the tools read as one that leads to an input, or to a result: what these are is told there by its laws, and here only where. -/
syntax (name := roleEntry) &"role " ident &" by " ident : cscl_entry
/-- Of which kind the words are that have a meaning before any source is read: those that are tied, and those that play a role. -/
syntax (name := kindEntry) &"kind " ident &" of " ident,+ : cscl_entry
def relationRoles : List Name := [`input, `result]
initialize roles : SimplePersistentEnvExtension (Name × Name) (Array (Name × Name)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }
initialize markMeanings : SimplePersistentEnvExtension (Name × Name) (Array (Name × Name)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }
def meaningRoles : List Name := [`number, `some, `differentia, `least, `most, `along, `against]
/-- What the mark that plays a part looks like. -/
syntax (name := signEntry) &"sign " ident ppSpace str : cscl_entry
initialize ties : SimplePersistentEnvExtension (Name × Name) (Array (Name × Name)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }
/-- What a word is tied to. -/
def tied (i : Syntax) : CommandElabM (Option Name) := return ((ties.getState (← getEnv)).find? (·.1 == i.getId.eraseMacroScopes)).map (·.2)

def signRoles : List String := ["names", "open_differentia", "close_differentia", "open_ends", "close_ends", "open_count", "close_count",
  "up_to", "is", "itself", "and", "remark"]
initialize signs : SimplePersistentEnvExtension (String × String) (Array (String × String)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }

def nameChar (c : Char) : Bool := c.isAlphanum || c == '_'

def newSign (role look : String) : CommandElabM Unit := do
  let all := signs.getState (← getEnv)
  unless signRoles.contains role do throwError "[FAIL] entry:{role} / code:no_such_part"
  if look.isEmpty || look.toList.any fun c => c.isAlphanum || c.isWhitespace || c == '§' then throwError "[FAIL] entry:{role} / code:not_a_mark / text:\"{look}\""
  if let some (r, _) := all.find? fun (r, l) => r == role || l == look then throwError "[FAIL] entry:{role} / code:entry_twice / as:{r}"
  modifyEnv (signs.addEntry · (role, look))

/-- What a mark looks like. -/
def sign (role : String) : CommandElabM String :=
  return (((signs.getState (← getEnv)).find? (·.1 == role)).map (·.2)).getD s!"<{role}>"

/-- The lines on which a comment begins, those that follow one another as one. What a comment says is not in the source: it is either a
differentia that is not told, or a reason that is not recorded, or it says again what is there. So there is none. -/
def commentLines (look s : String) : List Nat := Id.run do
  let mark := look.toList
  let mut hit : List Nat := []
  let mut last := 0
  for (line, n) in (s.splitOn "\n").zipIdx 1 do
    let mut cs := line.toList
    let mut quoted := false
    repeat
      let c :: rest := cs | break
      if !quoted && mark.isPrefixOf cs then
        if last + 1 != n || hit.isEmpty then hit := hit ++ [n]
        last := n
        break
      if c == '"' then quoted := !quoted
      cs := rest
  return hit

def refuseComments (path s : String) : CommandElabM Unit := do
  let ls := commentLines "--" s
  unless ls.isEmpty do logError m!"[FAIL] file:{path} / code:comment / lines:{ls}"

/-- A source with its marks replaced by the tokens for their parts, line for line. Of two marks that fit, the longer one is meant. -/
def signed (s : String) : CommandElabM String := do
  let all := ((signs.getState (← getEnv)).map fun (r, l) => (r, l.toList)).qsort fun a b => a.2.length > b.2.length
  let mut out := ""
  let mut cs := s.toList
  repeat
    let c :: rest := cs | break
    if c == '§' then throwError "[FAIL] code:not_cscl / text:\"{c}\""
    if c.isAlphanum then
      out := out ++ String.ofList (cs.takeWhile nameChar)
      cs := cs.dropWhile nameChar
    else if let some (role, look) := all.find? (·.2.isPrefixOf cs) then
      if role == "remark" then cs := cs.dropWhile (· != '\n')
      else
        out := out ++ s!" §{role} "
        cs := cs.drop look.length
    else
      out := out.push c
      cs := rest
  return out

/-- A message in which the parts are the marks again. -/
def unsigned (s : String) : CommandElabM String := do
  let all := (signs.getState (← getEnv)).qsort fun a b => a.1.length > b.1.length
  return all.foldl (fun s (r, l) => s.replace s!"§{r}" l) s

def entryTokens : Parser.TokenTable := [":", ","].foldl (fun t s => t.insert s s) {}

def newRule (kind key text : String) : CommandElabM Unit := do
  let b : Book := entries.getState (← getEnv)
  if (b.rule kind key).isSome then throwError "[FAIL] entry:{key} / code:entry_twice / kind:{kind}"
  modifyEnv (entries.addEntry · { name := (Name.mkSimple kind).str key, text := some (.rule text) })

/-- `home`: the domain whose dictionary it is; its words are known by the name of the domain and their own. -/
def entry (stx : Syntax) (home : Name := .anonymous) : CommandElabM Unit := do
  let env ← getEnv
  let all := pieces.getState env
  let name := home ++ (stx.getArg 1).getId
  let key := name.toString
  let text (i : Nat) := (⟨stx.getArg i⟩ : TSyntax `str).getString
  let piece (kind : String) (i : Nat) : CommandElabM (Array String) := do
    let n := (stx.getArg i).getId.toString
    let some (_, _, ts) := all.find? fun (k, m, _) => k == kind && m == n | throwError "[FAIL] entry:{key} / code:no_{kind} / name:{n}"
    return ts
  let mark (m : String) : CommandElabM String := do
    let some (_, _, ts) := all.find? fun (k, n, _) => k == "mark" && n == m | throwError "[FAIL] entry:{key} / code:no_mark / name:{m}"
    return ts[0]!
  -- One text, one entry; one entry, one morpheme: a text that other entries make up is refused.
  let own (kind : String) (ts : Array String) (whole : String) : CommandElabM Unit := do
    if all.any fun (k, n, _) => n == key && (k == kind || !["particle", "preposition", "ending", "mark"].contains k) then
      throwError "[FAIL] entry:{key} / code:entry_twice"
    if kind != "ending" then
      let words : Array (String × String) := all.filterMap fun (k, n, ts) => if k == "ending" then none else some (n, ts.back!)
      if let some (n, _) := words.find? (·.2 == whole) then
        throwError "[FAIL] entry:{key} / code:same_text / as:{n} / text:\"{whole}\""
      let b : Book := (words.map fun (n, t) => { name := n.toName, text := some (.noun t) } : Array Entry)
      -- Where words are set apart, one that is written as one is one.
      let gap := Book.gap (entries.getState env)
      if (if gap.isEmpty then b.cuts whole.toList else ["noun", "particle"].contains kind && (whole.splitOn gap).length > 1) then throwError "[FAIL] entry:{key} / code:more_than_one_word / text:\"{whole}\""
    modifyEnv (pieces.addEntry · (kind, key, ts.push whole))
  let word (t : Text) : CommandElabM Unit := modifyEnv (lexicon.addEntry · (name, t))
  match stx.getKind with
  | ``markEntry =>
    own "mark" #[] (text 2)
    modifyEnv (entries.addEntry · { name := `Mark ++ name, text := some (.mark (text 2)) })
  | ``tieEntry =>
    let lean ← liftCoreM <| realizeGlobalConstNoOverload (stx.getArg 3)
    if let some (w, l) := (ties.getState env).find? fun (w, l) => w == name || l == lean then
      throwError "[FAIL] entry:{key} / code:tied_twice / as:{w} / to:{l}"
    -- Two words of which Lean has the same meaning are one: that they are called otherwise would be all there is between them.
    for (w, l) in ties.getState env do
      if ← liftTermElabM do
          let (a, b) := (← mkConstWithFreshMVarLevels lean, ← mkConstWithFreshMVarLevels l)
          return (← isDefEq (← inferType a) (← inferType b)) && (← isDefEq a b) then
        throwError "[FAIL] entry:{key} / code:tied_twice / as:{w} / to:{l}"
    modifyEnv (ties.addEntry · (name, lean))
  | ``meaningEntry =>
    unless meaningRoles.contains name do throwError "[FAIL] entry:{key} / code:no_such_part"
    let lean ← liftCoreM <| realizeGlobalConstNoOverload (stx.getArg 3)
    if (markMeanings.getState env).any (·.1 == name) then throwError "[FAIL] entry:{key} / code:entry_twice"
    modifyEnv (markMeanings.addEntry · (name, lean))
  | ``roleEntry =>
    let word := (stx.getArg 3).getId.eraseMacroScopes
    unless relationRoles.contains name do throwError "[FAIL] entry:{key} / code:no_such_part"
    if let some (r, _) := (roles.getState env).find? fun (r, w) => r == name || w == word then throwError "[FAIL] entry:{key} / code:entry_twice / as:{r}"
    modifyEnv (roles.addEntry · (name, word))
  | ``kindEntry =>
    for w in (stx.getArg 3).getSepArgs do
      let w := w.getId.eraseMacroScopes
      unless (ties.getState env).any (·.1 == w) || (roles.getState env).any (·.2 == w) do throwError "[FAIL] entry:{key} / code:no_such_part / of:{w}"
  | ``signEntry => newSign key (text 2)
  | ``nounEntry => own "noun" #[] (text 2); word (.noun (text 2))
  | ``particleEntry => own "particle" #[text 4] (text 2)
  | ``endingEntry => own "ending" #[text 2, text 4, text 6, text 8, if (stx.getArg 9).getNumArgs > 1 then (⟨(stx.getArg 9).getArg 1⟩ : TSyntax `str).getString else ""] ""
  | ``verbEntry =>
    let e ← piece "ending" 3
    let p ← piece "particle" 5
    own "verb" #[] (text 2 ++ e[0]!)
    let done := (stx.getArg 6).getNumArgs > 0 || (stx.getArg 6).isAtom
    let not' ← mark "not"
    let stay ← mark "stay"
    let say (p e : Array String) (stem : String) : String × String :=
      if done then (p[1]! ++ stem ++ e[2]!, p[0]! ++ stem ++ e[3]! ++ stay ++ not') else (p[1]! ++ stem ++ e[0]!, p[0]! ++ stem ++ e[1]! ++ not')
    let (yes, no) := say p e (text 2)
    let t := stx.getArg 7
    let find (kind n : String) : CommandElabM (Array String) := do
      let some (_, _, ts) := all.find? fun (k, m, _) => k == kind && m == n | throwError "[FAIL] entry:{key} / code:no_{kind} / name:{n}"
      return ts
    let other ← if t.getNumArgs == 0 then pure none else do
      let t := if t.getKind == ``verbTurned then t else t.getArg 0
      let q ← find "particle" (t.getArg 1).getId.toString
      -- A passive is conjugated like a verb in "iru".
      if (t.getArg 2).getNumArgs > 0 || (t.getArg 2).isAtom then pure (some (say q (← find "ending" "iru") (text 2 ++ e[4]!)))
      else pure (some (say q e (text 2)))
    word (.relation yes no other)
  | ``adjectiveEntry =>
    let e ← piece "ending" 3
    let p ← piece "particle" 5
    let no ← mark "not"
    own "adjective" #[] (text 2 ++ e[0]!)
    word (.relation (p[1]! ++ text 2 ++ e[0]!) (p[0]! ++ text 2 ++ e[1]! ++ no) none)
  | ``degreeEntry =>
    let (of, be, no) := (← mark "of", ← mark "be", ← mark "not")
    own "degree" #[] (text 2)
    word (.relation (text 2 ++ of) (text 2 ++ be ++ no) none)
  | ``sayEntry =>
    let ms := (stx.getArg 3).getSepArgs.map (·.getId.toString)
    let b : Book := entries.getState env
    let text := b.join (← ms.toList.mapM mark)
    modifyEnv (entries.addEntry · { name := `Mark ++ ("end_" ++ key).toName, text := some (.mark text) })
  | ``orderEntry =>
    let ms := (stx.getArg 3).getSepArgs.map (·.getId.toString)
    newRule "order" key (" ".intercalate ms.toList)
  | ``numeralEntry =>
    let b : Book := entries.getState env
    if (b.text? (`numeral ++ name)).isSome then throwError "[FAIL] entry:{key} / code:entry_twice / kind:numeral"
    let said := " ".intercalate ([3, 4, 5].map fun i => (stx.getArg i).getId.toString)
    modifyEnv (entries.addEntry · { name := `numeral ++ name, text := some (.rule said) })
  | ``gapEntry => newRule "gap" "words" (text 1)
  | ``soundEntry => newRule "sound" (text 1) s!"{text 3} {text 4}"
  | ``sameEntry => newRule "same" (text 1) (text 3)
  | ``numberEntry =>
    let no := if (stx.getArg 5).getNumArgs > 1 then (⟨(stx.getArg 5).getArg 1⟩ : TSyntax `str).getString else ""
    let help (i : Nat) := if (stx.getArg 6).getNumArgs > 1 then (⟨(stx.getArg 6).getArg i⟩ : TSyntax `str).getString else ""
    own "ending" #[text 2, text 4, no, help 1, help 2, help 3] ""
  | ``prepositionEntry => own "preposition" #[] (text 2)
  | ``nounOfEntry =>
    let genus := (stx.getArg 4).getId.toString
    let some (_, _, ts) := all.find? fun (k, n, _) => k == "noun" && (n == genus || n == (home ++ genus.toName).toString) | throwError "[FAIL] entry:{key} / code:no_text / of:{genus}"
    let g := ts.back!
    own "noun" #[] (text 2)
    let b : Book := entries.getState env
    let whole := b.join [text 2, g]
    word (.noun whole)
    newRule "many" whole (b.join [text 2, b.many g])
    newRule "single" whole (text 2)
  | ``nounNumberEntry =>
    let e ← piece "ending" 4
    own "noun" #[] (text 2 ++ e[0]!)
    newRule "many" (text 2 ++ e[0]!) (text 2 ++ e[1]!)
    word (.noun (text 2 ++ e[0]!))
  | ``verbNumberEntry =>
    let e ← piece "ending" 3
    let b : Book := entries.getState env
    let after ← if (stx.getArg 4).getNumArgs == 0 then pure "" else do
      let n := ((stx.getArg 4).getArg 1).getId.toString
      let some (_, _, ts) := all.find? fun (k, m, _) => k == "preposition" && m == n | throwError "[FAIL] entry:{key} / code:no_preposition / name:{n}"
      pure ts[0]!
    let yes := b.join [e[3]!, text 2 ++ e[0]!, after]
    own "verb" #[] yes
    -- After "must" and "not" a verb is without its ending, or as it is said of more.
    let bare := text 2 ++ (if e[0]! == e[1]! then "" else e[1]!)
    newRule "many" yes (b.join [e[4]!, text 2 ++ e[1]!, after])
    newRule "bare" yes (b.join [e[5]!, bare, after])
    word (.relation yes (b.join [e[2]!, bare, after]) none)
  | _ => throwUnsupportedSyntax


/-- Read a file by a category, statement by statement, with the line of each. -/
def readText (text path : String) (cat : Name) (tokens : Parser.TokenTable) : CommandElabM (Array (Syntax × Nat)) := do
  let ictx := Parser.mkInputContext text path
  let fn := Parser.andthenFn Parser.whitespace (Parser.manyFn (Parser.categoryParserFn cat))
  let st := fn.run ictx { env := ← getEnv, options := {} } tokens (Parser.mkParserState text)
  let line (q : String.Pos.Raw) := (ictx.fileMap.toPosition q).line
  if st.hasError then throwError "[FAIL] code:not_cscl / {st.toErrorMsg ictx}"
  unless ictx.atEnd st.pos do throwError "[FAIL] code:not_cscl / line:{line st.pos}"
  return st.stxStack.back.getArgs.map fun s => (s, line (s.getPos?.getD 0))

def readFile (path : String) (cat : Name) (tokens : Parser.TokenTable) : CommandElabM (Array (Syntax × Nat)) := do
  readText (← IO.FS.readFile path) path cat tokens

def dictionary (path : String) (home : Name := .anonymous) : CommandElabM Unit := do
  refuseComments path (← IO.FS.readFile path)
  for (s, l) in ← readFile path `cscl_entry entryTokens do
    try entry s home catch e => logError m!"{if home.isAnonymous then "" else s!"file:{path} / "}line:{l} / {e.toMessageData}"

syntax (name := dictionaryCmd) "#dictionary " str : command
@[command_elab dictionaryCmd] def elabDictionary : CommandElab
  | `(#dictionary $p:str) => dictionary p.getString
  | _ => throwUnsupportedSyntax

end Cscl
