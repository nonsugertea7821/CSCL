import Notation

/-! Reading a dictionary. The dictionary is a source of its own; all Japanese is there, that of the grammar too, and
one entry is one morpheme. Here is only how entries are joined. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- The pieces of the dictionary, kinds and all: `o` of kind `particle` with its two texts, and so on. -/
initialize pieces : SimplePersistentEnvExtension (String × String × Array String) (Array (String × String × Array String)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }
/-- How the end of a sentence is put together. -/
initialize sayings : SimplePersistentEnvExtension (String × Array String) (Array (String × Array String)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }

declare_syntax_cat cscl_entry (behavior := both)
syntax (name := markEntry) &"mark " ident ppSpace str : cscl_entry
syntax (name := nounEntry) &"noun " ident ppSpace str : cscl_entry
/-- A particle, and what stands for it when the word after it is denied. -/
syntax (name := particleEntry) &"particle " ident ppSpace str &" denied " str : cscl_entry
/-- The endings of a class of verbs: plain, before "not", done, and going on. -/
syntax (name := endingEntry) &"ending " ident ppSpace str &" not " str &" done " str &" while " str : cscl_entry
syntax (name := verbEntry) &"verb " ident ppSpace str ident &" after " ident (&" done")? : cscl_entry
syntax (name := adjectiveEntry) &"adjective " ident ppSpace str ident &" after " ident : cscl_entry
/-- A noun of degree, said right after a number. -/
syntax (name := degreeEntry) &"degree " ident ppSpace str : cscl_entry
syntax (name := sayEntry) &"say " ident ":" ident,+ : cscl_entry

def entryTokens : Parser.TokenTable := [":", ","].foldl (fun t s => t.insert s s) {}

def entry (stx : Syntax) : CommandElabM Unit := do
  let env ← getEnv
  let all := pieces.getState env
  let name := (stx.getArg 1).getId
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
    if all.any fun (k, n, _) => n == key && (k == kind || !["particle", "ending", "mark"].contains k) then
      throwError "[FAIL] entry:{key} / code:entry_twice"
    if kind != "ending" then
      let words : Array (String × String) := all.filterMap fun (k, n, ts) => if k == "ending" then none else some (n, ts.back!)
      if let some (n, _) := words.find? (·.2 == whole) then
        throwError "[FAIL] entry:{key} / code:same_text / as:{n} / text:\"{whole}\""
      let b : Book := words.map fun (n, t) => { name := n.toName, text := some (.noun t) }
      if b.cuts whole.toList then throwError "[FAIL] entry:{key} / code:more_than_one_word / text:\"{whole}\""
    modifyEnv (pieces.addEntry · (kind, key, ts.push whole))
  let word (t : Text) : CommandElabM Unit := modifyEnv (lexicon.addEntry · (name, t))
  match stx.getKind with
  | ``markEntry =>
    own "mark" #[] (text 2)
    modifyEnv (entries.addEntry · { name := `Mark ++ name, text := some (.mark (text 2)) })
  | ``nounEntry => own "noun" #[] (text 2); word (.noun (text 2))
  | ``particleEntry => own "particle" #[text 4] (text 2)
  | ``endingEntry => own "ending" #[text 2, text 4, text 6, text 8] ""
  | ``verbEntry =>
    let e ← piece "ending" 3
    let p ← piece "particle" 5
    own "verb" #[] (text 2 ++ e[0]!)
    let done := (stx.getArg 6).getNumArgs > 0 || (stx.getArg 6).isAtom
    let not' ← mark "not"
    let stay ← mark "stay"
    word (if done then .relation (p[1]! ++ text 2 ++ e[2]!) (p[0]! ++ text 2 ++ e[3]! ++ stay ++ not') none
      else .relation (p[1]! ++ text 2 ++ e[0]!) (p[0]! ++ text 2 ++ e[1]! ++ not') none)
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
    for m in ms do let _ ← mark m
    modifyEnv (sayings.addEntry · (key, ms))
  | _ => throwUnsupportedSyntax

/-- The two texts for "has it as its part named so", from the pieces of the dictionary. -/
def partText (s : String) : CommandElabM (String × String) := do
  let env ← getEnv
  let all := pieces.getState env
  let piece (kind key : String) (i : Nat) : CommandElabM String := do
    let some (_, _, ts) := all.find? fun (k, n, _) => k == kind && n == key | throwError "[FAIL] code:no_{kind} / name:{key}"
    return ts[i]!
  let (o, denied, to_) := (← piece "particle" "o" 1, ← piece "particle" "o" 0, ← piece "particle" "to" 1)
  let (does, not1) := (← piece "ending" "suru" 0, ← piece "ending" "suru" 1)
  return (o ++ s ++ to_ ++ does, denied ++ s ++ to_ ++ not1 ++ (← piece "mark" "not" 0))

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

def dictionary (path : String) : CommandElabM Unit := do
  for (s, l) in ← readFile path `cscl_entry entryTokens do
    try entry s catch e => logError m!"line:{l} / {e.toMessageData}"

syntax (name := dictionaryCmd) "#dictionary " str : command
@[command_elab dictionaryCmd] def elabDictionary : CommandElab
  | `(#dictionary $p:str) => dictionary p.getString
  | _ => throwUnsupportedSyntax

/-- The end of a sentence, from its pieces. -/
def ending (env : Environment) (key : String) : String :=
  let b : Book := entries.getState env
  match (sayings.getState env).find? (·.1 == key) with
  | some (_, ms) => String.join (ms.toList.map b.mark)
  | none => s!"<{key}>"

end Cscl
