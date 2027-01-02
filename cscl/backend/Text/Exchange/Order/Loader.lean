import Text.Domain
import Text.Exchange.Order.Announcer
import Text.Exchange.Order.Runner

/-! Reads a domain, which is a directory, and with it the ones it needs, which are the directories beside it. What was read of a domain and
of those before it is kept until one of them, the language or the backend changes: a program does not go through the whole of the assembly
again. -/

set_option autoImplicit false

open Lean

namespace Cscl

/-- The dictionaries and what is said of how sources are laid out. -/
def groundInputs (tongue : String) : IO (List String) :=
  [s!"dict/{tongue}.cscl", "dict/lean.cscl", s!"{layoutAt}/layout.cscl", s!"{layoutAt}/{tongue}.lexicon"].mapM fun (f : String) => IO.FS.readFile f

/-- What is read of a domain: its name, and each file with its name. -/
def domainInputs (dir name tongue : String) : IO (List String) := do
  let files := (← (System.FilePath.mk dir).readDir).filter fun f => f.fileName.endsWith ".cscl" || f.fileName == s!"{tongue}.lexicon"
  return name :: (← (files.qsort (·.fileName < ·.fileName)).toList.mapM fun f => return [f.fileName, ← IO.FS.readFile f.path]).flatten

/-- Whoever comes first makes it; the others wait for that. -/
def once (lock : System.FilePath) (there : IO Bool) (make : IO Unit) : IO Unit := do
  if ← there then return
  let h ← IO.FS.Handle.mk lock .write
  h.lock
  try unless ← there do make finally h.unlock

/-- One of the domains that are needed: under which name it is kept, and what Lean is asked to have it read after those before it. `models`: where the models
of an earlier version are, and are laid down again. -/
def stepOf (needed : Array (String × String × List String)) (ground : List String) (tongue : String) (shape : String → String) (i : Nat) (models : System.FilePath) : String × String :=
  let name (i : Nat) := s!"{(needed[i]?.map (·.1)).getD ""}_{hash (joinedInputs (ground ++ (needed.extract 0 (i + 1)).toList.flatMap (·.2.2)))}"
  let (after, before) := if i == 0 then (`Text.Exchange.Request.Command, dictionaries tongue) else (.mkSimple (name (i - 1)), "")
  (name i, asking s!"{before}{shape s!" first {i + 1} models {models.toString.quote}"}" after)

/-- Reads the domains that are needed one after the other, each after what is kept of those before it, and then does what is asked. -/
def incrementalBuild (ground : List String) (needed : Array (String × String × List String)) (tongue asked : String) (shape : String → String) (short : Array String → Array String) : IO (Array String × List String) := do
  let cacheDir ← cacheDir
  let mut said := #[]
  let mut costs := []
  let mut after := `Text.Exchange.Request.Command
  let mut before := dictionaries tongue
  for ((name, _, _), i) in needed.zipIdx do
    -- Models of an earlier version are taken from where the same was read before: the same place, after the same places. By the name alone, those of another
    -- domain or of the same after others would be taken or not, by which was read first, and what is allocated would change from one check to the next.
    let way := hash ((needed.extract 0 (i + 1)).toList.map (·.2.1))
    let (one, text) := stepOf needed ground tongue shape i (cacheDir / s!"{name}_{way}.models")
    let file (end' : String) := cacheDir / s!"{one}.{end'}"
    let there := (file "olean").pathExists <||> (file "not").pathExists
    once (file "lock") there do
      let lines ← run text (.mkSimple one) (some (file "new"))
      IO.FS.writeFile (file "txt") (String.join ((short lines).toList.map (· ++ "\n")))
      -- The same may be read for a domain that stands elsewhere, and is not read again for it: this is what it was read at.
      IO.FS.writeFile (file "read_at") (costName text)
      if !(← (file "new").pathExists) then IO.FS.writeFile (file "not") ""
      else IO.FS.rename (file "new") (file "olean")
    costs := (← IO.FS.readFile (file "read_at")) :: costs
    -- What is refused is read once more with what is asked, to say why.
    unless ← (file "olean").pathExists do break
    said := said ++ (← IO.FS.lines (file "txt"))
    (after, before) := (.mkSimple one, "")
  let (last, cost) ← runCharged (asking s!"{before}{shape s!" {asked}"}" after)
  return (said ++ short last, cost ++ costs)

/-- The names of all that stands beside a domain: one that is not read is told of where it could be taken. -/
def directoryEntries (places : Array System.FilePath) : IO (Array String) := do
  let there ← places.mapM fun p => return (← p.readDir).map (·.path.toString)
  return there.flatten.qsort (· < ·)

/-- What stands between a word and what it is the name of. Only the dictionaries tell it, so it is asked for once. -/
def namingSign (tongue : String) : IO String := do
  let text := asking s!"{dictionaries tongue}#sign \"names\""
  let said ← memoized (joinedInputs (text :: (← groundInputs tongue))) none (runCharged text)
  match said.filterMap (fun l => (l.dropPrefix? "[SIGN] ").map (·.toString)) with
    | #[s] => return s
    | _ => throw <| .userError s!"[FAIL] language:{tongue} / code:no_sign / wanted:names"

/-- How the domain is spoken of to Lean. -/
def shapeOf (place tongue rest : String) : String := s!"#shape {place.quote} in {tongue.quote}{rest}"

/-- The domains that are needed for one, itself the last of them. What is refused here is told by the one that reads it. -/
def neededFor (place tongue : String) : IO (Array Domain × Array (String × String × List String)) := do
  let found ← try pure ((← domainsAt (← namingSign tongue) place).getD #[]) catch _ => pure #[]
  return (found, ← found.mapM fun d => do
    let dir := ((d.files[0]?.bind fun f => (System.FilePath.mk f.1).parent).map (·.toString)).getD ""
    return (d.name, dir, ← domainInputs dir d.name tongue))

/-- `asked`: what comes after the domain on the line of the command. `out`: the file that this has written, if it has one written. -/
def load (place : System.FilePath) (tongue asked : String) (out : Option System.FilePath := none) : IO (Array String) := do
  IO.FS.createDirAll (← cacheDir)
  let place := (place.toString.dropEndWhile (· == '/')).toString
  let (root, places) ← placesOf place
  let above := s!"{root}/"
  let short (l : Array String) := l.map (·.replace above "")
  let ground ← groundInputs tongue
  let (found, needed) ← neededFor place tongue
  let work := incrementalBuild ground needed tongue asked (shapeOf place tongue) short
  -- Where it is not known what is needed, the answer is not kept: it is of something that is not told here.
  if needed.isEmpty then return (← work).1 else memoized (joinedInputs ([tongue, place, asked] ++ ground ++ needed.toList.flatMap (fun (_, dir, own) => dir :: own) ++ (← directoryEntries places).toList ++ found.toList.map fun d => s!"{d.name}: {d.classified}")) out work

/-- Has what was seen held against the norms of a domain of the backend. -/
def against (command domain : String) (lines : Array String) (other : Option System.FilePath := none) : IO (Array String) := do
  IO.FS.createDirAll (← cacheDir)
  let norms := other.getD (layoutAt.parent.getD "." / domain)
  let told := "\n".intercalate lines.toList ++ "\n"
  let file := (← cacheDir) / s!"seen_{hash told}.txt"
  atomicWrite file told.toUTF8
  let text := asking s!"{dictionaries "en"}#{command} {file.toString.quote} by {norms.toString.quote}"
  let read ← [s!"{domain}.cscl", "en.lexicon"].mapM fun (f : String) => IO.FS.readFile (norms / f)
  return (← memoized (joinedInputs (text :: told :: read)) none (runCharged text)).filter fun l => !l.startsWith "[OK] record:"

/-- The laws of all domains of a library, each a line with all its words written out. Each domain is read by itself, and what it gives is kept. -/
def writtenLaws (library : System.FilePath) : IO (Array String × Array String) := do
  let domains ← (← librariesIn library).flatMapM suppliedBy
  let tasks ← domains.mapM fun d => IO.asTask (load d "en" "laws")
  let said := (← tasks.mapM fun t => do IO.ofExcept (← IO.wait t)).flatten
  return (said.filterMap fun l => (l.dropPrefix? "[LAW] ").map (·.toString), said.filter failed)

/-- Holds the laws of all domains of a library against the norms for renamings. -/
def renamings (library : System.FilePath) : IO (Array String) := do
  let (lines, bad) ← writtenLaws library
  unless bad.isEmpty do return bad
  against "renamings" "renaming" lines

/-- Where the texts stand that are filled in or copied: in none of the parts of this is told what words they have. -/
def templateAt : System.FilePath := "template"

/-- A text with something else in the place of each of these words, where it is a whole word. -/
def filled (holes : List (String × String)) (text : String) : String := Id.run do
  let put (word : String) := (holes.lookup word).getD word
  let mut (out, word) := ("", "")
  for c in text.toList do
    if nameChar c then word := word.push c else
      out := out ++ put word |>.push c
      word := ""
  return out ++ put word

/-- How it is asked that a domain is written out to a file: which of its things, and by which relations the bytes of it are found. -/
def writingAsked (file : System.FilePath) : IO String :=
  return filled [("destination", file.toString.quote)] (← IO.FS.readFile (templateAt / "question" / "write.txt")).trimAscii.toString

end Cscl
