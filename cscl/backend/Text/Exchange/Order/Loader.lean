import Text.Domain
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

/-- Reads the domains that are needed one after the other, each after what is kept of those before it, and then does what is asked. -/
def incrementalBuild (ground : List String) (needed : Array (String × String × List String)) (tongue asked : String) (shape : String → String) (short : Array String → Array String) : IO (Array String) := do
  let cacheDir ← cacheDir
  let mut inputs := ground
  let mut said := #[]
  let mut after := `Text.Exchange.Request.Command
  let mut before := dictionaries tongue
  for ((name, _, own), i) in needed.zipIdx do
    inputs := inputs ++ own
    let one := s!"{name}_{hash (joinedInputs inputs)}"
    let file (end' : String) := cacheDir / s!"{one}.{end'}"
    let there := (file "olean").pathExists <||> (file "not").pathExists
    once (file "lock") there do
      let lines ← run (asking s!"{before}{shape s!" first {i + 1}"}" after) (.mkSimple one) (some (file "new"))
      -- What it took is for the one who watches over the backend, not for whoever asks about the domain.
      let (cost, lines) := (short lines).partition (·.contains " / allocations:")
      IO.FS.writeFile (file "cost") (String.join (cost.toList.map (· ++ "\n")))
      IO.FS.writeFile (file "txt") (String.join (lines.toList.map (· ++ "\n")))
      if !(← (file "new").pathExists) then IO.FS.writeFile (file "not") ""
      else IO.FS.rename (file "new") (file "olean")
    -- What is refused is read once more with what is asked, to say why.
    unless ← (file "olean").pathExists do break
    said := said ++ (← IO.FS.lines (file "txt"))
    (after, before) := (.mkSimple one, "")
  return said ++ short (← run (asking s!"{before}{shape s!" {asked}"}" after))

/-- The names of all that stands beside a domain: one that is not read is told of where it could be taken. -/
def directoryEntries (places : Array System.FilePath) : IO (Array String) := do
  let there ← places.mapM fun p => return (← p.readDir).map (·.path.toString)
  return there.flatten.qsort (· < ·)

/-- What stands between a word and what it is the name of. Only the dictionaries tell it, so it is asked for once. -/
def namingSign (tongue : String) : IO String := do
  let text := asking s!"{dictionaries tongue}#sign \"names\""
  let said ← memoized (joinedInputs (text :: (← groundInputs tongue))) none (run text)
  match said.filterMap (fun l => (l.dropPrefix? "[SIGN] ").map (·.toString)) with
    | #[s] => return s
    | _ => throw <| .userError s!"[FAIL] language:{tongue} / code:no_sign / wanted:names"

/-- `asked`: what comes after the domain on the line of the command. `out`: the file that this has written, if it has one written. -/
def load (place : System.FilePath) (tongue asked : String) (out : Option System.FilePath := none) : IO (Array String) := do
  IO.FS.createDirAll (← cacheDir)
  let place := (place.toString.dropEndWhile (· == '/')).toString
  let (root, places) ← placesOf place
  let above := s!"{root}/"
  let shape (rest : String) := s!"#shape {place.quote} in {tongue.quote}{rest}"
  let short (l : Array String) := l.map (·.replace above "")
  let ground ← groundInputs tongue
  -- What is refused here is told by the one that reads it.
  let found ← try pure ((← domainsAt (← namingSign tongue) place).getD #[]) catch _ => pure #[]
  let needed ← found.mapM fun d => do
    let dir := ((d.files[0]?.bind fun f => (System.FilePath.mk f.1).parent).map (·.toString)).getD ""
    return (d.name, dir, ← domainInputs dir d.name tongue)
  let work := incrementalBuild ground needed tongue asked shape short
  -- Where it is not known what is needed, the answer is not kept: it is of something that is not told here.
  if needed.isEmpty then work else memoized (joinedInputs ([tongue, place, asked] ++ ground ++ needed.toList.flatMap (fun (_, dir, own) => dir :: own) ++ (← directoryEntries places).toList)) out work

end Cscl
