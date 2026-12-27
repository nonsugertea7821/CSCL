import Text.Domain
import Text.Exchange.Order.Runner

/-! Reads a domain, which is a directory, and with it the ones it needs, which are the directories beside it. What was read of a domain and
of those before it is kept until one of them, the language or the backend changes: a program does not go through the whole of the assembly
again. -/

set_option autoImplicit false

open Lean

namespace Cscl

/-- The dictionaries and what is said of how sources are laid out, as one hash. -/
def dictionaryHash (tongue : String) : IO UInt64 := do
  return hash (← IO.FS.readFile s!"dict/{tongue}.cscl", ← IO.FS.readFile "dict/lean.cscl", ← IO.FS.readFile s!"{layoutAt}/layout.cscl", ← IO.FS.readFile s!"{layoutAt}/{tongue}.lexicon")

/-- Whoever comes first makes it; the others wait for that. -/
def once (lock : System.FilePath) (there : IO Bool) (make : IO Unit) : IO Unit := do
  if ← there then return
  let h ← IO.FS.Handle.mk lock .write
  h.lock
  try unless ← there do make finally h.unlock

/-- Reads the domains that are needed one after the other, each after what is kept of those before it, and then does what is asked. -/
def incrementalBuild (needed : Array (String × String × String)) (tongue asked : String) (shape : String → String) (short : Array String → Array String) : IO (Array String) := do
  let (dictionaryHash, backend) := (← dictionaryHash tongue, ← backendHash)
  let mut said := #[]
  let mut after := `Text.Exchange.Request.Command
  let mut before := dictionaries tongue
  for ((name, hashed, _), i) in needed.zipIdx do
    let one := s!"{name}_{backend}_{hash (dictionaryHash, hashed)}"
    let file (end' : String) := cacheDir / s!"{one}.{end'}"
    let there := (file "olean").pathExists <||> (file "not").pathExists
    once (file "lock") there do
      let lines ← run (asking s!"{before}{shape s!" first {i + 1}"}" after) (.mkSimple one) (some (file "new"))
      IO.FS.writeFile (file "txt") (String.join ((short lines).toList.map (· ++ "\n")))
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

/-- `asked`: what comes after the domain on the line of the command. `out`: the file that this has written, if it has one written. -/
def load (place : System.FilePath) (tongue asked : String) (out : Option System.FilePath := none) : IO (Array String) := do
  IO.FS.createDirAll cacheDir
  let place := (place.toString.dropEndWhile (· == '/')).toString
  let (root, places) ← placesOf place
  let above := s!"{root}/"
  let shape (rest : String) := s!"#shape {place.quote} in {tongue.quote}{rest}"
  let short (l : Array String) := l.map (·.replace above "")
  let dictionaryHash ← dictionaryHash tongue
  let told ← run (asking s!"{dictionaries tongue}#domains {place.quote} in {tongue.quote}")
  let needed := told.filterMap fun l =>
    match l.splitOn " " with | ["[DOMAIN]", name, hashed, files] => some (name, hashed, files) | _ => none
  let work := incrementalBuild needed tongue asked shape short
  -- Where not all that is needed has a hash, the answer is not kept: it is of something that is not told here.
  if needed.isEmpty || needed.size != told.size then work else memoized (hash (dictionaryHash, tongue, place, asked, needed.toList, (← directoryEntries places).toList)) out work

end Cscl
