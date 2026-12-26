import Text.Domain
import Text.Exchange.Order.Runner

/-! Reads a domain, which is a directory, and with it the ones it needs, which are the directories beside it. What was read of a domain and
of those before it is kept until one of them, the language or the backend changes: a program does not go through the whole of the assembly
again. -/

set_option autoImplicit false

open Lean

namespace Cscl

def keptAt : System.FilePath := ".." / ".cache" / "kept"

/-- The backend and the dictionaries, as one number. -/
def ground (tongue : String) : IO UInt64 := do
  let made := (← (← IO.appPath).metadata).modified
  return hash (made.sec, made.nsec, ← IO.FS.readFile s!"dict/{tongue}.cscl", ← IO.FS.readFile "dict/lean.cscl", ← IO.FS.readFile s!"{layoutAt}/layout.cscl", ← IO.FS.readFile s!"{layoutAt}/{tongue}.lexicon")

/-- Whoever comes first makes it; the others wait for that. -/
def once (lock : System.FilePath) (there : IO Bool) (make : IO Unit) : IO Unit := do
  if ← there then return
  let h ← IO.FS.Handle.mk lock .write
  h.lock
  try unless ← there do make finally h.unlock

/-- `asked`: what comes after the domain on the line of the command. -/
def load (place : System.FilePath) (tongue asked : String) : IO (Array String) := do
  IO.FS.createDirAll keptAt
  let place := (place.toString.dropEndWhile (· == '/')).toString
  let above := s!"{(← placesOf place).1}/"
  let shape (rest : String) := s!"#shape {place.quote} in {tongue.quote}{rest}"
  let short (l : Array String) := l.map (·.replace above "")
  let ground ← ground tongue
  let needed := (← run (asking s!"{dictionaries tongue}#domains {place.quote} in {tongue.quote}")).filterMap fun l =>
    match l.splitOn " " with | ["[DOMAIN]", name, mark] => some (name, mark) | _ => none
  let mut said := #[]
  let mut after := `Text.Exchange.Request.Command
  let mut before := dictionaries tongue
  for ((name, mark), i) in needed.zipIdx do
    let one := s!"{name}_{ground}_{mark}"
    let file (end' : String) := keptAt / s!"{one}.{end'}"
    let there := (file "olean").pathExists <||> (file "not").pathExists
    once (file "lock") there do
      let lines ← run (asking s!"{before}{shape s!" first {i + 1}"}" after) (.mkSimple one) (some (file "new"))
      IO.FS.writeFile (file "txt") (String.join (lines.toList.map (· ++ "\n")))
      if !(← (file "new").pathExists) then IO.FS.writeFile (file "not") ""
      else IO.FS.rename (file "new") (file "olean")
    -- What is refused is read once more with what is asked, to say why.
    unless ← (file "olean").pathExists do break
    said := said ++ short (← IO.FS.lines (file "txt"))
    (after, before) := (.mkSimple one, "")
  return said ++ short (← run (asking s!"{before}{shape s!" {asked}"}" after))

/-- What another backend read is of no use any more. -/
def forget : IO Unit := do
  unless ← keptAt.pathExists do return
  let now := (← (← IO.appPath).metadata).modified
  for f in ← keptAt.readDir do
    let read := (← f.path.metadata).modified
    if read.sec < now.sec then try IO.FS.removeFile f.path catch _ => pure ()

end Cscl
