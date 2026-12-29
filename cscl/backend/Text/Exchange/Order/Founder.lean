import Text.Domain
import Text.Exchange.Order

/-! Lays down a new program: a domain that tells what it is to do, in words that no system has of its own, and for each system a configuration
that settles by which interpretations a file is made of it, and what is
expected of the file when it runs. The least there is: it ends, and gives 0. -/

set_option autoImplicit false

namespace Cscl

/-- The systems there are interpretations for: each is chosen by a configuration of its own. -/
def systems : List String := ["linux", "windows"]

def found (dir : System.FilePath) (told : String) : IO (Array String) := do
  let fail (code rest : String) := #[s!"[FAIL] command:new / code:{code} / {rest}"]
  let name := dir.fileName.getD ""
  if name.isEmpty || name.any fun c => !(c.isLower || c == '_') then return fail "not_a_name" s!"name:{name}"
  let near := dir.parent.getD "."
  let (own, configuration, expectation) := (← wayTo "domain", ← wayTo "configuration", ← wayTo "expectation")
  unless (beneath near own).isSome do return fail "not_a_place" s!"place:{told} / wanted:{own}/{name}"
  let (root, places) ← placesOf dir
  for n in name :: systems.map (s!"{name}_{·}") do
    if let some p := (← standing places n)[0]? then return fail "already_there" s!"domain:{n} / place:{← placeName p}"
  for n in "os" :: systems.map (s!"os_{·}") do
    if (← standing places n).isEmpty then return fail "no_such_domain" s!"name:{n}"
  let lay (at' : System.FilePath) (file line word : String) : IO Unit := do
    IO.FS.createDirAll at'
    IO.FS.writeFile (at' / file) (line ++ "\n")
    IO.FS.writeFile (at' / "en.lexicon") (word ++ "\n")
  lay dir s!"{name}.cscl" "finish = os.ending { os.hands(_, 0) }" "noun finish \"goodbye\" of os.request"
  for s in systems do
    lay (root / configuration / s!"{name}_{s}") "runnable.cscl" s!"runnable = os_{s}.hosted \{ os_assembly.performs(_, {name}.finish) }" "noun runnable \"runnable\" of file.file"
    IO.FS.createDirAll (root / expectation / s!"{name}_{s}")
    IO.FS.writeFile (root / expectation / s!"{name}_{s}" / "ends.json") "{ \"exitCode\": 0 }\n"
  return #[s!"[OK] command:new / wanted:{told}/{name}.cscl / settled:[{", ".intercalate (systems.map fun s => s!"{configuration}/{name}_{s}")}] / expected:[{", ".intercalate (systems.map fun s => s!"{expectation}/{name}_{s}")}]"]

end Cscl
