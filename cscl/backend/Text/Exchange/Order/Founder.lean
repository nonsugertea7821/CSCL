import Text.Domain
import Text.Exchange.Order

/-! Lays down a new program: a domain that tells what it is to do, and beside it one that interprets this as a program of the machine. The
least there is: it ends, and gives 0. What is wanted is written in the first, in words of its own; how it is done in the second. -/

set_option autoImplicit false

namespace Cscl

def found (dir : System.FilePath) (told : String) : IO (Array String) := do
  let fail (code rest : String) := #[s!"[FAIL] command:new / code:{code} / {rest}"]
  let name := dir.fileName.getD ""
  if name.isEmpty || name.any fun c => !(c.isLower || c == '_') then return fail "not_a_name" s!"name:{name}"
  let (_, places) ← placesOf dir
  for n in [name, s!"{name}_assembly"] do
    if let some p := (← standing places n)[0]? then return fail "already_there" s!"domain:{n} / place:{placeName p}"
  for n in ["assembly", "linux", "executable"] do
    if (← standing places n).isEmpty then return fail "no_such_domain" s!"name:{n}"
  let made := (dir.parent.getD ".") / s!"{name}_assembly"
  let own (s : String) := (s.replace "hello_assembly" s!"{name}_assembly").replace "hello." s!"{name}."
  let (program, least) : System.FilePath × System.FilePath := ("cases" / "domain" / "program", "cases" / "specified")
  IO.FS.createDir dir
  IO.FS.writeFile (dir / s!"{name}.cscl") (← IO.FS.readFile (least / "hello" / "hello.cscl"))
  IO.FS.writeFile (dir / "en.lexicon") (← IO.FS.readFile (least / "hello" / "en.lexicon"))
  IO.FS.createDir made
  -- What the file is to be stands by itself: there it is chosen what is guaranteed.
  IO.FS.writeFile (made / "runnable.cscl") (← IO.FS.readFile (program / "runnable.cscl"))
  for f in ["interpretation.cscl", "main.cscl"] do IO.FS.writeFile (made / f) (own (← IO.FS.readFile (least / "hello_assembly" / f)))
  let words := ((← IO.FS.readFile (program / "en.lexicon")).splitOn "\n").filter fun l => l.startsWith "noun code " || l.startsWith "noun runnable "
  IO.FS.writeFile (made / "en.lexicon") ("\n".intercalate (words ++ [← IO.FS.readFile (least / "hello_assembly" / "en.lexicon")]))
  return #[s!"[OK] command:new / wanted:{told}/{name}.cscl / done:{told}_assembly/main.cscl / interpreted:{told}_assembly/interpretation.cscl"]

end Cscl
