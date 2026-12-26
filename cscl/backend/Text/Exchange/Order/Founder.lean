import Text.Exchange.Order

/-! Lays down a new program: a directory with the head of an executable file, the words for it, and the least there is to run, which ends
with 0. What the program does is written in `main.cscl`. -/

set_option autoImplicit false

namespace Cscl

/-- The words of the head stand up to `filling`; those after it are of another program. -/
def headWords (lexicon : String) : List String :=
  let l := lexicon.splitOn "\n"
  l.take ((l.findIdx (·.startsWith "noun filling ")) + 1)

def found (dir : System.FilePath) (told : String) : IO (Array String) := do
  let fail (code rest : String) := #[s!"[FAIL] command:new / code:{code} / {rest}"]
  let name := dir.fileName.getD ""
  if name.isEmpty || name.any fun c => !(c.isLower || c == '_') then return fail "not_a_name" s!"name:{name}"
  if ← dir.pathExists then return fail "already_there" s!"directory:{told}"
  unless ← ((dir.parent.getD ".") / "assembly").isDir do return fail "not_beside_the_domains" s!"directory:{told}"
  IO.FS.createDir dir
  let program : System.FilePath := "cases" / "domain" / "program"
  IO.FS.writeFile (dir / "header.cscl") (← IO.FS.readFile (program / "header.cscl"))
  IO.FS.writeFile (dir / "main.cscl") ((← IO.FS.readFile ("cases" / "ending.cscl")).replace "assembly.given(_, 42)" "assembly.given(_, 0)")
  let words := headWords (← IO.FS.readFile (program / "en.lexicon")) ++ ["noun exit \"last\" of assembly.piece", ""]
  IO.FS.writeFile (dir / "en.lexicon") ("\n".intercalate words)
  return #[s!"[OK] command:new / directory:{told} / files:[en.lexicon, header.cscl, main.cscl]"]

end Cscl
