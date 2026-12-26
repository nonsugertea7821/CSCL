import Text.Exchange.Order.Loader

/-! Checks a program and writes it out as a file that the system runs by itself. Nothing is written unless all holds and the file is the only
one there can be. -/

set_option autoImplicit false

namespace Cscl

def runnable (file : System.FilePath) : IO Unit :=
  let all : IO.AccessRight := { read := true, «write» := true, execution := true }
  IO.setAccessRights file { user := all, group := { all with «write» := false }, other := { all with «write» := false } }

/-- Where the laws are written that a refusal names: "hello.need_1" is in a file of a domain this one may rest on. -/
def located (domain : System.FilePath) (refusal : String) : IO (Array String) := do
  let (root, places) ← placesOf domain
  let after (key : String) := ((((refusal.splitOn key)[1]?).getD "").splitOn " / ").headD ""
  let named := (after " / of:").splitOn ", " ++ (after " / against:[").splitOn ", "
  let names := named.filterMap fun n => match ((n.replace "[" "").replace "]" "").splitOn "." with | [d, law] => some (d, law) | _ => none
  let mut found := #[]
  for (d, law) in names do
    let some beside := (← standing places d)[0]? | continue
    for f in (← (beside / d).readDir).qsort (·.fileName < ·.fileName) do
      unless f.fileName.endsWith ".cscl" do continue
      for (l, i) in (← IO.FS.lines f.path).toList.zipIdx do
        if ((l.splitOn " = ").headD "").trimAscii.toString == law then found := found.push s!"[INFO] law:{d}.{law} / file:{f.path.toString.replace s!"{root}/" ""} / line:{i + 1}"
  return found

/-- Where it stands what a file rests on: beside it. The ending is not `.manifest` alone, which Windows reads as its own when it starts a program. -/
def manifestOf (file : System.FilePath) : System.FilePath := file.addExtension "manifest.txt"

def publish (domain file : System.FilePath) : IO (Array String) := do
  let manifest := manifestOf file
  for f in [file, manifest] do if ← f.pathExists then IO.FS.removeFile f
  let all ← load domain "en" s!"write runnable by file.part_of file.stands_at file.worth file.followed_by assembly.starts to {file.toString.quote}"
  -- What comes after the line that tells of the file is for the manifest.
  let rests := (all.toList.dropWhile fun l => (l.splitOn " / bytes:").length < 2).toArray
  let said := (all.extract 0 (all.size - rests.size + 1)).filter fun l => ["FAIL", "OPEN", "error", "bytes:", "hold_together", "chosen:none"].any fun w => (l.splitOn w).length > 1
  let places := (← said.mapM (located domain)).flatten
  unless ← file.pathExists do return (said ++ places).push s!"[FAIL] command:write / code:not_written / of:{domain}"
  runnable file
  IO.FS.writeFile manifest (String.join (rests.toList.map (· ++ "\n")))
  return said.push s!"[INFO] manifest:{manifest.fileName.getD ""}"

end Cscl
