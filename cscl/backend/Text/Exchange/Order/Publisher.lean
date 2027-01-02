import Text.Exchange.Order.Hasher
import Text.Exchange.Order.Loader

/-! Checks a program and writes it out as a file that the system runs by itself. Nothing is written unless all holds and the file is the only
one there can be. -/

set_option autoImplicit false

open Lean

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
def manifestOf (file : System.FilePath) : System.FilePath := file.addExtension "manifest.json"

/-- A file as others name it: what it is called and the number it is known by. -/
def described (name : String) (file : System.FilePath) : IO Json :=
  return Json.mkObj [("name", name), ("digest", Json.mkObj [("sha256", sha256 (← IO.FS.readBinFile file))])]

/-- What a file rests on, as a statement about it that is known elsewhere (in-toto, version 1): the file, and what is said of it. Of each source
that was read there is the number too, so that it can be seen whether another has the same. -/
def manifestFor (domain file : System.FilePath) (rests : Json) : IO Json := do
  let (root, places) ← placesOf domain
  let files (d : String) : IO Json := do
    let some beside := (← standing places d)[0]? | return Json.arr #[]
    let there := (← (beside / d).readDir).filter (fun f => ["cscl", "lexicon"].any (f.path.extension == some ·)) |>.qsort (·.fileName < ·.fileName)
    return Json.arr (← there.mapM fun f => described ((f.path.toString.replace s!"{root}/" "").replace "\\" "/") f.path)
  let sources (names : Array String) : IO Json := return Json.arr (← names.mapM fun d => return Json.mkObj [("name", d), ("files", ← files d)])
  let names (j : Json) (key : String) : Array String := ((j.getObjValAs? (Array String) key).toOption).getD #[]
  let libraries ← (((rests.getObjValAs? (Array Json) "dependencies").toOption).getD #[]).mapM fun l => return l.setObjVal! "domains" (← sources (names l "domains"))
  -- What the words of every domain are tied to is told by the dictionaries alone, and held true without being shown.
  let dictionaries ← (tongueFiles "en").mapM fun f => described s!"cscl/{f}" f
  let said := (rests.setObjVal! "dependencies" (Json.arr libraries)).setObjVal! "sources" (← sources (names rests "sources"))
    |>.setObjVal! "dictionaries" (Json.arr dictionaries.toArray)
  return Json.mkObj [("_type", "https://in-toto.io/Statement/v1"), ("subject", Json.arr #[← described (file.fileName.getD "") file]),
    ("predicateType", "https://github.com/nonsugertea7821/CSCL/manifest/v0.2"), ("predicate", said)]

/-- What came of running a file is laid down beside it. -/
def attestationOf (file : System.FilePath) : System.FilePath := file.addExtension "test-result.json"

def publish (domain file : System.FilePath) : IO (Array String) := do
  let manifest := manifestOf file
  for f in [file, manifest, attestationOf file] do if ← f.pathExists then IO.FS.removeFile f
  let all ← load domain "en" s!"write runnable by file.part_of file.stands_at file.worth file.followed_by assembly.starts to {file.toString.quote}" file
  let mark := "[MANIFEST] "
  let rests := (all.find? (·.startsWith mark)).bind fun l => (Json.parse (l.drop mark.length).toString).toOption
  let said := (all.filter (!·.startsWith mark)).filter fun l => ["FAIL", "OPEN", "error", "bytes:", "allocations:", "certified_laws:", "bytes_at_once:", "hold_together", "chosen:none"].any fun w => (l.splitOn w).length > 1
  let places := (← said.mapM (located domain)).flatten
  unless ← file.pathExists do return (said ++ places).push s!"[FAIL] command:write / code:not_written / of:{domain}"
  let some rests := rests | IO.FS.removeFile file; return said.push s!"[FAIL] command:write / code:no_manifest / of:{domain}"
  runnable file
  IO.FS.writeFile manifest ((← manifestFor domain file rests).pretty ++ "\n")
  return said.push s!"[INFO] manifest:{manifest.fileName.getD ""}"

end Cscl
