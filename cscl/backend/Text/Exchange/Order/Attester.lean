import Text.Exchange.Order.Publisher
import Text.Exchange.Order.Watcher

/-! Runs a file against what it is expected to do, and lays down beside it what came of that, on which system. What is expected is written by a
person, in `expectation/`, for the configuration of the same name. That it did so once, here, is all that is told: not that an interpretation is
right. What could not be run is neither passed nor failed. -/

set_option autoImplicit false

open Lean

namespace Cscl

/-- One run: what the file is given, and what it is to give back. -/
structure Expectation where
  name : String
  source : System.FilePath
  arguments : List String := []
  input : String := ""
  output : String := ""
  exitCode : Nat

/-- Only what is known may be told, so that a slip of the pen is not passed over. -/
def parseExpectation (source : System.FilePath) (text : String) : Except String Expectation := do
  let told ← (Json.parse text).mapError fun _ => "no_json"
  let fields ← told.getObj?.mapError fun _ => "not_an_object"
  for (key, _) in fields.toList do
    unless ["arguments", "input", "output", "exitCode"].contains key do throw s!"unknown_field / field:{key}"
  let field {α : Type} [FromJson α] (key : String) (default : Option α) : Except String α :=
    match told.getObjVal? key, default with
    | .ok j, _ => (fromJson? j).mapError fun _ => s!"wrong_kind / field:{key}"
    | .error _, some d => pure d
    | .error _, none => throw s!"field_missing / field:{key}"
  return { name := source.fileStem.getD "", source, arguments := ← field "arguments" (some []), input := ← field "input" (some ""),
           output := ← field "output" (some ""), exitCode := ← field "exitCode" none }

/-- The system and the processor as the platform of an OCI image names them. -/
structure Platform where
  os : String
  architecture : String
  deriving BEq

def Platform.said (p : Platform) : String := s!"{p.os}/{p.architecture}"

/-- What a file is made for, by how it begins. -/
def targetOf (bytes : ByteArray) : Option Platform :=
  let at' (i : Nat) : Nat := (bytes.data.getD i 0).toNat
  let pair (i : Nat) : Nat := at' i + 256 * at' (i + 1)
  if [0, 1, 2, 3].map at' == [0x7f, 0x45, 0x4c, 0x46] then
    match pair 18 with | 62 => some ⟨"linux", "amd64"⟩ | 183 => some ⟨"linux", "arm64"⟩ | _ => none
  else if [0, 1].map at' == [0x4d, 0x5a] then
    match pair (pair 60 + 4) with | 0x8664 => some ⟨"windows", "amd64"⟩ | 0xaa64 => some ⟨"windows", "arm64"⟩ | _ => none
  else none

/-- What this runs on, and which version of the system it is. Nothing is told by which one machine or person could be known. -/
def host : IO (Platform × String) := do
  let architecture := match (System.Platform.target.splitOn "-").headD "" with | "x86_64" => "amd64" | "aarch64" => "arm64" | a => a
  let os := if System.Platform.isWindows then "windows" else if System.Platform.isOSX then "darwin" else "linux"
  let told ← IO.Process.output (if System.Platform.isWindows then { cmd := "cmd", args := #["/c", "ver"] } else { cmd := "uname", args := #["-r"] })
  let said := told.stdout.trimAscii.toString
  -- "Microsoft Windows [Version 10.0.20348.2]"
  let version := if System.Platform.isWindows then ((((said.splitOn "[").getLast?.getD "").splitOn "]").headD "").splitOn " " |>.getLast?.getD "" else said
  return (⟨os, architecture⟩, version)

/-- What came of one run. -/
inductive Outcome where
  | passed
  | failed (of' wanted found : String)
  | notRun (cause : String)

def outcomeOf (e : Expectation) (file : System.FilePath) : IO Outcome := do
  let done ← try pure (some (← ran file e.arguments e.input.toUTF8)) catch _ => pure none
  let some done := done | return .notRun "not_started"
  let some (given, code) := done | return .notRun "timed_out"
  if code.toNat != e.exitCode then return .failed "exitCode" (toString e.exitCode) (toString code)
  if given != e.output.toUTF8 then return .failed "output" e.output.quote (((String.fromUTF8? given).map (·.quote)).getD s!"{given.size}_bytes")
  return .passed

/-- What was seen, as a statement about the file that is known elsewhere (in-toto, test-result): what it was held against, and the system it ran on, told
as the platform of an OCI image is. -/
def attestationFor (file : System.FilePath) (platform : Platform) (version : String) (all : Array (Expectation × Bool)) : IO Json := do
  let system := Json.mkObj [("architecture", platform.architecture), ("os", platform.os), ("os.version", version)]
  let environment := Json.mkObj [("name", "environment"), ("digest", Json.mkObj [("sha256", sha256 system.compress.toUTF8)]),
    ("annotations", Json.mkObj [("cscl_platform", system)])]
  let held ← all.mapM fun (e, _) => described s!"expectation/{(e.source.parent.bind (·.fileName)).getD ""}/{e.name}.json" e.source
  let names (good : Bool) : Json := toJson ((all.filter (·.2 == good)).map (·.1.name))
  return Json.mkObj [("_type", "https://in-toto.io/Statement/v1"), ("subject", Json.arr #[← described (file.fileName.getD "") file]),
    ("predicateType", "https://in-toto.io/attestation/test-result/v0.1"),
    ("predicate", Json.mkObj [("result", if all.all (·.2) then "PASSED" else "FAILED"), ("configuration", Json.arr (held.push environment)),
      ("passedTests", names true), ("failedTests", names false)])]

/-- The laws that a file takes for granted, as it is told beside it: where it does not do what was expected, one of them may not be so. -/
def assumptionsOf (file : System.FilePath) : IO (Array String) := do
  unless ← (manifestOf file).pathExists do return #[]
  let text ← IO.FS.readFile (manifestOf file)
  let told : Except String (Array String) := do (← (← Json.parse text).getObjVal? "predicate").getObjValAs? (Array String) "assumptions"
  return told.toOption.getD #[]

def attest (configuration file : System.FilePath) : IO (Array String) := do
  let fail (code : String) := s!"[FAIL] command:test / code:{code}"
  let name := configuration.fileName.getD ""
  let there := (((configuration.parent.bind (·.parent)).getD ".") / (← wayTo "expectation")) / name
  unless ← file.pathExists do return #[fail s!"no_such_file / file:{file}"]
  let attestation := attestationOf file
  if ← attestation.pathExists then IO.FS.removeFile attestation
  let entries ← if ← there.isDir then there.readDir else pure #[]
  let sources := (entries.filter (·.path.extension == some "json")).qsort (·.fileName < ·.fileName)
  if sources.isEmpty then return #[fail s!"no_expectation / wanted:expectation/{name}/name.json"]
  let mut all : Array Expectation := #[]
  let mut out := #[]
  for f in sources do match parseExpectation f.path (← IO.FS.readFile f.path) with
    | .ok e => all := all.push e
    | .error m => out := out.push s!"[FAIL] expectation:{name}/{f.fileName} / code:{m}"
  unless out.isEmpty do return out
  let (here, version) ← host
  let bytes ← IO.FS.readBinFile file
  let target := targetOf bytes
  unless target == some here do
    return #[s!"[OPEN] command:test / code:not_run / made_for:{(target.map (·.said)).getD "unknown"} / here:{here.said}", fail "not_all_run"]
  -- By its whole path: a bare name would be looked for among the programs of the system.
  let program ← IO.FS.realPath file
  let mut held := #[]
  let mut open' := false
  for e in all do match ← outcomeOf e program with
    | .passed => held := held.push (e, true); out := out.push s!"[OK] expectation:{name}/{e.name}"
    | .failed of' wanted found => held := held.push (e, false); out := out.push s!"[FAIL] expectation:{name}/{e.name} / code:differs / of:{of'} / wanted:{wanted} / found:{found}"
    | .notRun cause => open' := true; out := out.push s!"[OPEN] expectation:{name}/{e.name} / code:not_run / cause:{cause}"
  if held.any (!·.2) then
    let doubted ← assumptionsOf file
    unless doubted.isEmpty do out := out.push s!"[INFO] assumptions:[{", ".intercalate doubted.toList}]"
  -- The file that ran is the one that is told of.
  unless sha256 (← IO.FS.readBinFile file) == sha256 bytes do return out.push (fail "file_changed")
  if open' then return out.push (fail "not_all_run")
  IO.FS.writeFile attestation ((← attestationFor file here version held).pretty ++ "\n")
  return out.push s!"[INFO] attestation:{attestation.fileName.getD ""} / os:{here.os} / architecture:{here.architecture}"

end Cscl
