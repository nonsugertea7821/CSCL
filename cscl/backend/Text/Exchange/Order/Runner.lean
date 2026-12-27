import Text.Exchange.Order
import Text.Exchange.Request.Command

/-! Has Lean read what is asked, and gives what came out line by line. -/

set_option autoImplicit false

open Lean Elab

namespace Cscl

def dictionaries (tongue : String) : String := s!"#dictionary \"dict/{tongue}.cscl\"\n#dictionary \"dict/lean.cscl\"\n"

def paths (l : List System.FilePath) : String := ", ".intercalate (l.map fun p => p.toString.quote)

/-- What is asked in a source of Lean, after what was read before in the module `after`. -/
def asking (body : String) (after : Name := `Text.Exchange.Request.Command) : String := s!"import {after}\nnamespace Memory\nopen Cscl\n{body}\nend Memory\n"

/-- The lines of a message. What Lean refuses in its own words is a failure as well. -/
def linesOf (m : Message) : IO (List String) := do
  let said ← m.data.toString
  let said := if said.endsWith "\n" then (said.dropEnd 1).toString else said
  let mark := match m.severity with
    | .error => if failed ((said.splitOn "\n").headD "") then "error: " else "error: [FAIL] code:refused / "
    | .warning => "warning: "
    | .information => ""
  return (mark ++ said).splitOn "\n"

unsafe def allowed' : IO Unit := enableInitializersExecution
/-- What a module sets up when it is imported may run. -/
@[implemented_by allowed'] opaque allowed : IO Unit

/-- Reads a source of Lean, once in the life of a process: what is imported a second time is not shared with the others any more, and takes some
gigabytes. `keep`: where what was read is laid down, if nothing in it was refused. -/
def readOnce (text : String) (name : Name) (keep : Option System.FilePath) : IO (Array String) := do
  allowed
  initSearchPath (← findSysroot) [(← IO.appDir) / ".." / "lib" / "lean", ".." / ".cache" / "kept"]
  let ctx := Parser.mkInputContext text name.toString
  let (header, start, messages) ← Parser.parseHeader ctx
  let (env, messages) ← processHeader header {} messages ctx (mainModule := name)
  -- What was not found to import is told here only: with nothing read, the rest would say no more.
  let (env, messages) ← if messages.hasErrors then pure (env, messages) else do
    let s ← IO.processCommands ctx start (Command.mkState env messages {})
    pure (s.commandState.env, s.commandState.messages)
  if let some f := keep then unless messages.hasErrors do writeModule env f
  return (← messages.toList.mapM linesOf).flatten.toArray

/-- The backend itself, once more, for what is to be done beside something else. -/
def again (words : List String) : IO (Array String) := do
  let o ← IO.Process.output { cmd := (← IO.appPath).toString, args := words.toArray }
  let all := o.stdout ++ o.stderr
  if all.isEmpty then return if o.exitCode == 0 then #[] else #[s!"[FAIL] command:{words.headD ""} / code:ended_by_the_system / exit:{o.exitCode}"]
  return ((if all.endsWith "\n" then (all.dropEnd 1).toString else all).splitOn "\n").toArray

/-- Each source is read by a process of its own. -/
def run (text : String) (name : Name := `asked) (keep : Option System.FilePath := none) : IO (Array String) := IO.FS.withTempFile fun h f => do
  h.putStr text
  h.flush
  again (["read", f.toString, name.toString] ++ (keep.map (·.toString)).toList)

def memoryAt : System.FilePath := ".." / "memory"

/-- What was put into the memory with each proposal, in a directory of its own: two that are made beside each other change no file of each other.
They are read in the order of their numbers, so a record stands after those that were there when it was made. -/
def proposals : IO (List String) := do
  let dir := memoryAt / "proposals"
  unless ← dir.pathExists do return []
  let found ← (← dir.readDir).filterM (·.path.isDir)
  return (found.map (·.fileName)).qsort (· < ·) |>.toList

/-- The files of that name: the one of the memory itself, and those of the proposals that have one. -/
def memoryFiles (name : String) : IO (List System.FilePath) := do
  let own : List System.FilePath := (← proposals).map fun (p : String) => ((memoryAt / "proposals") / p) / name
  return (memoryAt / name) :: (← own.filterM fun f => f.pathExists)

/-- Holds the memory against its own norms, and lists the aims that are open. -/
def memory (more : List System.FilePath) (then' : String := "list open_aim") : IO (Array String) := do
  let sources := [memoryAt / "canon.cscl"] ++ (← memoryFiles "log.cscl") ++ more
  return ← run (asking s!"{dictionaries "ja"}#shape {paths sources} in {paths (← memoryFiles "words.ja.cscl")} {then'}")

/-- What the notation makes of sentences written freely: a statement, several, or what it lacks. -/
def heard (tongue : String) (sources : List System.FilePath) (words : List System.FilePath) (sentences : List String) : IO (Array String) := do
  return ← run (asking s!"{dictionaries tongue}#shape {paths sources} in {paths words} hear {", ".intercalate (sentences.map String.quote)}")

/-- What sentences come to that are written freely in the words of the memory. Its records are left out: the words are enough to read them. -/
def heardInMemory (sentences : List String) : IO (Array String) := IO.FS.withTempFile fun h words => do
  for f in ← memoryFiles "log.cscl" do
    for l in (← IO.FS.readFile f).splitOn "\n" do unless (l.splitOn "{ because(").length > 1 do h.putStrLn l
  h.flush
  heard "en" [memoryAt / "canon.cscl", words] (← memoryFiles "words.en.cscl") sentences

/-- Can all that is decided and not replaced be kept at once? Apart from `memory`, as it takes longer. -/
def reconciled (more : List System.FilePath) : IO (Array String) := do
  -- The memory is held in one language and written into in the other: whether it can be read in that one would not be seen else.
  let other ← heardInMemory ["every word must be a word"]
  return other.filter failed ++ (← memory more "reconcile standing")

/-- How each word of a source reads, the least case of it, and the answers to sentences asked. -/
def try' (source words : System.FilePath) (asked : List String) : IO (Array String) := do
  let rest := if asked.isEmpty then "" else s!" ask {", ".intercalate (asked.map String.quote)}"
  return ← run (asking s!"{dictionaries "ja"}#shape {paths [source]} in {paths [words]} show{rest}")

end Cscl
