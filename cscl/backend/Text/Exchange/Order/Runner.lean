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

/-- Holds the memory against its own norms, and lists the aims that are open. -/
def memory (more : List System.FilePath) (then' : String := "list open_aim") : IO (Array String) := do
  let dir : System.FilePath := ".." / "memory"
  let sources := [dir / "canon.cscl", dir / "log.cscl"] ++ more
  return ← run (asking s!"{dictionaries "ja"}#shape {paths sources} in {paths [dir / "words.ja.cscl"]} {then'}")

/-- Can all that is decided and not replaced be kept at once? Apart from `memory`, as it takes longer. -/
def reconciled (more : List System.FilePath) : IO (Array String) := memory more "reconcile standing"

/-- What the notation makes of sentences written freely: a statement, several, or what it lacks. -/
def heard (tongue : String) (sources : List System.FilePath) (words : System.FilePath) (sentences : List String) : IO (Array String) := do
  return ← run (asking s!"{dictionaries tongue}#shape {paths sources} in {paths [words]} hear {", ".intercalate (sentences.map String.quote)}")

/-- How each word of a source reads, the least case of it, and the answers to sentences asked. -/
def try' (source words : System.FilePath) (asked : List String) : IO (Array String) := do
  let rest := if asked.isEmpty then "" else s!" ask {", ".intercalate (asked.map String.quote)}"
  return ← run (asking s!"{dictionaries "ja"}#shape {paths [source]} in {paths [words]} show{rest}")

end Cscl
