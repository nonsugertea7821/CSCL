import Text.Exchange.Order.Cacher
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
  initSearchPath (← findSysroot) [(← IO.appDir) / ".." / "lib" / "lean", ← cacheDir]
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
  let o ← IO.Process.output { cmd := (← IO.appPath).toString, args := words.toArray, env := ((← ledger).map fun f => (ledgerVariable, some f.toString)).toArray }
  let all := o.stdout ++ o.stderr
  if all.isEmpty then return if o.exitCode == 0 then #[] else #[s!"[FAIL] command:{words.headD ""} / code:ended_by_the_system / exit:{o.exitCode}"]
  let said := ((if all.endsWith "\n" then (all.dropEnd 1).toString else all).splitOn "\n").toArray
  -- The backend itself ends with 0 or 1.
  return if o.exitCode ≤ 1 then said else said.push s!"[FAIL] command:{words.headD ""} / code:ended_by_the_system / exit:{o.exitCode}"

/-- What it took to answer is for the one who watches over the backend, not for whoever asks: it is laid down beside what is kept. -/
def costFile (text : String) : IO System.FilePath := return (← cacheDir) / costName text

/-- So many sources are read at a time, by whomever: each takes most of a gigabyte, and more of them than there are processors are not done sooner. -/
def readAtOnce : Nat := 6

/-- Waits until fewer than that many are read, and does it. A place is held by the lock on a file, so it is free again also where the one that held it was ended. -/
def withSemaphore {A : Type} (one : IO A) : IO A := do
  let dir := (← cacheDir) / "turns"
  IO.FS.createDirAll dir
  let places ← (List.range readAtOnce).mapM fun i => IO.FS.Handle.mk (dir / toString i) .write
  repeat
    for h in places do if ← h.tryLock then
      try return ← one finally h.unlock
    IO.sleep 20
  one

/-- Each source is read by a process of its own. -/
def run (text : String) (name : Name := `asked) (keep : Option System.FilePath := none) : IO (Array String) := IO.FS.withTempFile fun h f => do
  h.putStr text
  h.flush
  let (cost, lines) := (← withSemaphore (again (["read", f.toString, name.toString] ++ (keep.map (·.toString)).toList))).partition (·.startsWith "[COST] ")
  IO.FS.createDirAll (← cacheDir)
  atomicWrite (← costFile text) (String.join (cost.toList.map (· ++ "\n"))).toUTF8
  charge [costName text]
  return lines

/-- The answer with the cost it was read at, as it is kept. -/
def runCharged (text : String) : IO (Array String × List String) := return (← run text, [costName text])

/-- What may be allocated, for each program that is written, each domain that is read and each kind of question: so much, and so much more for each word that is read. -/
def ceilings : IO (Array (String × Nat × Nat)) := do
  return (← IO.FS.lines ("cases" / "expectation" / "bound" / "allocations.txt")).filterMap fun l => match l.splitOn " " with
    | [p, n] => n.toNat?.map (p, ·, 0)
    | [p, n, k] => return (p, ← n.toNat?, ← k.toNat?)
    | _ => none

/-- Of what was laid down of the cost of answers, what is above its ceiling. A domain that is not named may take as much as `domain:other`. -/
def allocationBoundCheck (files : Array System.FilePath) : IO (Array String) := do
  let ceilings ← ceilings
  let mut out := #[]
  for f in files do for l in ← IO.FS.lines f do
    let field (key : String) : String := ((l.splitOn s!"{key}:")[1]?.map fun r => (r.splitOn " / ").headD "").getD ""
    let (of, found, size) := (field "of", (field "allocations").toNat?, (field "words").toNat?.getD 0)
    let ceiling := (ceilings.find? (·.1 == of)).orElse fun _ => if of.startsWith "domain:" then ceilings.find? (·.1 == "domain:other") else none
    match ceiling, found with
    | some (_, base, each), some found => if base + each * size < found then out := out.push s!"[FAIL] of:{of} / code:above_ceiling / allocations:{found} / ceiling:{base + each * size}"
    | none, _ => out := out.push s!"[FAIL] of:{of} / code:no_ceiling / file:cases/expectation/bound/allocations.txt"
    | _, none => out := out.push s!"[FAIL] of:{of} / code:not_counted"
  return out

/-- Has sources read in the words of some dictionaries, and `then'` done with them. The answer is of nothing but these files and what is asked. -/
def shaped (tongues sources words : List System.FilePath) (then' : String) (bounded : Bool := false) : IO (Array String) := do
  let text := asking s!"{String.join (tongues.map fun d => s!"#dictionary {paths [d]}\n")}#shape {paths sources} in {paths words}{then'}"
  -- Several sources are held against the layout too, so the answer is of that as well.
  let laid := if sources.length < 2 then [] else ["layout.cscl", "en.lexicon", "ja.lexicon"].map fun (f : String) => layoutAt / f
  let there ← (tongues ++ sources ++ words ++ laid).mapM fun f => do
    if ← f.pathExists then return s!"there {← IO.FS.readFile f}" else return "none"
  let said ← memoized (joinedInputs (text :: there)) none (runCharged text)
  if bounded then return said ++ (← allocationBoundCheck #[← costFile text]) else return said

/-- Holds where the cases stand against the layout: those that are there, and `more`. What is there is a part of what is asked, so that no answer is
kept of what stood otherwise. -/
def casesHeld (more : List String := []) : IO (Array String) := do
  let sorted (l : Array String) : List String := (l.qsort (· < ·)).toList
  let root : System.FilePath := "cases"
  let files := ((← root.walkDir).filter fun f => f.components.length > 1)
  let files ← files.filterM fun f => return !(← f.isDir)
  let cases := sorted (files.map fun f => "/".intercalate (f.components.drop 1)) ++ more
  let libraries ← librariesIn (".." / "library")
  let domains := sorted (← libraries.flatMapM fun l => return (← suppliedBy l).map (·.fileName.getD ""))
  let quoted (l : List String) : String := ", ".intercalate (l.map String.quote)
  let read : List System.FilePath := ["dict/en.cscl", "dict/lean.cscl", layoutAt / "layout.cscl", layoutAt / "en.lexicon"]
  let text := asking s!"{dictionaries "en"}#cases {quoted cases} of {quoted domains}"
  return (← memoized (joinedInputs (text :: (← read.mapM IO.FS.readFile))) none (runCharged text)).filter fun l => !l.startsWith "[OK] record:"

/-- Holds the directories of the domains against the definitions their names are taken from: each that is defined is there, and among the domains stands
none that is neither a domain nor defined. The layout has to tell the place it was read from: `start`. -/
def directoriesHeld (root : System.FilePath := "..") (start : System.FilePath := layoutAt) : IO (Array String) := do
  let ways ← layoutWays
  let mut out := #[]
  let own ← wayTo "layout"
  unless (System.FilePath.mk ".." / own).components == start.components do
    out := out.push s!"[FAIL] file:layout.cscl / code:tells_another_place / told:{own} / read_from:{"/".intercalate (start.components.drop 1)}"
  for w in ["domain", "backend", "requirement", "description", "library", "standard", "primitive"] do
    let way ← wayTo w
    unless ← (root / way).isDir do out := out.push s!"[FAIL] directory:{way} / code:not_there / told_by:{w}"
  for w in ["domain", "backend", "requirement", "description"] do
    let way ← wayTo w
    if ← (root / way).isDir then for d in (← (root / way).readDir).qsort (·.fileName < ·.fileName) do
      if ← d.path.isDir then
        let sources := (← d.path.readDir).any (·.path.extension == some "cscl")
        unless sources || ways.any (·.2 == s!"{way}/{d.fileName}") do out := out.push s!"[FAIL] directory:{way}/{d.fileName} / code:not_defined"
  -- One that stands in another has to be told as a species of it, and that is told where the one interprets the other.
  let standard ← wayTo "standard"
  if ← (root / standard).isDir then for l in ← librariesFrom (root / standard) do
    let (name, outer) := (l.fileName.getD "", l.parent.getD ".")
    if outer != root / standard then
      let wanted := s!"{outer.fileName.getD ""}_{name}"
      unless ← (l / wanted).isDir do out := out.push s!"[FAIL] directory:{← placeName l} / code:not_told_as_a_species / wanted:{wanted}"
  let told ← ["domain", "backend", "layout", "library", "standard", "primitive", "configuration"].mapM wayTo
  return if out.isEmpty then #[s!"[OK] directories:[{", ".intercalate told}]"] else out

def tongueFiles (tongue : String) : List System.FilePath := [s!"dict/{tongue}.cscl", "dict/lean.cscl"]

def memoryAt : System.FilePath := ".." / "memory"

/-- Where the aim and the norms of the whole repository stand: a domain like any other, so that others can speak of its words. -/
def canonAt : System.FilePath := (((layoutAt.parent.bind (·.parent)).getD "." / "description") / "canon")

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

/-- How the words of the memory are written in a language: those of the canon first, which it goes on from. -/
def memoryWords (tongue : String) : IO (List System.FilePath) :=
  return (canonAt / s!"{tongue}.lexicon") :: (← memoryFiles s!"words.{tongue}.cscl")

/-- Holds the memory against its own norms, and lists the aims that are open. -/
def memory (more : List System.FilePath) (then' : String := "list open_aim") (bounded : Bool := false) : IO (Array String) := do
  let sources := [canonAt / "canon.cscl"] ++ (← memoryFiles "log.cscl") ++ more
  return ← shaped (tongueFiles "ja") sources (← memoryWords "ja") s!" {then'}" bounded

/-- What the notation makes of sentences written freely: a statement, several, or what it lacks. -/
def heard (tongue : String) (sources : List System.FilePath) (words : List System.FilePath) (sentences : List String) : IO (Array String) := do
  return ← shaped (tongueFiles tongue) sources words s!" hear {", ".intercalate (sentences.map String.quote)}"

/-- What sentences come to that are written freely in the words of the memory. Its records are left out: the words are enough to read them. -/
def heardInMemory (sentences : List String) : IO (Array String) := do
  let cacheDir ← cacheDir
  IO.FS.createDirAll cacheDir
  -- Each stays a source of its own, with what it takes in at its front.
  let words ← (← memoryFiles "log.cscl").mapM fun f => do
    let told := "\n".intercalate (((← IO.FS.readFile f).splitOn "\n").filter fun l => (l.splitOn "{ because(").length < 2) ++ "\n"
    -- Named by what is in it: the same words are the same file the next time.
    let file := cacheDir / s!"words_{hash told}.cscl"
    atomicWrite file told.toUTF8
    return file
  heard "en" ([canonAt / "canon.cscl"] ++ words) (← memoryWords "en") sentences

/-- Can all that is decided and not replaced be kept at once? Apart from `memory`, as it takes longer. -/
def reconciled (more : List System.FilePath) : IO (Array String) := do
  -- The memory is held in one language and written into in the other: whether it can be read in that one would not be seen else.
  let other ← heardInMemory ["every word must be a word"]
  return other.filter failed ++ (← memory more "reconcile standing" (bounded := true))

/-- How each word of a source reads, the least case of it, and the answers to sentences asked. -/
def try' (source words : System.FilePath) (asked : List String) : IO (Array String) := do
  let rest := if asked.isEmpty then "" else s!" ask {", ".intercalate (asked.map String.quote)}"
  return ← shaped (tongueFiles "ja") [source] [words] s!" show{rest}"

end Cscl
