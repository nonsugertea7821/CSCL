import Text.Exchange.Order

/-! The cache of what the backend answered. The key is one hash of the whole text of all that the answer is made
of: what is asked, and the contents of what is read for it. Each backend has a cache of its own. What is asked again with none of that changed is not
worked out again. No part has a hash of its own from which the key would be made. -/

set_option autoImplicit false

namespace Cscl

def cacheRoot : System.FilePath := ".." / ".cache" / "kept"

/-- The backend that reads, as one hash: of the sources of the module that reads and of all it rests on, and of the Lean they are built with.
A theorem is in none of the files that are run, so when these were made does not tell whether it is still the same. What only orders the
checks and holds their outcomes against what is wanted is not among them. -/
def backendHash : IO String := do
  let trace := (← IO.appDir) / ".." / "lib" / "lean" / "Text" / "Exchange" / "Order" / "Loader.trace"
  let told ← if ← trace.pathExists then IO.FS.readFile trace else pure ""
  match told.splitOn "\"depHash\": \"" with
    | [_, l] => return (l.takeWhile Char.isAlphanum).toString
    | _ => throw <| .userError s!"[FAIL] tool:backend / code:not_known_what_it_is_made_of / file:{trace}"

def cacheDir : IO System.FilePath := return cacheRoot / (← backendHash)

/-- The parts of a key as one text, in which it can be seen where each ends. -/
def joinedInputs (parts : List String) : String := String.join (parts.map fun s => s!"{s.utf8ByteSize}:{s}")

/-- A file is there whole or not at all, whoever else lays it down. -/
def atomicWrite (file : System.FilePath) (bytes : ByteArray) : IO Unit := do
  let new := file.addExtension s!"{← IO.Process.getPID}_{(← IO.getRandomBytes 8).toUInt64LE!}"
  IO.FS.writeBinFile new bytes
  IO.FS.rename new file

/-- Did it end by what it was asked, and not by what the machine had left or by a file that was not there? Only such an answer is the same the next time. -/
def cacheable (lines : Array String) : Bool :=
  !lines.any fun l => ["ended_by_the_system", "INTERNAL PANIC", "uncaught exception", "Stack overflow", "(error code: "].any fun w => (l.splitOn w).length > 1

/-- Where a check has it laid down which costs are those of its own answers; none outside of a check. -/
initialize ledgerRef : IO.Ref (Option System.FilePath) ← IO.mkRef none
def ledgerVariable : String := "CSCL_LEDGER"
/-- A process that was started by a check is told of it by its environment. -/
def ledger : IO (Option System.FilePath) := do match ← ledgerRef.get with
  | some f => return some f
  | none => return (← IO.getEnv ledgerVariable).map System.FilePath.mk
def setLedger (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  ledgerRef.set (some (← IO.FS.realPath dir))

/-- What it took to read a source is kept under this name. -/
def costName (text : String) : String := s!"{hash text}.cost"
/-- The answer rests on what was read at these costs, now or before. -/
def charge (names : List String) : IO Unit := do
  if let some dir := ← ledger then for n in names do IO.FS.writeFile (dir / n) ""
/-- The costs of all that the answers of this check rest on. Those of what was only tried, by whomever, are not among them. -/
def charged : IO (Array System.FilePath) := do
  let some dir := ← ledger | return #[]
  let cacheDir ← cacheDir
  let names : Array String := (← dir.readDir).map (·.fileName)
  return (names.qsort (· < ·)).map fun (n : String) => cacheDir / n

/-- `of`: all the answer is made of but the backend, as one text. `out`: the file that is written with it, if there is one; it is kept as well.
`make` gives with the answer the names of the costs it was read at: they are kept with it, and are charged again each time it is given. -/
def memoized (of : String) (out : Option System.FilePath) (make : IO (Array String × List String)) : IO (Array String) := do
  let cacheDir ← cacheDir
  IO.FS.createDirAll cacheDir
  let one := s!"answer_{hash of}"
  let (lines, written, costs) := (cacheDir / s!"{one}.txt", cacheDir / s!"{one}.out", cacheDir / s!"{one}.costs")
  if ← lines.pathExists then
    charge (← IO.FS.lines costs).toList
    if let some f := out then if ← written.pathExists then IO.FS.writeBinFile f (← IO.FS.readBinFile written)
    return ← IO.FS.lines lines
  let (said, names) ← make
  charge names
  if cacheable said then
    atomicWrite costs (String.join (names.map (· ++ "\n"))).toUTF8
    if let some f := out then if ← f.pathExists then atomicWrite written (← IO.FS.readBinFile f)
    -- The lines come last: where they are, all is there.
    atomicWrite lines (String.join (said.toList.map (· ++ "\n"))).toUTF8
  return said

/-- What another backend read is of no use any more. -/
def evictStale : IO Unit := do
  unless ← cacheRoot.pathExists do return
  let now ← backendHash
  for f in ← cacheRoot.readDir do
    unless f.fileName == now do try if ← f.path.isDir then IO.FS.removeDirAll f.path else IO.FS.removeFile f.path catch _ => pure ()

end Cscl
