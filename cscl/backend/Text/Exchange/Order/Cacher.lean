import Text.Exchange.Order

/-! The cache of what the backend answered. The key is a hash of all that the answer is made of: the backend, what is asked, and what is read for it.
What is asked again with none of that changed is not worked out again. -/

set_option autoImplicit false

namespace Cscl

def cacheDir : System.FilePath := ".." / ".cache" / "kept"

/-- The backend that reads, as one hash: of the sources of the module that reads and of all it rests on, and of the Lean they are built with.
A theorem is in none of the files that are run, so when these were made does not tell whether it is still the same. What only orders the
checks and holds their outcomes against what is wanted is not among them. -/
def backendHash : IO String := do
  let trace := (← IO.appDir) / ".." / "lib" / "lean" / "Text" / "Exchange" / "Order" / "Loader.trace"
  let told ← if ← trace.pathExists then IO.FS.readFile trace else pure ""
  match told.splitOn "\"depHash\": \"" with
    | [_, l] => return (l.takeWhile Char.isAlphanum).toString
    | _ => throw <| .userError s!"[FAIL] tool:backend / code:not_known_what_it_is_made_of / file:{trace}"

/-- A file is there whole or not at all, whoever else lays it down. -/
def atomicWrite (file : System.FilePath) (bytes : ByteArray) : IO Unit := do
  let new := file.addExtension s!"{← IO.monoNanosNow}_{← IO.Process.getPID}"
  IO.FS.writeBinFile new bytes
  IO.FS.rename new file

/-- Did it end by what it was asked, and not by what the machine had left? Only such an answer is the same the next time. -/
def cacheable (lines : Array String) : Bool :=
  !lines.any fun l => ["ended_by_the_system", "INTERNAL PANIC", "uncaught exception", "Stack overflow"].any fun w => (l.splitOn w).length > 1

/-- `of`: the cache key: a hash of all the answer is made of but the backend. `out`: the file that is written with it, if there is one; it is kept as well. -/
def memoized (of : UInt64) (out : Option System.FilePath) (make : IO (Array String)) : IO (Array String) := do
  IO.FS.createDirAll cacheDir
  let one := s!"answer_{← backendHash}_{of}"
  let (lines, written) := (cacheDir / s!"{one}.txt", cacheDir / s!"{one}.out")
  if ← lines.pathExists then
    if let some f := out then if ← written.pathExists then IO.FS.writeBinFile f (← IO.FS.readBinFile written)
    return ← IO.FS.lines lines
  let said ← make
  if cacheable said then
    if let some f := out then if ← f.pathExists then atomicWrite written (← IO.FS.readBinFile f)
    -- The lines come last: where they are, all is there.
    atomicWrite lines (String.join (said.toList.map (· ++ "\n"))).toUTF8
  return said

/-- What another backend read is of no use any more. -/
def evictStale : IO Unit := do
  unless ← cacheDir.pathExists do return
  let now ← backendHash
  for f in ← cacheDir.readDir do
    unless (f.fileName.splitOn s!"_{now}_").length > 1 do try IO.FS.removeFile f.path catch _ => pure ()

end Cscl
