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

/-- `of`: all the answer is made of but the backend, as one text. `out`: the file that is written with it, if there is one; it is kept as well. -/
def memoized (of : String) (out : Option System.FilePath) (make : IO (Array String)) : IO (Array String) := do
  let cacheDir ← cacheDir
  IO.FS.createDirAll cacheDir
  let one := s!"answer_{hash of}"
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
  unless ← cacheRoot.pathExists do return
  let now ← backendHash
  for f in ← cacheRoot.readDir do
    unless f.fileName == now do try if ← f.path.isDir then IO.FS.removeDirAll f.path else IO.FS.removeFile f.path catch _ => pure ()

end Cscl
