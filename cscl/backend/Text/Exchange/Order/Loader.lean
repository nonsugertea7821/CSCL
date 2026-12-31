import Text.Domain
import Text.Exchange.Order.Announcer
import Text.Exchange.Order.Runner

/-! Reads a domain, which is a directory, and with it the ones it needs, which are the directories beside it. What was read of a domain and
of those before it is kept until one of them, the language or the backend changes: a program does not go through the whole of the assembly
again. -/

set_option autoImplicit false

open Lean

namespace Cscl

/-- The dictionaries and what is said of how sources are laid out. -/
def groundInputs (tongue : String) : IO (List String) :=
  [s!"dict/{tongue}.cscl", "dict/lean.cscl", s!"{layoutAt}/layout.cscl", s!"{layoutAt}/{tongue}.lexicon"].mapM fun (f : String) => IO.FS.readFile f

/-- What is read of a domain: its name, and each file with its name. -/
def domainInputs (dir name tongue : String) : IO (List String) := do
  let files := (← (System.FilePath.mk dir).readDir).filter fun f => f.fileName.endsWith ".cscl" || f.fileName == s!"{tongue}.lexicon"
  return name :: (← (files.qsort (·.fileName < ·.fileName)).toList.mapM fun f => return [f.fileName, ← IO.FS.readFile f.path]).flatten

/-- Whoever comes first makes it; the others wait for that. -/
def once (lock : System.FilePath) (there : IO Bool) (make : IO Unit) : IO Unit := do
  if ← there then return
  let h ← IO.FS.Handle.mk lock .write
  h.lock
  try unless ← there do make finally h.unlock

/-- One of the domains that are needed: under which name it is kept, and what Lean is asked to have it read after those before it. `models`: where the models
of an earlier version are, and are laid down again. -/
def stepOf (needed : Array (String × String × List String)) (ground : List String) (tongue : String) (shape : String → String) (i : Nat) (models : System.FilePath) : String × String :=
  let name (i : Nat) := s!"{(needed[i]?.map (·.1)).getD ""}_{hash (joinedInputs (ground ++ (needed.extract 0 (i + 1)).toList.flatMap (·.2.2)))}"
  let (after, before) := if i == 0 then (`Text.Exchange.Request.Command, dictionaries tongue) else (.mkSimple (name (i - 1)), "")
  (name i, asking s!"{before}{shape s!" first {i + 1} models {models.toString.quote}"}" after)

/-- Reads the domains that are needed one after the other, each after what is kept of those before it, and then does what is asked. -/
def incrementalBuild (ground : List String) (needed : Array (String × String × List String)) (tongue asked : String) (shape : String → String) (short : Array String → Array String) : IO (Array String) := do
  let cacheDir ← cacheDir
  let mut said := #[]
  let mut after := `Text.Exchange.Request.Command
  let mut before := dictionaries tongue
  for ((name, _, _), i) in needed.zipIdx do
    -- Models of an earlier version are taken from where the same was read before: the same place, after the same places. By the name alone, those of another
    -- domain or of the same after others would be taken or not, by which was read first, and what is allocated would change from one check to the next.
    let way := hash ((needed.extract 0 (i + 1)).toList.map (·.2.1))
    let (one, text) := stepOf needed ground tongue shape i (cacheDir / s!"{name}_{way}.models")
    let file (end' : String) := cacheDir / s!"{one}.{end'}"
    let there := (file "olean").pathExists <||> (file "not").pathExists
    once (file "lock") there do
      let lines ← run text (.mkSimple one) (some (file "new"))
      IO.FS.writeFile (file "txt") (String.join ((short lines).toList.map (· ++ "\n")))
      if !(← (file "new").pathExists) then IO.FS.writeFile (file "not") ""
      else IO.FS.rename (file "new") (file "olean")
    -- What is refused is read once more with what is asked, to say why.
    unless ← (file "olean").pathExists do break
    said := said ++ (← IO.FS.lines (file "txt"))
    (after, before) := (.mkSimple one, "")
  return said ++ short (← run (asking s!"{before}{shape s!" {asked}"}" after))

/-- The names of all that stands beside a domain: one that is not read is told of where it could be taken. -/
def directoryEntries (places : Array System.FilePath) : IO (Array String) := do
  let there ← places.mapM fun p => return (← p.readDir).map (·.path.toString)
  return there.flatten.qsort (· < ·)

/-- What stands between a word and what it is the name of. Only the dictionaries tell it, so it is asked for once. -/
def namingSign (tongue : String) : IO String := do
  let text := asking s!"{dictionaries tongue}#sign \"names\""
  let said ← memoized (joinedInputs (text :: (← groundInputs tongue))) none (run text)
  match said.filterMap (fun l => (l.dropPrefix? "[SIGN] ").map (·.toString)) with
    | #[s] => return s
    | _ => throw <| .userError s!"[FAIL] language:{tongue} / code:no_sign / wanted:names"

/-- How the domain is spoken of to Lean. -/
def shapeOf (place tongue rest : String) : String := s!"#shape {place.quote} in {tongue.quote}{rest}"

/-- The domains that are needed for one, itself the last of them. What is refused here is told by the one that reads it. -/
def neededFor (place tongue : String) : IO (Array Domain × Array (String × String × List String)) := do
  let found ← try pure ((← domainsAt (← namingSign tongue) place).getD #[]) catch _ => pure #[]
  return (found, ← found.mapM fun d => do
    let dir := ((d.files[0]?.bind fun f => (System.FilePath.mk f.1).parent).map (·.toString)).getD ""
    return (d.name, dir, ← domainInputs dir d.name tongue))

/-- `asked`: what comes after the domain on the line of the command. `out`: the file that this has written, if it has one written. -/
def load (place : System.FilePath) (tongue asked : String) (out : Option System.FilePath := none) : IO (Array String) := do
  IO.FS.createDirAll (← cacheDir)
  let place := (place.toString.dropEndWhile (· == '/')).toString
  let (root, places) ← placesOf place
  let above := s!"{root}/"
  let short (l : Array String) := l.map (·.replace above "")
  let ground ← groundInputs tongue
  let (found, needed) ← neededFor place tongue
  let work := incrementalBuild ground needed tongue asked (shapeOf place tongue) short
  -- Where it is not known what is needed, the answer is not kept: it is of something that is not told here.
  if needed.isEmpty then work else memoized (joinedInputs ([tongue, place, asked] ++ ground ++ needed.toList.flatMap (fun (_, dir, own) => dir :: own) ++ (← directoryEntries places).toList ++ found.toList.map fun d => s!"{d.name}: {d.classified}")) out work

/-- Has what was seen held against the norms of a domain of the backend. -/
def against (command domain : String) (lines : Array String) : IO (Array String) := do
  IO.FS.createDirAll (← cacheDir)
  let norms := layoutAt.parent.getD "." / domain
  let told := "\n".intercalate lines.toList ++ "\n"
  let file := (← cacheDir) / s!"seen_{hash told}.txt"
  atomicWrite file told.toUTF8
  let text := asking s!"{dictionaries "en"}#{command} {file.toString.quote} by {norms.toString.quote}"
  let read ← [s!"{domain}.cscl", "en.lexicon"].mapM fun (f : String) => IO.FS.readFile (norms / f)
  return (← memoized (joinedInputs (text :: told :: read)) none (run text)).filter fun l => !l.startsWith "[OK] record:"

/-- Holds the laws of all domains of a library against the norms for renamings. Each domain is read by itself, and what it gives is kept. -/
def renamings (library : System.FilePath) : IO (Array String) := do
  let domains ← (← librariesFrom library).flatMapM suppliedBy
  let tasks ← domains.mapM fun d => IO.asTask (load d "en" "laws")
  let said := (← tasks.mapM fun t => do IO.ofExcept (← IO.wait t)).flatten
  let bad := said.filter failed
  unless bad.isEmpty do return bad
  let lines := said.filterMap fun l => (l.dropPrefix? "[LAW] ").map (·.toString)
  against "renamings" "renaming" lines

/-- The domains of norms that something is held against by the tool: what a law says that stands elsewhere is only written down. -/
def enforced : List String := ["layout", "renaming", "agenda", "dependence"]

/-- Holds the aims of the memory against the norms for aims. An aim is defined as the law that has its name; the record that meets it is told by the
memory. One that was replaced is none any more. -/
def aims : IO (Array String) := do
  let mut told := #["thing tool command"]
  let mut laws : List String := []
  for d in enforced do
    told := told ++ #[s!"thing domain:{d} domain", s!"line enforces tool domain:{d}"]
    for l in toldIn d (← IO.FS.readFile (layoutAt.parent.getD "." / d / s!"{d}.cscl")) do if l.what == .claimed then
      let n := (l.name.splitOn ".").getLastD ""
      if laws.contains n then return #[s!"[FAIL] law:{n} / code:already_named"]
      laws := n :: laws
      told := told ++ #[s!"thing law:{n} law", s!"line governs law:{n} domain:{d}"]
  let mut records : List (String × List String) := []
  for f in ← memoryFiles "log.cscl" do
    for l in toldIn "" (← IO.FS.readFile f) do if l.says.contains ".because" then records := (l.name, l.says) :: records
  let rec after (w : String) : List String → List String
    | a :: "(" :: b :: rest => if a == w then b :: after w rest else after w ("(" :: b :: rest)
    | _ :: rest => after w rest
    | [] => []
  let gone := records.flatMap fun (_, says) => after ".replacing" says
  let bare (n : String) : String := (n.drop 1).toString
  let open' := records.reverse.filter fun (n, says) => says.head? == some ".aim" && !gone.contains n
  for (n, _) in open' do
    told := told.push s!"thing {bare n} aim"
    if laws.contains (bare n) then told := told.push s!"line defined_as {bare n} law:{bare n}"
  for (r, says) in records do for n in after ".meeting" says do if open'.any (·.1 == n) then
    told := told ++ #[s!"thing report:{bare r}:{bare n} report", s!"line meets report:{bare r}:{bare n} {bare n}"]
  against "facts" "agenda" told

/-- What of the domains of a library is seen from their names, their places and the words they use. A domain presumes a processor if it is `cpu` or
`assembly`, or draws on one that does, over however many steps; that of a kernel has the name of the directory it stands in, in `os` or below. -/
def dependences (library : System.FilePath) : IO (Array String) := do
  let shelves' ← librariesFrom library
  let mut told := #["thing processor processor"]
  let mut all : Array (String × List Line) := #[]
  for l in shelves' do
    let name := l.fileName.getD ""
    told := told.push s!"thing directory:{name} directory"
    for d in ← suppliedBy l do
      let n := d.fileName.getD ""
      if all.any (·.1 == n) then return #[s!"[FAIL] domain:{n} / code:already_named"]
      all := all.push (n, (parseSources ((← filesBelow d).filter (·.1.extension == some "cscl"))).1)
      told := told.push s!"thing {n} domain"
      if n == name then
        told := told.push s!"line displays directory:{name} {n}"
        if l.components.contains "os" then told := told ++ #[s!"thing kernel:{n} kernel", s!"line portrays {n} kernel:{n}"]
  for l in shelves' do for o in shelves' do if l.parent == some o then
    told := told.push s!"line stands_within directory:{l.fileName.getD ""} directory:{o.fileName.getD ""}"
  let of (w : String) : String := (w.splitOn ".").headD ""
  let others (n : String) (l : Line) : List String := (l.words.map of).eraseDups.filter fun o => o != n && all.any (·.1 == o)
  let drawn : Std.HashMap String (List String) := .ofList (all.toList.map fun (n, ls) => (n, (ls.flatMap (others n)).eraseDups))
  let headless (n : String) : Bool := !all.any fun (o, _) => n.startsWith s!"{o}_"
  let mut presuming := ["cpu", "assembly"]
  for _ in all do for (n, _) in all do
    if !presuming.contains n && (drawn.getD n []).any presuming.contains then presuming := n :: presuming
  for (n, ls) in all do
    -- What a law speaks of by a word that is defined in the same domain, it speaks of as well.
    let mut meant : Std.HashMap String (List String) := {}
    for l in ls do if l.what != .claimed then
      meant := meant.insert l.name ((l.words ++ l.words.flatMap fun w => meant.getD w []).eraseDups)
    for o in drawn.getD n [] do told := told.push s!"line draws_on {n} {o}"
    for (o, _) in all do if n.startsWith s!"{o}_" then told := told.push s!"line headed_by {n} {o}"
    if presuming.contains n then told := told.push s!"line presumes {n} processor"
    if ls.any fun l => l.what != .claimed && l.name == s!"{n}.byte" then told := told ++ #[s!"thing byte:{n} byte", s!"line encloses {n} byte:{n}"]
    for l in ls do if l.what == .claimed then
      told := told ++ #[s!"thing law:{l.name} law", s!"line governs law:{l.name} {n}"]
      let on := (((l.words ++ l.words.flatMap fun w => meant.getD w []).map of).eraseDups).filter fun o => all.any (·.1 == o)
      if on.any fun o => presuming.contains o && (o != n || headless n) then told := told.push s!"line shifts processor law:{l.name}"
      for o in on do if told.contains s!"thing kernel:{o} kernel" then
        told := told.push s!"line sways kernel:{o} law:{l.name}"
  against "facts" "dependence" told

end Cscl
