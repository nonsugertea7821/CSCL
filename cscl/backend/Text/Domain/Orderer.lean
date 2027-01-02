import Text.Domain
import Text.Domain.Placer
import Text.Domain.Illustrator

/-! Takes a directory and gives the domains it needs, those that rest on nothing first. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- What rests on nothing left out comes first. What rests on itself in the end is refused. -/
partial def inOrder (what : String) (left : List (String × List String)) (done : List String := []) : Except String (List String) :=
  if left.isEmpty then .ok done.reverse else
  match left.find? fun (_, on) => on.all fun o => !left.any (·.1 == o) with
  | some (n, _) => inOrder what (left.filter (·.1 != n)) (n :: done)
  | none =>
    -- What only rests on the circle is no part of it.
    let rec core (l : List (String × List String)) (n : Nat) : List (String × List String) := match n with
      | 0 => l | n + 1 => core (l.filter fun (x, _) => l.any (·.2.contains x)) n
    let left := core left left.length
    .error s!"[FAIL] code:goes_in_a_circle / {what}:[{", ".intercalate (left.map (·.1))}]"

/-- All that `name` rests on, and itself, in a topological order: the dependency with the most to read below it comes first, in the very order in which it is
read for itself. What was read for one domain is then what the next one starts from. No circle may be in `on`; it has the size of each as well. -/
partial def sharedOrder (on : List (String × List String × Nat)) (name : String) : List String :=
  let below (n : String) : List String := ((on.find? (·.1 == n)).map (·.2.1)).getD []
  let rec closure (seen : List String) (n : String) : List String := if seen.contains n then seen else (below n).foldl closure (n :: seen)
  let weight (n : String) : Nat := (closure [] n).foldl (fun k x => k + ((on.find? (·.1 == x)).map (·.2.2)).getD 0) 0
  let rec order (done : List String) (n : String) : List String :=
    if done.contains n then done else
    let next := ((below n).map fun x => (weight x, x)).mergeSort fun (k, x) (l, y) => k > l || (k == l && x ≤ y)
    (next.foldl (fun d (_, x) => order d x) done) ++ [n]
  order [] name

/-- A directory is a domain: its name is that of the domain, and its files are read in the order they need. `names`: what stands between a word and
what it is the name of. -/
def readDomain (names : String) (places : Array System.FilePath) (name : String) : IO Domain := do
  let dir ← match (← standing places name).toList with
    | [p] => pure s!"{p}/{name}"
    | l => throw <| .userError s!"[FAIL] domain:{name} / code:more_than_one_place / places:[{", ".intercalate (← l.mapM placeName)}]"
  let entries ← System.FilePath.readDir dir
  let paths : Array String := ((entries.map fun e => e.path.toString).filter fun p => p.endsWith ".cscl").qsort fun a b => a < b
  if paths.isEmpty then throw <| .userError s!"[FAIL] domain:{name} / code:no_source"
  let texts : Array (String × String) ← paths.mapM fun p => do let t ← IO.FS.readFile (System.FilePath.mk p); return (p, t)
  let told (text : String) : List String := (text.splitOn "\n").flatMap fun l => match l.splitOn names with
    | h :: _ :: _ => wordsIn h | _ => []
  let all := texts.map fun (p, t) => (p, told t, wordsIn t)
  let on := all.map fun (p, _, used) => (p, (all.filter fun (q, says, _) => q != p && says.any used.contains).toList.map (·.1))
  match inOrder "files" on.toList with
  | .ok l => Domain.at' dir (l.filterMap fun p => texts.find? (·.1 == p)).toArray
  | .error m => throw <| .userError m

/-- The domains a domain needs, and itself, those that are needed first. Which these are is seen from the names it uses: nothing else says it. -/
def readDomains (names : String) (places : Array System.FilePath) (name : String) : IO (Array Domain) := do
  let mut open' := [name]
  let mut found : Array (Domain × List String) := #[]
  repeat
    let n :: rest := open' | break
    open' := rest
    if found.any (·.1.name == n) then continue
    let d ← readDomain names places n
    let on := (d.files.toList.flatMap fun (_, t) => (wordsIn t).filterMap fun w => match w.splitOn "." with
      | x :: y :: _ => if x.isEmpty || y.isEmpty then none else some ((x.dropWhile (· == '_')).toString) | _ => none).eraseDups.filter (· != n)
    for o in on do if (← standing places o).isEmpty then throw <| .userError s!"[FAIL] domain:{n} / code:no_such_domain / name:{o}"
    found := found.push (d, on)
    open' := open' ++ on
  match inOrder "domains" (found.toList.map fun (d, on) => (d.name, on)) with
  | .ok _ => return ((sharedOrder (found.toList.map fun (d, on) => (d.name, on, d.files.foldl (fun n f => n + f.2.utf8ByteSize) 0)) name).filterMap fun n => (found.find? (·.1.name == n)).map (·.1)).toArray
  | .error m => throw <| .userError m

def takeUpCases : CommandElabM Unit := do
  -- The same case is laid down again by each domain that saw it hold: the last has seen the most.
  let last : Std.HashMap String (PartialModel × List Record) := (modelsKept.getState (← getEnv)).foldl (fun m (k, x) => m.insert k x) {}
  for (k, x) in last do
    unless (← modelsFound.get).contains k do modelsFound.modify (·.insert k x)
def layDownCases : CommandElabM Unit := do
  for (k, d, seen) in (← modelsFound.get).toArray do
    modifyEnv (modelsKept.addEntry · (k, { elements := d.elements, lines := d.lines, none' := d.none' }, seen))

unsafe def writeModels' (f : System.FilePath) (all : Array (String × PartialModel)) : IO Unit :=
  saveModuleData f `models { (default : ModuleData) with entries := #[(`models, #[unsafeCast all])] }
unsafe def readModels' (f : System.FilePath) : IO (Array (String × PartialModel)) := do
  let (data, _) ← readModuleData f
  let some (_, l) := data.entries[0]? | return #[]
  let some (x : EnvExtensionEntry) := l[0]? | return #[]
  return unsafeCast x
/-- Models are laid down for the version of a domain that is read next, as Lean lays down a module. The place is one of this backend alone, so what is
read has the form in which it was written. -/
@[implemented_by writeModels'] opaque writeModels (f : System.FilePath) (all : Array (String × PartialModel)) : IO Unit
@[implemented_by readModels'] opaque readModels (f : System.FilePath) : IO (Array (String × PartialModel))

def deserializeModels (f : System.FilePath) : IO Unit := do
  if ← f.pathExists then modelsBefore.set (Std.HashMap.ofList (← readModels f).toList)
/-- `laws`: those of the domain that was read. It is moved to its place when it is whole, as others may be reading there. -/
def serializeModels (f : System.FilePath) (laws : Array Name) : IO Unit := do
  let (found, against) := (← modelsFound.get, ← countermodels.get)
  let bare (d : PartialModel) : PartialModel := { elements := d.elements, lines := d.lines, none' := d.none' }
  let all : Array (String × PartialModel) := laws.flatMap fun (n : Name) =>
    let (at', not') := (toString n, s!"¬ {n}")
    (match found[at']? with | some (d, _) => #[(at', bare d)] | none => #[]) ++ (match against[not']? with | some d => #[(not', bare d)] | none => #[])
  if all.isEmpty then return
  let new := f.addExtension s!"{← IO.Process.getPID}"
  writeModels new all
  IO.FS.rename new f

def lexiconOf (d : Domain) (tongue : String) : String :=
  s!"{((System.FilePath.mk d.files[0]!.1).parent.map (·.toString)).getD "."}/{tongue}.lexicon"

/-- What is in the files of a domain, as one hash: another domain of the same name is another. -/
def contentHash (d : Domain) (tongue : String) : CommandElabM UInt64 := do
  return hash (d.name, (← IO.FS.readFile (lexiconOf d tongue)), d.files.map (·.2))

def domainsAt (names path : String) : IO (Option (Array Domain)) := do
  unless ← System.FilePath.isDir path do return none
  let path := System.FilePath.mk ((path.dropEndWhile (· == '/')).toString)
  return some (← readDomains names (← placesOf path).2 (path.fileName.getD ""))

/-- The sign that stands for a word of the grammar in the language that was read. -/
elab "#sign " w:str : command => do logInfo m!"[SIGN] {← sign w.getString}"

/-- What is in a domain is read in the space of that name. -/
def inside (space : Name) : CommandElabM Unit := modifyScope fun s => { s with currNamespace := space }

/-- The norms in a directory, with all that they rest on. The laws are those that stand there: what another domain says is held against nothing here. -/
def normsOf (norms : System.FilePath) : CommandElabM Norms := do
  let space ← getCurrNamespace
  let domains := (← domainsAt (← sign "names") norms.toString).getD #[]
  if domains.size < 2 then
    let (book, rules) ← normsAt norms
    return { book, rules, space, home := space }
  let b : Book := entries.getState (← getEnv)
  let tongue := if b.nounFirst then "en" else "ja"
  let home := space ++ .mkSimple (norms.fileName.getD "")
  let (book, rules) ← apart do
    for d in domains do
      dictionary (lexiconOf d tongue) (.mkSimple d.name)
      inside (space ++ .mkSimple d.name)
      for (path, text) in d.files do layDownNorms path text
      inside space
  return { book, rules := rules.filter (·.name.getPrefix == home), space, home }

/-- Holds what was seen against the norms in a directory. Each line of what was seen names a thing and its word, `thing name word`, or tells how two
stand, `line morphism one other`; or that it is not looked at whether any stand so, `unseen morphism`. Where a norm says that something must be so, what is not is only told of: it is still to be reached. Where it says
that it is so, that is a failure. -/
def factsHeld (norms : System.FilePath) (lines : Array String) : CommandElabM Unit := do
  let told ← normsOf norms
  let (book, rules) := (told.book, told.rules)
  let word (s : String) : CommandElabM Name := do
    match told.word? s with
    | some n => pure n | none => throwError "[FAIL] file:{norms} / code:no_word / wanted:{s}"
  let mut d : PartialModel := {}
  let mut placed : Std.HashMap String Nat := {}
  let mut things : Array (String × Nat) := #[]
  let mut unseen : List Name := []
  for l in lines do match l.splitOn " " with
    | ["unseen", m] => unseen := (← word m) :: unseen
    | ["thing", n, w] =>
      if placed.contains n then throwError "[FAIL] code:already_named / of:{n}"
      let (d', i) := d.add (.thing (← word w))
      d := d'; placed := placed.insert n i; things := things.push (n, i)
    | ["line", m, a, b] =>
      let (some i, some j) := (placed[a]?, placed[b]?) | throwError "[FAIL] code:not_told / of:[{a}, {b}]"
      d := d.line (← word m) i j
    | _ => throwError "[FAIL] code:no_fact / of:{l}"
  let is (t : Target) (i : Nat) : Bool := book.sight.counts d (book.deep t) i [] == some true
  for r in rules do
    let of := things.filter fun (_, i) => is r.what.subject i
    let broken := (of.filter fun (_, i) => is r.what.says i == r.what.denied).map (·.1)
    -- That some are so is missed by all of them, or by none.
    let broken := if r.what.all || broken.size == of.size then broken else #[]
    let text := s!"norm:{r.name.getString!} / of:{of.size} / not_so:{broken.size}"
    -- Of nothing it cannot be seen that what must be so is so, nor of what is not looked at.
    let reads := book.morphismsOf (book.deep r.what.subject) ++ book.morphismsOf (book.deep r.what.says)
    if (of.isEmpty || reads.any unseen.contains) && r.what.norm then
      let text := s!"norm:{r.name.getString!} / of:{of.size} / not_so:0"
      logInfo m!"[OPEN] {text} / code:nothing_seen"
      continue
    let which := s!" / such_as:[{", ".intercalate (broken.extract 0 60).toList}]"
    if broken.isEmpty then logInfo m!"[OK] {text}" else if r.what.norm then logInfo m!"[OPEN] {text}{which}" else logError m!"[FAIL] {text}{which}"

end Cscl
