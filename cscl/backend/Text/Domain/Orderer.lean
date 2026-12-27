import Text.Domain
import Text.Domain.Placer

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

/-- A directory is a domain: its name is that of the domain, and its files are read in the order they need. -/
def readDomain (places : Array System.FilePath) (name : String) : CommandElabM Domain := do
  let dir ← match (← standing places name).toList with
    | [p] => pure s!"{p}/{name}"
    | l => throwError "[FAIL] domain:{name} / code:more_than_one_place / places:[{", ".intercalate (l.map placeName)}]"
  let entries ← System.FilePath.readDir dir
  let paths : Array String := ((entries.map fun e => e.path.toString).filter fun p => p.endsWith ".cscl").qsort fun a b => a < b
  if paths.isEmpty then throwError "[FAIL] domain:{name} / code:no_source"
  let names ← sign "names"
  let texts : Array (String × String) ← paths.mapM fun p => do let t ← IO.FS.readFile (System.FilePath.mk p); return (p, t)
  let told (text : String) : List String := (text.splitOn "\n").flatMap fun l => match l.splitOn names with
    | h :: _ :: _ => wordsIn h | _ => []
  let all := texts.map fun (p, t) => (p, told t, wordsIn t)
  let on := all.map fun (p, _, used) => (p, (all.filter fun (q, says, _) => q != p && says.any used.contains).toList.map (·.1))
  match inOrder "files" on.toList with
  | .ok l => return { name, files := (l.filterMap fun p => texts.find? (·.1 == p)).toArray }
  | .error m => throwError m

/-- The domains a domain needs, and itself, those that are needed first. Which these are is seen from the names it uses: nothing else says it. -/
def readDomains (places : Array System.FilePath) (name : String) : CommandElabM (Array Domain) := do
  let mut open' := [name]
  let mut found : Array (Domain × List String) := #[]
  repeat
    let n :: rest := open' | break
    open' := rest
    if found.any (·.1.name == n) then continue
    let d ← readDomain places n
    let on := (d.files.toList.flatMap fun (_, t) => (wordsIn t).filterMap fun w => match w.splitOn "." with
      | x :: y :: _ => if x.isEmpty || y.isEmpty then none else some ((x.dropWhile (· == '_')).toString) | _ => none).eraseDups.filter (· != n)
    for o in on do if (← standing places o).isEmpty then throwError "[FAIL] domain:{n} / code:no_such_domain / name:{o}"
    found := found.push (d, on)
    open' := open' ++ on
  match inOrder "domains" (found.toList.map fun (d, on) => (d.name, on)) with
  | .ok l => return (l.filterMap fun n => (found.find? (·.1.name == n)).map (·.1)).toArray
  | .error m => throwError m

def takeUpCases : CommandElabM Unit := do
  for (k, x) in modelsKept.getState (← getEnv) do
    unless (← modelsFound.get).contains k do modelsFound.modify (·.insert k x)
def layDownCases : CommandElabM Unit := do
  for (k, d, seen) in (← modelsFound.get).toArray do
    modifyEnv (modelsKept.addEntry · (k, { elements := d.elements, lines := d.lines, none' := d.none' }, seen))

def lexiconOf (d : Domain) (tongue : String) : String :=
  s!"{((System.FilePath.mk d.files[0]!.1).parent.map (·.toString)).getD "."}/{tongue}.lexicon"

/-- What is in the files of a domain, as one hash: another domain of the same name is another. -/
def contentHash (d : Domain) (tongue : String) : CommandElabM UInt64 := do
  return hash (d.name, (← IO.FS.readFile (lexiconOf d tongue)), d.files.map (·.2))

def domainsAt (path : String) : CommandElabM (Option (Array Domain)) := do
  unless ← System.FilePath.isDir path do return none
  let path := System.FilePath.mk ((path.dropEndWhile (· == '/')).toString)
  return some (← readDomains (← placesOf path).2 (path.fileName.getD ""))

/-- The domains that one needs, in the order they are read, each with a hash of all that is read up to it, and one of where its files stand. -/
elab "#domains " p:str " in " d:str : command => do
  let mut hashed : UInt64 := 7
  for x in (← withRef p (domainsAt p.getString)).getD #[] do
    hashed := hash (hashed, ← contentHash x d.getString)
    logInfo m!"[DOMAIN] {x.name} {hashed} {hash (x.files.map (·.1))}"

/-- What is in a domain is read in the space of that name. -/
def inside (space : Name) : CommandElabM Unit := modifyScope fun s => { s with currNamespace := space }

end Cscl
