import Evidence.Model
import Text.Source
import Meaning.Statement

/-! A domain: a directory, with its sources in the order in which they are read, and what came of those that were read. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- Where it is told what may stand where. Reading starts here, so this is known beforehand; what is read tells the names
of all directories, its own too, and that has to be this one. -/
def layoutAt : System.FilePath := ".." / "domain" / "backend" / "requirement" / "layout"

/-- The directories, by what they show: an object of the layout has one of its name, and a species stands in that of its genus. So a directory is called
as what stands in it is defined, and has another name when that has. The suites stand where the cases are, or those of one's own at the top. -/
def layoutWays : IO (List (String × String)) := do
  let mut found : List (String × String) := []
  for l in (← IO.FS.readFile (layoutAt / "layout.cscl")).splitOn "\n" do
    let [names, what] := l.splitOn " = " | continue
    let names := (names.splitOn ",").map fun (n : String) => n.trimAscii.toString
    if what.trimAscii.toString == "object" then found := names.map (fun n => (n, if n == "suite" then "" else n)) ++ found
    else if what.endsWith "}" && (what.splitOn " : ").length == 1 then
      if let some (_, above) := found.find? (·.1 == (what.splitOn " {").headD "") then
        found := names.map (fun n => (n, if above.isEmpty then n else s!"{above}/{n}")) ++ found
  return found

/-- The directory of what a word of the layout stands for. -/
def wayTo (word : String) : IO String := do
  match (← layoutWays).find? (·.1 == word) with
  | some (_, way) => return way
  | none => throw <| .userError s!"[FAIL] file:layout.cscl / code:no_word / wanted:{word}"

/-- What a directory stands in, if its way from there is this one. -/
def beneath (dir : System.FilePath) (way : String) : Option System.FilePath := (way.splitOn "/").reverse.foldlM (init := dir) fun p step =>
  if p.fileName == some step then some (p.parent.getD ".") else none

/-- One domain: its name, and its files in the order in which they are read. By where these stand: the library that supplies it, by where that comes from and
its name; whether it describes the language itself; and whether it settles what one file is made of, which program and which interpretation of each domain. -/
structure Domain where
  name : String
  files : Array (String × String)
  library : Option String
  inner : Bool
  settling : Bool
  /-- The interpretations beside it that define it as a species of what they interpret. -/
  classified : Array String := #[]

/-- What a directory below one of this way stands in, and its own way from there: a library may stand in that of its genus, however deep. -/
def belowWay (dir : System.FilePath) (way : String) : Option (System.FilePath × List String) :=
  let rec up : Nat → System.FilePath → List String → Option (System.FilePath × List String)
    | 0, _, _ => none
    | fuel + 1, p, steps => match beneath p way with
      | some root => some (root, steps)
      | none => match p.fileName, p.parent with
        | some n, some q => up fuel q (n :: steps)
        | _, _ => none
  up dir.components.length dir []

/-- What a place is called: `domain`, or where a library comes from, those it stands in, and its name. -/
def placeName (p : System.FilePath) : IO String := do
  return match belowWay p (← wayTo "library") with
    | some (_, a :: b :: more) => "/".intercalate (a :: b :: more)
    | _ => p.fileName.getD ""

/-- The interpretations that stand beside a domain and define a word of its name by a genus of the domain they interpret: `os_linux` has
`linux = os.os { … }`. Seen from the files, as not all of them are read for each domain. -/
def classifiedIn (library : System.FilePath) (name : String) : IO (Array String) := do
  let there := (← library.readDir).qsort fun a b => a.fileName < b.fileName
  there.filterMapM fun d => do
    let some genus := d.fileName.dropSuffix? s!"_{name}" | return none
    if !(← d.path.isDir) then return none
    let sources := (← d.path.readDir).filter (·.path.extension == some "cscl")
    let tells (l : String) : Bool := match l.splitOn " = " with
      | [names, what] => (names.splitOn ",").any (·.trimAscii.toString == name) && what.startsWith s!"{genus}." && !what.contains ':'
      | _ => false
    return if ← sources.anyM fun f => return ((← IO.FS.readFile f.path).splitOn "\n").any tells then some d.fileName else none

/-- The domain in a directory, of which these are the files. -/
def Domain.at' (dir : System.FilePath) (files : Array (String × String)) : IO Domain := do
  let near := dir.parent.getD "."
  let supplied := match belowWay near (← wayTo "library") with | some (_, a :: b :: more) => some ("/".intercalate (a :: b :: more)) | _ => none
  let name := dir.fileName.getD ""
  return { name, files, library := supplied, classified := ← if supplied.isSome then classifiedIn near name else pure #[],
           inner := (belowWay near (← wayTo "backend")).isSome, settling := (beneath near (← wayTo "configuration")).isSome }

/-- A library and those that stand in it. A directory with sources is a domain; one that has only directories is a library. -/
partial def shelves (library : System.FilePath) : IO (Array System.FilePath) := do
  let there := (← library.readDir).qsort fun a b => a.fileName < b.fileName
  let mut found := #[library]
  for f in there do if ← f.path.isDir then
    let inside ← f.path.readDir
    if !inside.isEmpty && (← inside.allM fun g => g.path.isDir) then found := found ++ (← shelves f.path)
  return found

/-- The domains that a library supplies by itself, without those of the libraries that stand in it. -/
def suppliedBy (library : System.FilePath) : IO (Array System.FilePath) := do
  let inner ← shelves library
  return ((← library.readDir).map (·.path) |>.filter (!inner.contains ·)).qsort fun a b => a.toString < b.toString

/-- The libraries that come from one place, each before those that stand in it. -/
def librariesFrom (source : System.FilePath) : IO (Array System.FilePath) := do
  let there ← ((← source.readDir).map (·.path)).filterM (·.isDir)
  return (← (there.qsort fun a b => a.toString < b.toString).mapM shelves).flatten

/-- The libraries of all places that they come from. -/
def librariesIn (library : System.FilePath) : IO (Array System.FilePath) := do
  let there ← ((← library.readDir).map (·.path)).filterM (·.isDir)
  return (← (there.qsort fun a b => a.toString < b.toString).mapM librariesFrom).flatten

/-- Where the domains stand that one may rest on, and what is above them all. `domain` has those of one's own, and `library` those of
each library, by where it comes from and its name; one species of domain describes the language itself; `configuration` has one for each file that is made, on
which nothing rests; the words are those of `layout.cscl`. What stands in none has beside it all there is. -/
def placesOf (domain : System.FilePath) : IO (System.FilePath × Array System.FilePath) := do
  let near := domain.parent.getD "."
  let library ← wayTo "library"
  let own ← ["domain", "requirement", "description", "configuration"].mapM wayTo
  let supplied := belowWay near library
  if supplied.any (·.2.length == 1) then throw <| .userError s!"[FAIL] place:{domain} / code:not_in_a_library / wanted:{library}/source/library/domain"
  let some root := (own.findSome? (beneath near)).orElse fun _ => supplied.map (·.1) | return (near, #[near])
  let within (p : System.FilePath) : IO (Array System.FilePath) := do
    if ← p.isDir then (← p.readDir).map (·.path) |>.filterM (·.isDir) else return #[]
  let there := (← (← within (root / library)).mapM librariesFrom).flatten.qsort fun a b => a.toString < b.toString
  return (root, ← ((own.map fun (w : String) => root / w).toArray ++ there).filterM fun p => p.isDir)

/-- The places among these in which a domain of this name stands. A library in another one is none. -/
def standing (places : Array System.FilePath) (name : String) : IO (Array System.FilePath) :=
  places.filterM fun p => return !places.contains (p / name) && (← (p / name).isDir)

/-- The domains that were read into this environment, or into one it goes on from: the name, what was in the files, and what came of them. -/
initialize kept : SimplePersistentEnvExtension (String × UInt64 × Source) (Array (String × UInt64 × Source)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }
/-- The cases that were built for them. What was seen to hold in a case is not looked at again. -/
initialize modelsKept : SimplePersistentEnvExtension (String × PartialModel × List Record) (Array (String × PartialModel × List Record)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }

/-- What is said of how sources are laid out, read before any domain: it has words of its own. -/
initialize laidDownFor : SimplePersistentEnvExtension (Book × Array Record) (Array (Book × Array Record)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }

end Cscl
