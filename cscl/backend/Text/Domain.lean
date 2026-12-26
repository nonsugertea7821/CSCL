import Evidence.Model
import Text.Source
import Meaning.Statement

/-! A domain: a directory, with its sources in the order in which they are read, and what came of those that were read. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- Where it is told what may stand where. -/
def layoutAt : System.FilePath := ".." / "domain" / "backend" / "layout"

/-- One domain: its name, and its files in the order in which they are read. -/
structure Domain where
  name : String
  files : Array (String × String)

/-- Where the domains stand that one may rest on, and what is above them all. `domain` has those of one's own, and `library` those of
each library, by where it comes from and its name: `library/standard/number/number`; `domain/backend` has those that describe the language itself; `configuration` has one for each file
that is made, on which nothing rests; the words are those of `layout.cscl`. What stands in neither has beside it all there is. -/
def placesOf (domain : System.FilePath) : IO (System.FilePath × Array System.FilePath) := do
  let near := domain.parent.getD "."
  let up := near.parent.getD "."
  let over := up.parent.getD "."
  if up.fileName == some "library" then throw <| .userError s!"[FAIL] place:{domain} / code:not_in_a_library / wanted:library/source/library/domain"
  let root := if near.fileName == some "domain" || near.fileName == some "configuration" then some up else if over.fileName == some "library" then some (over.parent.getD ".")
    else if near.fileName == some "backend" && up.fileName == some "domain" then some (up.parent.getD ".") else none
  let some root := root | return (near, #[near])
  let libraries := root / "library"
  let within (p : System.FilePath) : IO (Array System.FilePath) := do
    if ← p.isDir then (← p.readDir).map (·.path) |>.filterM (·.isDir) else return #[]
  let there := (← (← within libraries).mapM within).flatten.qsort fun a b => a.toString < b.toString
  return (root, ← (#[root / "domain", root / "domain" / "backend", root / "configuration"] ++ there).filterM fun p => p.isDir)

/-- What a place is called: `domain`, or where a library comes from and its name. -/
def placeName (p : System.FilePath) : String :=
  let (name, source) := (p.fileName.getD "", p.parent.getD ".")
  if (source.parent.bind (·.fileName)) == some "library" then s!"{source.fileName.getD ""}/{name}" else name

/-- The places among these in which a domain of this name stands. -/
def standing (places : Array System.FilePath) (name : String) : IO (Array System.FilePath) :=
  places.filterM fun p => (p / name).isDir

/-- The library that supplies a domain, by where its files stand: where it comes from, and its name. -/
def Domain.library (d : Domain) : Option String := do
  let near ← (← (← d.files[0]?).1 |> System.FilePath.mk |>.parent).parent
  let source ← near.parent
  guard ((← source.parent).fileName == some "library")
  return s!"{← source.fileName}/{← near.fileName}"

/-- The domains that were read into this environment, or into one it goes on from: the name, what was in the files, and what came of them. -/
initialize kept : SimplePersistentEnvExtension (String × UInt64 × Source) (Array (String × UInt64 × Source)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }
/-- The cases that were built for them. What was seen to hold in a case is not looked at again. -/
initialize modelsKept : SimplePersistentEnvExtension (String × PartialModel × List Record) (Array (String × PartialModel × List Record)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }

/-- What is said of how sources are laid out, read before any domain: it has words of its own. -/
initialize laidDownFor : SimplePersistentEnvExtension (Book × Array Record) (Array (Book × Array Record)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }

/-- What the directory of a domain stands in. -/
def Domain.near (d : Domain) : Option System.FilePath := (d.files[0]?).bind fun f => (System.FilePath.mk f.1).parent.bind (·.parent)

/-- Does it describe the language itself, by where its files stand? -/
def Domain.inner (d : Domain) : Bool :=
  d.near.any fun n => n.fileName == some "backend" && (n.parent.bind (·.fileName)) == some "domain"

/-- Does it settle what one file is made of, by where its files stand: which program, and which interpretation of each domain? -/
def Domain.settling (d : Domain) : Bool := d.near.any (·.fileName == some "configuration")

end Cscl
