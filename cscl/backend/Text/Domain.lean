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

/-- Where the domains stand that one may rest on, and what is above them all. `domain` has those of one's own, and `library` a directory for each
library, with those it supplies; `domain/backend` has those that describe the language itself; the words are those of `layout.cscl`. What stands in neither has beside it all there is. -/
def placesOf (domain : System.FilePath) : IO (System.FilePath × Array System.FilePath) := do
  let near := domain.parent.getD "."
  let up := near.parent.getD "."
  let root := if near.fileName == some "domain" then some up else if up.fileName == some "library" then some (up.parent.getD ".")
    else if near.fileName == some "backend" && up.fileName == some "domain" then some (up.parent.getD ".") else none
  let some root := root | return (near, #[near])
  let libraries := root / "library"
  let there ← if ← libraries.isDir then (·.map (·.path)) <$> libraries.readDir else pure #[]
  let there := there.qsort fun a b => a.toString < b.toString
  return (root, ← (#[root / "domain", root / "domain" / "backend"] ++ there).filterM fun p => p.isDir)

/-- The places among these in which a domain of this name stands. -/
def standing (places : Array System.FilePath) (name : String) : IO (Array System.FilePath) :=
  places.filterM fun p => (p / name).isDir

/-- The library that supplies a domain, by where its files stand. -/
def Domain.library (d : Domain) : Option String := do
  let near ← (← (← d.files[0]?).1 |> System.FilePath.mk |>.parent).parent
  if (← near.parent).fileName == some "library" then near.fileName else none

/-- The domains that were read into this environment, or into one it goes on from: the name, what was in the files, and what came of them. -/
initialize kept : SimplePersistentEnvExtension (String × UInt64 × Source) (Array (String × UInt64 × Source)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }
/-- The cases that were drawn for them. What was seen to hold in a case is not looked at again. -/
initialize drawnFor : SimplePersistentEnvExtension (String × Drawing × List Record) (Array (String × Drawing × List Record)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }

/-- What is said of how sources are laid out, read before any domain: it has words of its own. -/
initialize laidDownFor : SimplePersistentEnvExtension (Book × Array Record) (Array (Book × Array Record)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }

/-- Does it describe the language itself, by where its files stand? -/
def Domain.inner (d : Domain) : Bool :=
  let near := (d.files[0]?).bind fun f => (System.FilePath.mk f.1).parent.bind (·.parent)
  near.any fun n => n.fileName == some "backend" && (n.parent.bind (·.fileName)) == some "domain"

end Cscl
