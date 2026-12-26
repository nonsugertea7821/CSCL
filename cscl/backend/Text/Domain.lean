import Evidence.Model
import Text.Source
import Meaning.Statement

/-! A domain: a directory, with its sources in the order in which they are read, and what came of those that were read. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- One domain: its name, and its files in the order in which they are read. -/
structure Domain where
  name : String
  files : Array (String × String)

/-- The domains that were read into this environment, or into one it goes on from: the name, what was in the files, and what came of them. -/
initialize kept : SimplePersistentEnvExtension (String × UInt64 × Source) (Array (String × UInt64 × Source)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }
/-- The cases that were drawn for them. What was seen to hold in a case is not looked at again. -/
initialize drawnFor : SimplePersistentEnvExtension (String × Drawing × List Record) (Array (String × Drawing × List Record)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }

/-- What is said of how sources are laid out, read before any domain: it has words of its own. -/
initialize laidDownFor : SimplePersistentEnvExtension (Book × Array Record) (Array (Book × Array Record)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }

end Cscl
