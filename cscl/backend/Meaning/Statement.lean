import Meaning.Concept

/-! A statement: that all or some of one concept are of another. The two moods are kept apart: what holds, and what is to hold. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- `all`: every or some; `denied`: "not"; `norm`: "must be", what is to hold, against "is", what holds.
The two are kept apart: a rule that is broken is no contradiction, and nothing follows about the one from the other. -/
structure Statement where
  norm : Bool
  all : Bool
  denied : Bool
  subject : Target
  says : Target
  deriving Inhabited

/-- A statement laid down under a name. -/
structure Record where
  name : Name
  what : Statement
  deriving Inhabited

initialize records : SimplePersistentEnvExtension Record (Array Record) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }

/-- Those of them that were seen to follow from others. -/
initialize following : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }

/-- Sentences spoken of, each with the word that does. -/
initialize spoken : SimplePersistentEnvExtension (Name × Statement) (Array (Name × Statement)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }

end Cscl
