import Word

/-! A trial of a notation of our own on top of Lean: genus and differentiae, and nothing else.
It is only read as a definition with `@[word]`, so the demand of uniqueness applies. -/

set_option autoImplicit false

namespace Cscl

syntax differentia := (&"not ")? ident ppSpace ident
syntax (name := conceptDef) "concept " ident " is " ident (" with " differentia,+)? : command

open Lean in
macro_rules (kind := conceptDef)
  | `(concept $n:ident is $g:ident) => `(@[word] def $n := fun x => $g x)
  | `(concept $n:ident is $g:ident with $ds,*) => do
    let mut body ← `($g x)
    for d in ds.getElems do
      body ← match d with
        | `(differentia| not $r:ident $t:ident) => `($body ∧ ¬ ∃ y, $r x y ∧ $t y)
        | `(differentia| $r:ident $t:ident) => `($body ∧ ∃ y, $r x y ∧ $t y)
        | _ => Macro.throwUnsupported
    `(@[word] def $n := fun x => $body)

end Cscl
