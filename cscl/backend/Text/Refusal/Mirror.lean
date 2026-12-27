import Evidence.Reason.Swapper
import Evidence.Reason.Category

/-! Finds words that nothing but their names tells apart.

What is declared outside is a category given by its objects, its morphisms with their ends, and the claims about them. If it can be carried onto
itself with some names moved, nothing but the names tells the moved ones apart. A defined word is short for what it is defined by, so giving more
definitions tells nothing apart. That an object is told by its morphisms, and by nothing else, is proved in `Evidence.Reason.Category`; that the search
misses no such way, in `Evidence.Reason.Swapper`. What is given to it is written out as `Evidence.Trait.Digester` has it, where that this
is what a word stands for is proved (`Whole.of_right`). -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- An automorphism that moves some name: each name with the one it is carried to. -/
def automorphism : CommandElabM (Option (Array (Name × Name))) := do
  let env ← getEnv
  let ns := (declared.getState env).toList
  let b : Book := entries.getState env
  let out := Target.filled (Digests.known (digests.getState env))
  let ends := b.all.toList.filterMap fun e => if ns.contains e.name then e.ends.map (e.name, ·) else none
  let told := (ends.map fun (f, x, y) => Told.ends f (out (.word x)) (out (.word y))) ++
    (records.getState env).toList.map fun r => .claim (.said r.what.norm r.what.all r.what.denied (out r.what.subject) (out r.what.says))
  return (swapped ns (fun n => ends.any (·.1 == n)) told).map fun p => (p.filter fun (a, b) => a != b).toArray

end Cscl
