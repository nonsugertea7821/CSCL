import Evidence.Reason.Swapper
import Evidence.Reason.Category
import Meaning.Concept.Unfolder

/-! Finds words that nothing but their names tells apart.

What is declared outside is a category given by its objects, its morphisms with their ends, and the claims about them. If it can be carried onto
itself with some names moved, nothing but the names tells the moved ones apart. A defined word is short for what it is defined by, so giving more
definitions tells nothing apart. That an object is told by its morphisms, and by nothing else, is proved in `Evidence.Reason.Category`; that the search
misses no such way, in `Evidence.Reason.Swapper`. Not proved is that what is written out here is what was laid down. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

mutual
/-- With every word that has a form written out, also in a sentence that is spoken of. -/
partial def Book.whole (b : Book) : Target → Target
  | .word n => let (g, ds) := b.flat (.word n); if ds.isEmpty then .word g else .con g (ds.map b.wholeDif)
  | .con g ds => let (g, ds) := b.flat (.con g ds); .con g (ds.map b.wholeDif)
  | .said n a d s t => .said n a d (b.whole s) (b.whole t)
  | t => t
partial def Book.wholeDif (b : Book) : Dif → Dif
  | .mk q r u t => .mk q r u (b.whole t)
end

/-- An automorphism that moves some name: each name with the one it is carried to. -/
def automorphism : CommandElabM (Option (Array (Name × Name))) := do
  let env ← getEnv
  let ns := (declared.getState env).toList
  let b : Book := entries.getState env
  let ends := b.toList.filterMap fun e => if ns.contains e.name then e.ends.map (e.name, ·) else none
  let told := (ends.map fun (f, x, y) => Told.ends f (b.whole (.word x)) (b.whole (.word y))) ++
    (records.getState env).toList.map fun r => .claim r.what.norm r.what.all r.what.denied (b.whole r.what.subject) (b.whole r.what.says)
  return (swapped ns (fun n => ends.any (·.1 == n)) told).map fun p => (p.filter fun (a, b) => a != b).toArray

end Cscl
