import Evidence.Reason.Category
import Evidence.Reason.Swapper

/-! What the proofs that "the same" rests on take for granted: the axioms of Lean, and nothing left open. -/

set_option autoImplicit false

/-- info: 'Cscl.swapped_found' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cscl.swapped_found

/-- info: 'Cscl.same_found' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cscl.same_found

/-- info: 'Cscl.Category.told_by_morphisms' does not depend on any axioms -/
#guard_msgs in #print axioms Cscl.Category.told_by_morphisms
