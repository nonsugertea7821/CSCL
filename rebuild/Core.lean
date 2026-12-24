/-! Draft core: a concept is the top concept or a genus narrowed by one differentia. -/

set_option autoImplicit false

namespace Cscl

inductive Concept where
  | top : Concept
  | narrow (genus rel target : Concept) (affirm : Bool) : Concept
  deriving DecidableEq

structure Differentia where
  rel : Concept
  target : Concept
  affirm : Bool
  deriving DecidableEq

namespace Concept

def differentiae : Concept → List Differentia
  | top => []
  | narrow g r t a => ⟨r, t, a⟩ :: g.differentiae

/-- `Below c d`: `c` is `d` or is derived from `d` by narrowing. -/
inductive Below : Concept → Concept → Prop where
  | refl (c) : Below c c
  | step {g d} (r t a) : Below g d → Below (narrow g r t a) d

theorem inherits {c d : Concept} (h : Below c d) : ∀ x ∈ d.differentiae, x ∈ c.differentiae := by
  induction h with
  | refl => intro x hx; exact hx
  | step r t a _ ih => intro x hx; exact List.mem_cons_of_mem _ (ih x hx)

def isBelow : Concept → Concept → Bool
  | top, d => decide (d = top)
  | narrow g r t a, d => decide (d = narrow g r t a) || isBelow g d

/-- A denial clashes with an affirmation of the same relation whose target is below the denied one. -/
def clash (x y : Differentia) : Bool :=
  !x.affirm && y.affirm && decide (x.rel = y.rel) && y.target.isBelow x.target

def consistent (c : Concept) : Bool :=
  c.differentiae.all fun x => c.differentiae.all fun y => !clash x y

/-- A consistent concept never sits below an inconsistent genus. -/
theorem consistent_above {c d : Concept} (h : Below c d) (hc : c.consistent = true) :
    d.consistent = true := by
  simp only [consistent, List.all_eq_true] at hc ⊢
  intro x hx y hy
  exact hc x (inherits h x hx) y (inherits h y hy)

/-- The shared part of two concepts: the candidate for their common upper concept. -/
def common (c d : Concept) : List Differentia :=
  c.differentiae.filter fun x => decide (x ∈ d.differentiae)

theorem common_in_both (c d : Concept) :
    ∀ x ∈ common c d, x ∈ c.differentiae ∧ x ∈ d.differentiae := by
  intro x hx
  simpa [common] using hx

/-- Same content, whatever the order of narrowing. -/
def Same (c d : Concept) : Prop :=
  (∀ x ∈ c.differentiae, x ∈ d.differentiae) ∧ (∀ x ∈ d.differentiae, x ∈ c.differentiae)

/-- Open point: the term alone is not yet an identifier, since order makes two terms. -/
theorem order_makes_two_terms :
    ∃ c d : Concept, Same c d ∧ c ≠ d := by
  refine ⟨narrow (narrow top top top true) top top false,
          narrow (narrow top top top false) top top true, ?_, by decide⟩
  constructor <;> intro x hx <;> simp [differentiae] at hx ⊢ <;> rcases hx with h | h <;> simp [h]

end Concept
end Cscl
