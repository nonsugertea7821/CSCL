import Order
import Transition

/-! Anchors: every relation a differentia may use is tied to something seen in Lean.
The things are the concepts of CSCL themselves, and the moments and moves of a run.
So a relation is no mark: what it relates is found by looking, and its laws are theorems. -/

set_option autoImplicit false

namespace Cscl.Anchor

open Roles.Term

/-- The relations. `genus` and `target` are the fields of `narrow`. -/
inductive Seen where
  | genus | above | refer | part | depend | after | involve
  | target (s : Seen) (affirm : Bool)
  | back (s : Seen)
  deriving DecidableEq

abbrev Concept := Roles.Term Seen

def Seen.num : Seen → Nat
  | .genus => 0 | .above => 1 | .refer => 2 | .part => 3 | .depend => 4 | .after => 5 | .involve => 6
  | .target s true => 7 + 3 * s.num
  | .target s false => 8 + 3 * s.num
  | .back s => 9 + 3 * s.num

/-- So the uniqueness of contents holds for these relations too. -/
instance : Roles.Alphabet Seen where
  num := Seen.num
  inj := by
    intro a
    induction a with
    | target s v ih =>
      intro b h
      cases b with
      | target t w => cases v <;> cases w <;> simp only [Seen.num] at h <;> first | omega | rw [ih (b := t) (by omega)]
      | _ => cases v <;> simp only [Seen.num] at h <;> omega
    | back s ih =>
      intro b h
      cases b with
      | target t w => cases w <;> simp only [Seen.num] at h <;> omega
      | back t => simp only [Seen.num] at h; rw [ih (b := t) (by omega)]
      | _ => simp only [Seen.num] at h; omega
    | _ =>
      intro b h
      cases b with
      | target t w => cases w <;> simp only [Seen.num] at h <;> omega
      | _ => first | rfl | (simp only [Seen.num] at h; omega)

inductive Thing where
  | concept (c : Concept)
  | moment (n : Nat)
  | move (n : Nat)

/-- The rule of each move. -/
abbrev Run := Nat → Transition.Rule Concept

/-- `d` is a genus of `c`, at any distance. -/
def Above : Concept → Concept → Prop
  | .top, _ => False
  | .narrow g _ _ _, d => d = g ∨ Above g d

/-- `d` occurs in `c`. -/
def Part (d : Concept) : Concept → Prop
  | .top => d = .top
  | .narrow g s t a => d = .narrow g s t a ∨ Part d g ∨ Part d t

def Has (M : Roles.Model Seen) (c : Concept) : Prop := ∃ x, c.Holds M x

/-- Wherever something falls under `c`, something falls under `d`. -/
def Depend (c d : Concept) : Prop := ∀ M : Roles.Model Seen, Has M c → Has M d

def rel (R : Run) : Seen → Thing → Thing → Prop
  | .genus, x, y => ∃ g s t a, x = .concept (narrow g s t a) ∧ y = .concept g
  | .target s a, x, y => ∃ g t, x = .concept (narrow g s t a) ∧ y = .concept t
  | .refer, x, y => ∃ g s t a, x = .concept (narrow g s t a) ∧ y = .concept t
  | .above, x, y => ∃ c d, x = .concept c ∧ y = .concept d ∧ Above c d
  | .part, x, y => ∃ c d, x = .concept c ∧ y = .concept d ∧ Part c d
  | .depend, x, y => ∃ c d, x = .concept c ∧ y = .concept d ∧ Depend c d
  | .after, x, y => ∃ m n, x = .moment m ∧ y = .moment n ∧ n < m
  | .involve, x, y => ∃ n c, x = .move n ∧ y = .concept c ∧ ((R n).pre c ∨ (R n).pos c ∨ (R n).neg c)
  | .back s, x, y => rel R s y x

abbrev model (R : Run) : Roles.Model Seen := ⟨Thing, rel R⟩

/-- The concept `c` of CSCL is the predicate `P` of Lean. -/
def Anchored (R : Run) (c : Concept) (P : Thing → Prop) : Prop := ∀ x, c.Holds (model R) x ↔ P x

/-! ## The laws of the base relations, now theorems -/

theorem above_size {c d : Concept} (h : Above c d) : sizeOf d < sizeOf c := by
  induction c with
  | top => exact h.elim
  | narrow g s t a ih _ =>
    simp only [narrow.sizeOf_spec]
    rcases h with rfl | h
    · omega
    · have := ih h; omega

theorem above_asymmetric {c d : Concept} (h : Above c d) : ¬ Above d c := fun k => by
  have := above_size h; have := above_size k; omega

theorem above_transitive {c d e : Concept} (h : Above c d) (k : Above d e) : Above c e := by
  induction c with
  | top => exact h.elim
  | narrow g s t a ih _ =>
    rcases h with rfl | h
    · exact .inr k
    · exact .inr (ih h)

theorem part_size {c d : Concept} (h : Part d c) : d = c ∨ sizeOf d < sizeOf c := by
  induction c with
  | top => exact .inl h
  | narrow g s t a ihg iht =>
    simp only [narrow.sizeOf_spec]
    rcases h with h | h | h
    · exact .inl h
    · right; rcases ihg h with rfl | h <;> omega
    · right; rcases iht h with rfl | h <;> omega

theorem part_antisymmetric {c d : Concept} (h : Part c d) (k : Part d c) : c = d := by
  rcases part_size h with h | h
  · exact h
  · rcases part_size k with k | k
    · exact k.symm
    · omega

theorem part_transitive {c d e : Concept} (h : Part c d) (k : Part d e) : Part c e := by
  induction e with
  | top => cases k; exact h
  | narrow g s t a ihg iht =>
    rcases k with rfl | k | k
    · exact h
    · exact .inr (.inl (ihg k))
    · exact .inr (.inr (iht k))

theorem part_refl (c : Concept) : Part c c := by cases c <;> simp [Part]

theorem after_transitive (R : Run) {x y z : Thing} : rel R .after x y → rel R .after y z → rel R .after x z := by
  rintro ⟨m, n, rfl, rfl, h⟩ ⟨m', k, h', rfl, h2⟩
  cases h'
  exact ⟨m, k, rfl, rfl, by omega⟩

theorem after_asymmetric (R : Run) {x y : Thing} : rel R .after x y → ¬ rel R .after y x := by
  rintro ⟨m, n, rfl, rfl, h⟩ ⟨m', k, h', h'', h2⟩
  cases h'; cases h''; omega

theorem depend_end_exists (M : Roles.Model Seen) {c d : Concept} (h : Has M c) (k : Depend c d) : Has M d := k M h

/-! ## What `depend` is in the structure -/

theorem depend_genus (g : Concept) (s : Seen) (t : Concept) (a : Bool) : Depend (narrow g s t a) g :=
  fun _ ⟨x, h⟩ => ⟨x, h.1⟩

theorem depend_affirmed (g : Concept) (s : Seen) (t : Concept) : Depend (narrow g s t true) t :=
  fun _ ⟨_, _, y, _, h⟩ => ⟨y, h⟩

def one : Concept := narrow top .genus top true
def two : Concept := narrow top .genus one true
def deny : Concept := narrow top .genus one false
def deep : Concept := narrow two .genus top true

/-- A world of one thing without relations. -/
def bare : Roles.Model Seen := ⟨Unit, fun _ _ _ => False⟩

theorem bare_one : ¬ Has bare one := fun ⟨_, _, _, h, _⟩ => h

/-- What is denied is a part and is not depended on: the two relations are not one seen from two ends. -/
theorem denied_part : Part one deny ∧ ¬ Depend deny one :=
  ⟨.inr (.inr (part_refl one)), fun h => bare_one (h bare ⟨(), trivial, fun ⟨_, h, _⟩ => h⟩)⟩

/-! ## The relations are different, not only their marks -/

def base : List Seen := [.genus, .above, .refer, .part, .depend, .after, .involve]

theorem base_differ (R : Run) (n : Nat) (c : Concept) (hc : (R n).pos c) :
    ∀ s ∈ base, ∀ t ∈ base, rel R s = rel R t → s = t := by
  let q := fun (x y : Thing) (s t : Seen) (h : rel R s = rel R t) => (congrFun (congrFun h x) y).to_iff
  have T : rel R .part (.concept top) (.concept top) := ⟨_, _, rfl, rfl, rfl⟩
  have U : rel R .depend (.concept top) (.concept top) := ⟨_, _, rfl, rfl, fun _ h => h⟩
  have P : rel R .part (.concept top) (.concept one) := ⟨_, _, rfl, rfl, .inr (.inl rfl)⟩
  have P' : ¬ rel R .depend (.concept top) (.concept one) := by
    rintro ⟨_, _, h, h', k⟩; cases h; cases h'; exact bare_one (k bare ⟨(), trivial⟩)
  have G : rel R .genus (.concept two) (.concept top) := ⟨_, _, _, _, rfl, rfl⟩
  have A : rel R .above (.concept two) (.concept top) := ⟨_, _, rfl, rfl, .inl rfl⟩
  have F : ¬ rel R .refer (.concept two) (.concept top) := by
    rintro ⟨_, _, _, _, h, h'⟩; cases h; cases h'
  have E : rel R .refer (.concept two) (.concept one) := ⟨_, _, _, _, rfl, rfl⟩
  have A2 : rel R .above (.concept deep) (.concept top) := ⟨_, _, rfl, rfl, .inr (.inl rfl)⟩
  have G2 : ¬ rel R .genus (.concept deep) (.concept top) := by
    rintro ⟨_, _, _, _, h, h'⟩; cases h; cases h'
  have M : rel R .after (.moment 1) (.moment 0) := ⟨_, _, rfl, rfl, by omega⟩
  have I : rel R .involve (.move n) (.concept c) := ⟨_, _, rfl, rfl, .inr (.inl hc)⟩
  have nT : ∀ s ∈ [Seen.genus, .above, .refer, .after, .involve], ¬ rel R s (.concept top) (.concept top) := by
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp [rel, Above]
  have nM : ∀ s ∈ base, s ≠ .after → ¬ rel R s (.moment 1) (.moment 0) := by
    intro s hs
    simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [rel]
  have nI : ∀ s ∈ base, s ≠ .involve → ¬ rel R s (.move n) (.concept c) := by
    intro s hs
    simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [rel]
  intro s hs t ht h
  by_cases ne : s = t
  · exact ne
  exfalso
  have hm := q (.moment 1) (.moment 0) s t h
  have hi := q (.move n) (.concept c) s t h
  have htt := q (.concept top) (.concept top) s t h
  by_cases e1 : s = .after
  · subst e1; exact nM t ht (Ne.symm ne) (hm.1 M)
  by_cases e2 : t = .after
  · subst e2; exact nM s hs ne (hm.2 M)
  by_cases e3 : s = .involve
  · subst e3; exact nI t ht (Ne.symm ne) (hi.1 I)
  by_cases e4 : t = .involve
  · subst e4; exact nI s hs ne (hi.2 I)
  have h1 := q (.concept top) (.concept one) s t h
  have h2 := q (.concept two) (.concept top) s t h
  have h3 := q (.concept deep) (.concept top) s t h
  simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hs ht
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
    | exact ne rfl
    | exact e1 rfl
    | exact e2 rfl
    | exact e3 rfl
    | exact e4 rfl
    | exact P' (h1.1 P)
    | exact P' (h1.2 P)
    | exact F (h2.1 G)
    | exact F (h2.2 G)
    | exact F (h2.1 A)
    | exact F (h2.2 A)
    | exact G2 (h3.1 A2)
    | exact G2 (h3.2 A2)
    | exact nT _ (by simp) (htt.1 T)
    | exact nT _ (by simp) (htt.2 T)
    | exact nT _ (by simp) (htt.1 U)
    | exact nT _ (by simp) (htt.2 U)

/-! ## Concepts of CSCL that are things of Lean -/

/-- "a concept": it has a part. -/
def isConcept : Concept := narrow top .part top true
/-- "a moment": something is after it. -/
def isMoment : Concept := narrow top (.back .after) top true
/-- "a move": neither. -/
def isMove : Concept := narrow (narrow top .part top false) (.back .after) top false

theorem concept_anchor (R : Run) : Anchored R isConcept fun x => ∃ c, x = .concept c := by
  intro x
  constructor
  · rintro ⟨_, _, ⟨c, _, rfl, _⟩, _⟩; exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩; exact ⟨trivial, _, ⟨c, c, rfl, rfl, part_refl c⟩, trivial⟩

theorem moment_anchor (R : Run) : Anchored R isMoment fun x => ∃ n, x = .moment n := by
  intro x
  constructor
  · rintro ⟨_, _, ⟨_, n, _, rfl, _⟩, _⟩; exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩; exact ⟨trivial, .moment (n + 1), ⟨n + 1, n, rfl, rfl, by omega⟩, trivial⟩

theorem move_anchor (R : Run) : Anchored R isMove fun x => ∃ n, x = .move n := by
  intro x
  constructor
  · rintro ⟨⟨_, h⟩, k⟩
    cases x with
    | concept c => exact (h ((concept_anchor R _).2 ⟨c, rfl⟩).2).elim
    | moment n => exact (k ((moment_anchor R _).2 ⟨n, rfl⟩).2).elim
    | move n => exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    refine ⟨⟨trivial, ?_⟩, ?_⟩
    · rintro ⟨_, ⟨_, _, h, _⟩, _⟩; cases h
    · rintro ⟨_, ⟨_, _, _, h, _⟩, _⟩; cases h

/-- The concept whose only instance is `c`, read off the way `c` is built. -/
def pin : Concept → Concept
  | .top => narrow isConcept .genus top false
  | .narrow g s t a => narrow (narrow top .genus (pin g) true) (.target s a) (pin t) true

/-- Every concept is told apart from all things by genus and differentiae alone: no individual is needed. -/
theorem pin_anchor (R : Run) (c : Concept) : Anchored R (pin c) (· = .concept c) := by
  induction c with
  | top =>
    intro x
    constructor
    · rintro ⟨h, k⟩
      obtain ⟨c, rfl⟩ := (concept_anchor R x).1 h
      cases c with
      | top => rfl
      | narrow g s t a => exact (k ⟨.concept g, ⟨g, s, t, a, rfl, rfl⟩, trivial⟩).elim
    · rintro rfl
      exact ⟨(concept_anchor R _).2 ⟨_, rfl⟩, fun ⟨_, ⟨_, _, _, _, h, _⟩, _⟩ => by cases h⟩
  | narrow g s t a ihg iht =>
    intro x
    constructor
    · rintro ⟨⟨_, y, ⟨g', s', t', a', rfl, rfl⟩, hy⟩, z, ⟨g'', t'', h, rfl⟩, hz⟩
      have h1 := (ihg _).1 hy
      have h2 := (iht _).1 hz
      cases h1; cases h2; cases h; rfl
    · rintro rfl
      exact ⟨⟨trivial, .concept g, ⟨g, s, t, a, rfl, rfl⟩, (ihg _).2 rfl⟩, .concept t, ⟨g, t, rfl, rfl⟩, (iht _).2 rfl⟩

/-- Two concepts anchored to one predicate have one meaning. -/
theorem anchor_fixes (R : Run) {c d : Concept} {P : Thing → Prop} (h : Anchored R c P) (k : Anchored R d P) :
    ∀ x, c.Holds (model R) x ↔ d.Holds (model R) x := fun x => (h x).trans (k x).symm

/-- One Lean predicate, two contents: an anchor fixes the meaning and not the content. -/
theorem anchor_not_content : ∃ c d : Concept, ¬ Same c d ∧ ∀ R, ∃ P, Anchored R c P ∧ Anchored R d P := by
  refine ⟨top, narrow top .genus (narrow isConcept .part top false) false, ?_, fun R => ⟨fun _ => True, fun _ => Iff.rfl, ?_⟩⟩
  · intro h
    obtain ⟨_, m, _⟩ := ((same_iff_sets _ _).1 h).2 _ (List.mem_cons_self ..)
    cases m
  · intro x
    refine ⟨fun _ => trivial, fun _ => ⟨trivial, ?_⟩⟩
    rintro ⟨y, _, h, k⟩
    exact k h.2

end Cscl.Anchor
