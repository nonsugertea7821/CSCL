import Roles

/-! Narrower concepts and contradiction, for every alphabet of steps. Both are found from the content alone,
and both are sound: a narrower concept has fewer instances, a contradictory one has none.
Neither is complete: a concept can lack instances without a contradiction of this form (`missed`). -/

set_option autoImplicit false

namespace Cscl.Roles.Term

variable {S : Type}

/-- `Under c d`: `c` says at least what `d` says. An affirmed target may be narrower, a denied one wider. -/
inductive Under : Term S → Term S → Prop where
  | top (c) : Under c top
  | yes {c g s t t'} : Under c g → ⟨s, t', true⟩ ∈ c.diffs → Under t' t → Under c (narrow g s t true)
  | no {c g s t t'} : Under c g → ⟨s, t', false⟩ ∈ c.diffs → Under t t' → Under c (narrow g s t false)

/-- Something affirmed falls under something denied, here or inside an affirmed target. -/
inductive Contra : Term S → Prop where
  | clash {c s t u} : ⟨s, t, true⟩ ∈ c.diffs → ⟨s, u, false⟩ ∈ c.diffs → Under t u → Contra c
  | deep {c s t} : ⟨s, t, true⟩ ∈ c.diffs → Contra t → Contra c

theorem under_holds {c d : Term S} (h : Under c d) (M : Model S) : ∀ x, c.Holds M x → d.Holds M x := by
  induction h with
  | top c => intro x _; trivial
  | yes _ m _ ihg iht =>
    intro x hx
    obtain ⟨y, hy, ht⟩ : ∃ y, _ := (holds_iff M _ x).1 hx _ m
    exact ⟨ihg x hx, y, hy, iht y ht⟩
  | no _ m _ ihg iht =>
    intro x hx
    have n : ¬ ∃ y, _ := (holds_iff M _ x).1 hx _ m
    exact ⟨ihg x hx, fun ⟨y, hy, ht⟩ => n ⟨y, hy, iht y ht⟩⟩

theorem contra_empty {c : Term S} (h : Contra c) (M : Model S) : ∀ x, ¬ c.Holds M x := by
  induction h with
  | clash ha hd hu =>
    intro x hx
    obtain ⟨y, hy, ht⟩ : ∃ y, _ := (holds_iff M _ x).1 hx _ ha
    exact ((holds_iff M _ x).1 hx _ hd : ¬ ∃ y, _) ⟨y, hy, under_holds hu M y ht⟩
  | deep ha _ ih =>
    intro x hx
    obtain ⟨y, _, ht⟩ : ∃ y, _ := (holds_iff M _ x).1 hx _ ha
    exact ih y ht

/-! ## Deciding both -/

theorem size_diffs {c : Term S} {x : Diff S (Term S)} (h : x ∈ c.diffs) : sizeOf x.target < sizeOf c := by
  induction c with
  | top => simp [diffs] at h
  | narrow g s t a ih _ =>
    simp only [diffs, List.mem_cons] at h
    rcases h with rfl | h
    · simp only [narrow.sizeOf_spec]; omega
    · have := ih h; simp only [narrow.sizeOf_spec]; omega

variable [DecidableEq S]

def under : Term S → Term S → Bool
  | _, top => true
  | c, narrow g s t a => under c g && c.diffs.attach.any fun x =>
      have := size_diffs x.property
      decide (x.val.step = s) && decide (x.val.affirm = a) &&
        (if a then under x.val.target t else under t x.val.target)
termination_by c d => sizeOf c + sizeOf d
decreasing_by all_goals (simp only [narrow.sizeOf_spec]; omega)

theorem under_iff (n : Nat) : ∀ c d : Term S, sizeOf c + sizeOf d < n → (under c d = true ↔ Under c d) := by
  induction n with
  | zero => intro c d h; omega
  | succ n ih =>
    intro c d h
    cases d with
    | top => rw [under]; exact ⟨fun _ => .top c, fun _ => rfl⟩
    | narrow g s t a =>
      simp only [narrow.sizeOf_spec] at h
      have hg := ih c g (by omega)
      have hx : ∀ x ∈ c.diffs, (under x.target t = true ↔ Under x.target t) ∧
          (under t x.target = true ↔ Under t x.target) := fun x m => by
        have := size_diffs m
        exact ⟨ih _ _ (by omega), ih _ _ (by omega)⟩
      rw [under, Bool.and_eq_true, hg, List.any_eq_true]
      constructor
      · rintro ⟨h1, ⟨⟨s', t', a'⟩, m⟩, _, h2⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        obtain ⟨⟨rfl, rfl⟩, h3⟩ := h2
        cases a' with
        | true => exact .yes h1 m ((hx _ m).1.1 h3)
        | false => exact .no h1 m ((hx _ m).2.1 (by simpa using h3))
      · intro h
        cases h with
        | yes h1 m h2 => exact ⟨h1, ⟨_, m⟩, List.mem_attach _ _, by simpa using (hx _ m).1.2 h2⟩
        | no h1 m h2 => exact ⟨h1, ⟨_, m⟩, List.mem_attach _ _, by simpa using (hx _ m).2.2 h2⟩

instance (c d : Term S) : Decidable (Under c d) := decidable_of_iff _ (under_iff _ c d (Nat.lt_succ_self _))

def contra (c : Term S) : Bool :=
  c.diffs.attach.any fun x =>
    have := size_diffs x.property
    x.val.affirm && (contra x.val.target ||
      c.diffs.any fun y => !y.affirm && decide (y.step = x.val.step) && decide (Under x.val.target y.target))
termination_by sizeOf c

theorem contra_iff (n : Nat) : ∀ c : Term S, sizeOf c < n → (contra c = true ↔ Contra c) := by
  induction n with
  | zero => intro c h; omega
  | succ n ih =>
    intro c h
    rw [contra, List.any_eq_true]
    constructor
    · rintro ⟨⟨⟨s, t, a⟩, m⟩, _, h1⟩
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at h1
      obtain ⟨rfl, h2 | ⟨⟨s', u, b⟩, m', ⟨hb, hs⟩, hu⟩⟩ := h1
      · have := size_diffs m
        exact .deep m ((ih t (by simp only at this; omega)).1 h2)
      · simp only at hs hb hu
        subst hs
        cases b with
        | true => simp at hb
        | false => exact .clash m m' hu
    · intro h1
      cases h1 with
      | clash m m' hu =>
        refine ⟨⟨_, m⟩, List.mem_attach _ _, ?_⟩
        simp only [Bool.true_and, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨_, m', by simpa using hu⟩
      | deep m hc =>
        have := size_diffs m
        refine ⟨⟨_, m⟩, List.mem_attach _ _, ?_⟩
        simp only [Bool.true_and, Bool.or_eq_true]
        exact .inl ((ih _ (by simp only at this; omega)).2 hc)

instance (c : Term S) : Decidable (Contra c) := decidable_of_iff _ (contra_iff _ c (Nat.lt_succ_self _))

/-! ## What it does not find -/

/-- Has an `s`, yet none with an `s` and none without. -/
def gap (s : S) : Term S :=
  ((top.narrow s top true).narrow s (top.narrow s top true) false).narrow s (top.narrow s top false) false

/-- `gap` has no instance, and no contradiction of the form above. -/
theorem missed : ¬ Contra (gap ()) ∧ ∀ (M : Model Unit) x, ¬ (gap ()).Holds M x := by
  refine ⟨by decide +kernel, ?_⟩
  rintro M x ⟨⟨⟨_, y, hy, _⟩, h1⟩, h2⟩
  by_cases h : ∃ z, M.step () y z ∧ True
  · exact h1 ⟨y, hy, trivial, h⟩
  · exact h2 ⟨y, hy, trivial, h⟩

end Cscl.Roles.Term
