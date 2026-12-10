/-! 実験AL: 区別の差の符号・大きさと、後退の停止点（証明） -/

structure Sys2 where
  lits : Nat → List Nat
  refs : Nat → List Nat

def IsBisim2 (S : Sys2) (R : Nat → Nat → Prop) : Prop :=
  ∀ x y, R x y → S.lits x = S.lits y ∧ (S.refs x).length = (S.refs y).length ∧
    ∀ (i a b : Nat), (S.refs x)[i]? = some a → (S.refs y)[i]? = some b → R a b

def Twin2 (S : Sys2) (x y : Nat) : Prop := ∃ R, IsBisim2 S R ∧ R x y


-- 1.
theorem twin2_symm (S : Sys2) (x y : Nat) : Twin2 S x y → Twin2 S y x := by
  rintro ⟨R, hb, hR⟩
  refine ⟨fun a b => R b a, ?_, hR⟩
  intro a b hab
  obtain ⟨hl, hn, hr⟩ := hb b a hab
  exact ⟨hl.symm, hn.symm, fun i a' b' ha hb' => hr i b' a' hb' ha⟩

-- 2.
theorem lit_count_ne (S : Sys2) (x y : Nat) :
    (S.lits x).length ≠ (S.lits y).length → ¬ Twin2 S x y := by
  rintro h ⟨R, hb, hR⟩
  exact h (congrArg List.length (hb x y hR).1)

-- 3.
theorem lit_value_ne (S : Sys2) (x y : Nat) : S.lits x ≠ S.lits y → ¬ Twin2 S x y := by
  rintro h ⟨R, hb, hR⟩
  exact h (hb x y hR).1

-- 4.
theorem ref_count_ne (S : Sys2) (x y : Nat) :
    (S.refs x).length ≠ (S.refs y).length → ¬ Twin2 S x y := by
  rintro h ⟨R, hb, hR⟩
  exact h (hb x y hR).2.1

-- 6.（5. の補題）
theorem retarget_to_twin (S : Sys2) (x y : Nat)
    (hl : S.lits x = S.lits y) (hn : (S.refs x).length = (S.refs y).length)
    (h : ∀ (i a b : Nat), (S.refs x)[i]? = some a → (S.refs y)[i]? = some b → Twin2 S a b) :
    Twin2 S x y := by
  refine ⟨fun a b => (a = x ∧ b = y) ∨ Twin2 S a b, ?_, Or.inl ⟨rfl, rfl⟩⟩
  intro a b hab
  rcases hab with ⟨rfl, rfl⟩ | hT
  · exact ⟨hl, hn, fun i a' b' ha hb => Or.inr (h i a' b' ha hb)⟩
  · obtain ⟨R0, hb0, h0⟩ := hT
    obtain ⟨hl0, hn0, hr0⟩ := hb0 a b h0
    exact ⟨hl0, hn0, fun i a' b' ha hb => Or.inr ⟨R0, hb0, hr0 i a' b' ha hb⟩⟩

-- 5.
theorem retarget_regress (S : Sys2) (x y : Nat)
    (hl : S.lits x = S.lits y) (hn : (S.refs x).length = (S.refs y).length) :
    ¬ Twin2 S x y ↔ ∃ (i a b : Nat), (S.refs x)[i]? = some a ∧ (S.refs y)[i]? = some b ∧ ¬ Twin2 S a b := by
  constructor
  · intro hnt
    refine Classical.byContradiction fun hno => hnt ?_
    refine retarget_to_twin S x y hl hn ?_
    intro i a b ha hb
    exact Classical.byContradiction fun hT => hno ⟨i, a, b, ha, hb, hT⟩
  · rintro ⟨i, a, b, ha, hb, hT⟩ ⟨R, hbs, hR⟩
    exact hT ⟨R, hbs, (hbs x y hR).2.2 i a b ha hb⟩

-- 7.
theorem loop_twin (S : Sys2) (x y : Nat)
    (hl : S.lits x = S.lits y) (hx : S.refs x = [x]) (hy : S.refs y = [y]) : Twin2 S x y := by
  refine ⟨fun a b => a = x ∧ b = y, ?_, ⟨rfl, rfl⟩⟩
  rintro a b ⟨rfl, rfl⟩
  refine ⟨hl, by rw [hx, hy]; rfl, ?_⟩
  intro i a' b' ha hb
  rw [hx] at ha; rw [hy] at hb
  cases i with
  | zero => simp at ha hb; exact ⟨ha.symm, hb.symm⟩
  | succ i => simp at ha
