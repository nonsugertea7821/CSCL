/-! 限界の確認 #59（事前登録。命題は sorry）。`Sys`・`IsBisim`・`Twin` は実験AF・AU と同じ。 -/
structure Sys where
  lit : Nat → Nat
  refs : Nat → List Nat

def IsBisim (S : Sys) (R : Nat → Nat → Prop) : Prop :=
  ∀ x y, R x y → S.lit x = S.lit y ∧ (S.refs x).length = (S.refs y).length ∧
    ∀ (i a b : Nat), (S.refs x)[i]? = some a → (S.refs y)[i]? = some b → R a b

def Twin (S : Sys) (x y : Nat) : Prop := ∃ R, IsBisim S R ∧ R x y

/-- 軸のノード e を指す参照を、全ノードの参照の列から取り除く（実験AU の `remove_axis` の抽象）。 -/
def removeAxis (S : Sys) (e : Nat) : Sys := { lit := S.lit, refs := fun n => (S.refs n).filter (· != e) }

/-- 軸のノード a・b の識別（リテラル）を同じにする（b のリテラルを a のリテラルにする）。 -/
def identify (S : Sys) (a b : Nat) : Sys := { lit := fun n => if n = b then S.lit a else S.lit n, refs := S.refs }


/-- 参照の列の順序つきの対応から出る、Twin の必要条件。 -/
theorem twin_lit {S : Sys} {x y : Nat} (h : Twin S x y) : S.lit x = S.lit y ∧ (S.refs x).length = (S.refs y).length := by
  obtain ⟨R, hR, hxy⟩ := h
  exact (fun p => ⟨p.1, p.2.1⟩) (hR x y hxy)

theorem twin_step {S : Sys} {x y a b : Nat} (h : Twin S x y) (ha : (S.refs x)[0]? = some a) (hb : (S.refs y)[0]? = some b) :
    Twin S a b := by
  obtain ⟨R, hR, hxy⟩ := h
  exact ⟨R, hR, (hR x y hxy).2.2 0 a b ha hb⟩

/-- 反例の体系。0 = x、1 = y（リテラルは同じ 0）。x は軸のノード 2、y は軸のノード 3 を指す。2・3 のリテラルは 1・2。 -/
def S0 : Sys := { lit := fun n => if n = 2 then 1 else if n = 3 then 2 else 0,
                  refs := fun n => if n = 0 then [2] else if n = 1 then [3] else [] }

theorem not_twin_of_axes {T : Sys} (h0 : T.refs 0 = [2]) (h1 : T.refs 1 = [3]) (hl : T.lit 2 ≠ T.lit 3) : ¬ Twin T 0 1 := by
  intro h
  have := twin_step h (by rw [h0]; rfl) (by rw [h1]; rfl)
  exact hl (twin_lit this).1

theorem not_twin_S0 : ¬ Twin S0 0 1 :=
  not_twin_of_axes (by simp [S0]) (by simp [S0]) (by simp [S0])

theorem not_twin_remove (e : Nat) : ¬ Twin (removeAxis S0 e) 0 1 := by
  intro h
  by_cases h2 : e = 2
  · subst h2
    have := (twin_lit h).2
    simp [removeAxis, S0] at this
  · by_cases h3 : e = 3
    · subst h3
      have := (twin_lit h).2
      simp [removeAxis, S0] at this
    · apply not_twin_of_axes (T := removeAxis S0 e) _ _ _ h
      · simp [removeAxis, S0]; exact fun h => h2 h.symm
      · simp [removeAxis, S0]; exact fun h => h3 h.symm
      · simp [removeAxis, S0]

theorem twin_identify : Twin (identify S0 2 3) 0 1 := by
  refine ⟨fun a b => (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3), ?_, Or.inl ⟨rfl, rfl⟩⟩
  intro x y hxy
  rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · subst hx; subst hy
    refine ⟨by simp [identify, S0], by simp [identify, S0], ?_⟩
    intro i a b h1 h2
    simp [identify, S0] at h1 h2
    cases i with
    | zero => simp at h1 h2; subst h1; subst h2; exact Or.inr ⟨rfl, rfl⟩
    | succ k => simp at h1
  · subst hx; subst hy
    refine ⟨by simp [identify, S0], by simp [identify, S0], ?_⟩
    intro i a b h1 h2
    simp [identify, S0] at h1

theorem single_removal_misses_pair :
    ∃ (S : Sys) (x y a b : Nat), a ≠ b ∧
      ¬ Twin S x y ∧
      (∀ e, ¬ Twin (removeAxis S e) x y) ∧
      Twin (identify S a b) x y :=
  ⟨S0, 0, 1, 2, 3, by decide, not_twin_S0, not_twin_remove, twin_identify⟩

theorem pair_measure_not_covered :
    ∃ (S : Sys) (x y a b : Nat),
      ¬ Twin S x y ∧ ¬ Twin (removeAxis S a) x y ∧ ¬ Twin (removeAxis S b) x y ∧ Twin (identify S a b) x y :=
  ⟨S0, 0, 1, 2, 3, not_twin_S0, not_twin_remove 2, not_twin_remove 3, twin_identify⟩

#print axioms single_removal_misses_pair
#print axioms pair_measure_not_covered
