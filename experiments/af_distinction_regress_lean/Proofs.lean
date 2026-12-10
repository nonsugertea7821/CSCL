/-! 実験AF: 構造による区別は後退するか（証明） -/

structure Sys where
  lit : Nat → Nat
  refs : Nat → List Nat

def IsBisim (S : Sys) (R : Nat → Nat → Prop) : Prop :=
  ∀ x y, R x y → S.lit x = S.lit y ∧ (S.refs x).length = (S.refs y).length ∧
    ∀ (i a b : Nat), (S.refs x)[i]? = some a → (S.refs y)[i]? = some b → R a b

def Twin (S : Sys) (x y : Nat) : Prop := ∃ R, IsBisim S R ∧ R x y

def Dist (S : Sys) : Nat → Nat → Nat → Prop
  | 0, x, y => S.lit x ≠ S.lit y ∨ (S.refs x).length ≠ (S.refs y).length
  | k + 1, x, y => Dist S k x y ∨
      ∃ (i a b : Nat), (S.refs x)[i]? = some a ∧ (S.refs y)[i]? = some b ∧ Dist S k a b

theorem bisim_nodist (S : Sys) (R : Nat → Nat → Prop) (hb : IsBisim S R) :
    ∀ k x y, R x y → ¬ Dist S k x y := by
  intro k
  induction k with
  | zero =>
    intro x y hR hD
    obtain ⟨hl, hn, _⟩ := hb x y hR
    unfold Dist at hD
    rcases hD with h | h
    · exact h hl
    · exact h hn
  | succ k ih =>
    intro x y hR hD
    unfold Dist at hD
    rcases hD with h | ⟨i, a, b, ha, hb', hd⟩
    · exact ih x y hR h
    · exact ih a b ((hb x y hR).2.2 i a b ha hb') hd

-- 1.
theorem twin_iff_no_witness (S : Sys) (x y : Nat) :
    Twin S x y ↔ ∀ k, ¬ Dist S k x y := by
  constructor
  · rintro ⟨R, hb, hR⟩ k
    exact bisim_nodist S R hb k x y hR
  · intro h
    refine ⟨fun a b => ∀ k, ¬ Dist S k a b, ?_, h⟩
    intro a b hab
    refine ⟨?_, ?_, ?_⟩
    · refine Classical.byContradiction fun hne => hab 0 ?_
      unfold Dist; exact Or.inl hne
    · refine Classical.byContradiction fun hne => hab 0 ?_
      unfold Dist; exact Or.inr hne
    · intro i a' b' ha hb k hd
      exact hab (k + 1) (by unfold Dist; exact Or.inr ⟨i, a', b', ha, hb, hd⟩)

-- 2.
theorem dist_base (S : Sys) (k x y : Nat) :
    Dist S k x y → ∃ a b, S.lit a ≠ S.lit b ∨ (S.refs a).length ≠ (S.refs b).length := by
  induction k generalizing x y with
  | zero => intro h; unfold Dist at h; exact ⟨x, y, h⟩
  | succ k ih =>
    intro h
    unfold Dist at h
    rcases h with h | ⟨i, a, b, _, _, hd⟩
    · exact ih x y h
    · exact ih a b hd

-- 3.
theorem uniform_all_twin (S : Sys)
    (h : ∀ a b, S.lit a = S.lit b ∧ (S.refs a).length = (S.refs b).length) (x y : Nat) :
    Twin S x y := by
  refine ⟨fun _ _ => True, ?_, trivial⟩
  intro a b _
  exact ⟨(h a b).1, (h a b).2, fun _ _ _ _ _ => trivial⟩

-- 4.
theorem automorphism_twin (S : Sys) (σ : Nat → Nat)
    (hl : ∀ x, S.lit (σ x) = S.lit x) (hr : ∀ x, S.refs (σ x) = (S.refs x).map σ) (x : Nat) :
    Twin S x (σ x) := by
  refine ⟨fun a b => b = σ a, ?_, rfl⟩
  intro a b hab
  subst hab
  refine ⟨(hl a).symm, ?_, ?_⟩
  · rw [hr a]; simp
  · intro i a' b' ha hb
    rw [hr a, List.getElem?_map, ha] at hb
    simp at hb
    exact hb.symm

-- 5.
theorem twin_unfold (S : Sys) (x y : Nat) :
    Twin S x y ↔ S.lit x = S.lit y ∧ (S.refs x).length = (S.refs y).length ∧
      ∀ (i a b : Nat), (S.refs x)[i]? = some a → (S.refs y)[i]? = some b → Twin S a b := by
  constructor
  · rintro ⟨R, hb, hR⟩
    obtain ⟨hl, hn, hi⟩ := hb x y hR
    exact ⟨hl, hn, fun i a b ha hb' => ⟨R, hb, hi i a b ha hb'⟩⟩
  · rintro ⟨hl, hn, hi⟩
    refine ⟨fun a b => Twin S a b ∨ (a = x ∧ b = y), ?_, Or.inr ⟨rfl, rfl⟩⟩
    intro a b hab
    rcases hab with ht | ⟨ha, hb⟩
    · obtain ⟨R, hb, hR⟩ := ht
      obtain ⟨hl', hn', hi'⟩ := hb a b hR
      exact ⟨hl', hn', fun i a' b' ha hb' => Or.inl ⟨R, hb, hi' i a' b' ha hb'⟩⟩
    · subst ha; subst hb
      exact ⟨hl, hn, fun i a b ha hb' => Or.inl (hi i a b ha hb')⟩

-- 6. 発行国の例。ノード: 0 円、1 ドル、2 日本、3 米国。
def issuerRefs : Nat → List Nat
  | 0 => [2]
  | 1 => [3]
  | _ => []

def symIssuer : Sys := ⟨fun _ => 0, issuerRefs⟩
def asymIssuer : Sys := ⟨fun n => if n = 2 then 1 else 0, issuerRefs⟩

def swapσ (n : Nat) : Nat :=
  if n = 0 then 1 else if n = 1 then 0 else if n = 2 then 3 else if n = 3 then 2 else n

theorem swap_hr : ∀ x, issuerRefs (swapσ x) = (issuerRefs x).map swapσ := by
  intro x
  match x with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | n + 4 => simp [swapσ, issuerRefs]

theorem symmetric_issuer : Twin symIssuer 0 1 ∧ Twin symIssuer 2 3 :=
  ⟨automorphism_twin symIssuer swapσ (fun _ => rfl) swap_hr 0,
   automorphism_twin symIssuer swapσ (fun _ => rfl) swap_hr 2⟩

theorem asymmetric_issuer : ¬ Twin asymIssuer 0 1 := by
  intro h
  have hd : Dist asymIssuer 1 0 1 := by
    unfold Dist
    exact Or.inr ⟨0, 2, 3, rfl, rfl, by unfold Dist; exact Or.inl (by decide)⟩
  exact (twin_iff_no_witness _ _ _).1 h 1 hd

#print axioms twin_iff_no_witness
#print axioms symmetric_issuer
#print axioms asymmetric_issuer
