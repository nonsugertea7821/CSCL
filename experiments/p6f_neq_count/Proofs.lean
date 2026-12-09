/- 実験 P6f の証明。命題の文は Statements.lean と同じ。Mathlib は使わない。 -/

universe u

/-- 関係の名前の型 ι、要素の型 α 上の解釈（2項の関係）。 -/
abbrev Model (α : Type u) (ι : Type) := ι → α → α → Prop

/-- 前提の文。肯定の原子、原子の否定、名前が違う（≠）、個数が n 個以下（実験Q の `Lit` と同じ意味）。 -/
inductive ALit (ι : Type) where
  | pos (r : ι) (x y : Nat)
  | neg (r : ι) (x y : Nat)
  | neq (x y : Nat)
  | cnt (r : ι) (x : Nat) (n : Nat)

structure ARule (ι : Type) where
  body : List (ALit ι)
  head : List (ι × Nat × Nat)

structure Prog (α : Type u) (ι : Type) where
  rules : List (ARule ι)
  facts : Model α ι

/-- 述語 R を満たす相手が n 個以下（相異なる n+1 個を取れない）。 -/
def CntLe {β : Type u} (R : β → Prop) (n : Nat) : Prop :=
  ¬ ∃ l : List β, l.Nodup ∧ l.length = n + 1 ∧ ∀ y ∈ l, R y

/-- M を否定・個数の判定に使い、肯定の前提は導出で積み上げる導出。 -/
inductive Der {α : Type u} {ι : Type} (M : Model α ι) (P : Prog α ι) : Model α ι
  | base {r a b} : P.facts r a b → Der M P r a b
  | rule (ρ : ARule ι) (hρ : ρ ∈ P.rules) (v : Nat → α)
      (hpos : ∀ r x y, ALit.pos r x y ∈ ρ.body → Der M P r (v x) (v y))
      (hneg : ∀ r x y, ALit.neg r x y ∈ ρ.body → ¬ M r (v x) (v y))
      (hneq : ∀ x y, ALit.neq x y ∈ ρ.body → v x ≠ v y)
      (hcnt : ∀ r x n, ALit.cnt r x n ∈ ρ.body → CntLe (fun y => M r (v x) y) n)
      (h : ι × Nat × Nat) (hh : h ∈ ρ.head) : Der M P h.1 (v h.2.1) (v h.2.2)

def Stable {α : Type u} {ι : Type} (P : Prog α ι) (M : Model α ι) : Prop :=
  ∀ r a b, M r a b ↔ Der M P r a b

/-- 層の割り当て: 導く関係は、肯定の前提の関係以上、否定・個数の前提の関係より後の層。 -/
def Strat {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) : Prop :=
  ∀ ρ ∈ P.rules, ∀ h ∈ ρ.head,
    (∀ r x y, ALit.pos r x y ∈ ρ.body → st r ≤ st h.1) ∧
    (∀ r x y, ALit.neg r x y ∈ ρ.body → st r < st h.1) ∧
    (∀ r x n, ALit.cnt r x n ∈ ρ.body → st r < st h.1)

def Bounded {ι : Type} (st : ι → Nat) (K : Nat) : Prop := ∀ r, st r ≤ K

inductive DerL {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) (k : Nat) (Lo : Model α ι) :
    Model α ι
  | base {r a b} : P.facts r a b → st r = k → DerL P st k Lo r a b
  | rule (ρ : ARule ι) (hρ : ρ ∈ P.rules) (v : Nat → α)
      (hposLo : ∀ r x y, ALit.pos r x y ∈ ρ.body → st r < k → Lo r (v x) (v y))
      (hposK : ∀ r x y, ALit.pos r x y ∈ ρ.body → st r = k → DerL P st k Lo r (v x) (v y))
      (hneg : ∀ r x y, ALit.neg r x y ∈ ρ.body → ¬ Lo r (v x) (v y))
      (hneq : ∀ x y, ALit.neq x y ∈ ρ.body → v x ≠ v y)
      (hcnt : ∀ r x n, ALit.cnt r x n ∈ ρ.body → CntLe (fun y => Lo r (v x) y) n)
      (h : ι × Nat × Nat) (hh : h ∈ ρ.head) (hk : st h.1 = k) :
      DerL P st k Lo h.1 (v h.2.1) (v h.2.2)

def lvl {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) : Nat → Model α ι
  | 0 => DerL P st 0 (fun _ _ _ => False)
  | k + 1 => fun r a b => lvl P st k r a b ∨ DerL P st (k + 1) (lvl P st k) r a b

variable {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat)

theorem cnt_mono {β : Type u} {R S : β → Prop} {n : Nat} (h : ∀ y, R y → S y) :
    CntLe S n → CntLe R n := by
  intro hS ⟨l, hn, hl, hy⟩
  exact hS ⟨l, hn, hl, fun y hy' => h y (hy y hy')⟩

def lo : Nat → Model α ι
  | 0 => fun _ _ _ => False
  | k + 1 => lvl P st k

theorem lvl_unfold (k : Nat) (r : ι) (a b : α) :
    lvl P st k r a b ↔ (lo P st k r a b ∨ DerL P st k (lo P st k) r a b) := by
  cases k with
  | zero => exact ⟨fun h => Or.inr h, fun h => h.elim (fun h => h.elim) id⟩
  | succ j => exact Iff.rfl

theorem derL_rel {k : Nat} {Lo : Model α ι} {r : ι} {a b : α}
    (h : DerL P st k Lo r a b) : st r = k := by
  cases h with
  | base _ hk => exact hk
  | rule _ _ _ _ _ _ _ _ _ _ hk => exact hk

theorem lvl_le : ∀ (k : Nat) (r : ι) (a b : α), lvl P st k r a b → st r ≤ k := by
  intro k
  induction k with
  | zero => intro r a b h; exact Nat.le_of_eq (derL_rel P st h)
  | succ j ih =>
    intro r a b h
    rcases h with h | h
    · exact Nat.le_succ_of_le (ih r a b h)
    · exact Nat.le_of_eq (derL_rel P st h)

theorem lo_lt {k : Nat} {r : ι} {a b : α} (h : lo P st k r a b) : st r < k := by
  cases k with
  | zero => exact h.elim
  | succ j => exact Nat.lt_succ_of_le (lvl_le P st j r a b h)

theorem lvl_step {k : Nat} {r : ι} {a b : α} (hr : st r ≤ k) :
    lvl P st (k + 1) r a b ↔ lvl P st k r a b := by
  constructor
  · rintro (h | h)
    · exact h
    · have := derL_rel P st h; omega
  · exact fun h => Or.inl h

theorem lvl_eq {k K' : Nat} {r : ι} {a b : α} (hr : st r ≤ k) (hk : k ≤ K') :
    lvl P st K' r a b ↔ lvl P st k r a b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => exact Iff.rfl
  | succ d ih =>
    have h1 := ih (Nat.le_add_right _ _)
    have h2 := lvl_step P st (k := k + d) (r := r) (a := a) (b := b) (by omega)
    exact h2.trans h1

theorem lo_iff {k K : Nat} {r : ι} {a b : α} (hr : st r < k) (hk : k ≤ K) :
    lo P st k r a b ↔ lvl P st K r a b := by
  cases k with
  | zero => omega
  | succ j => exact (lvl_eq P st (by omega) (by omega)).symm

theorem derL_to_Der (hs : Strat P st) (M : Model α ι) (k : Nat) (Lo : Model α ι)
    (h1 : ∀ r a b, st r < k → Lo r a b → Der M P r a b)
    (h2 : ∀ r a b, st r < k → M r a b → Lo r a b) :
    ∀ r a b, DerL P st k Lo r a b → Der M P r a b := by
  intro r a b h
  induction h with
  | base hf _ => exact Der.base hf
  | rule ρ hρ v hposLo hposK hneg hneq hcnt hd hh hk ihK =>
    refine Der.rule ρ hρ v ?_ ?_ hneq ?_ hd hh
    · intro r' x y hm
      have hle := (hs ρ hρ hd hh).1 r' x y hm
      rcases Nat.lt_or_ge (st r') k with hlt | hge
      · exact h1 _ _ _ hlt (hposLo r' x y hm hlt)
      · exact ihK r' x y hm (by omega)
    · intro r' x y hm hM
      have hlt := (hs ρ hρ hd hh).2.1 r' x y hm
      exact hneg r' x y hm (h2 _ _ _ (by omega) hM)
    · intro r' x n hm
      have hlt := (hs ρ hρ hd hh).2.2 r' x n hm
      exact cnt_mono (fun y hM => h2 _ _ _ (by omega) hM) (hcnt r' x n hm)

theorem P6a_core (hs : Strat P st) {K : Nat} (hb : Bounded st K) :
    Stable P (lvl P st K) := by
  intro r a b
  constructor
  · intro hM
    have key : ∀ k, k ≤ K → ∀ r a b, lvl P st k r a b → Der (lvl P st K) P r a b := by
      intro k
      induction k with
      | zero =>
        intro _ r a b h
        exact derL_to_Der P st hs _ 0 (fun _ _ _ => False)
          (fun _ _ _ hlt => absurd hlt (Nat.not_lt_zero _))
          (fun _ _ _ hlt => absurd hlt (Nat.not_lt_zero _)) r a b h
      | succ j ih =>
        intro hk r a b h
        rcases h with h | h
        · exact ih (by omega) r a b h
        · exact derL_to_Der P st hs _ (j + 1) (lvl P st j)
            (fun r a b _ hl => ih (by omega) r a b hl)
            (fun r a b hlt hM => (lo_iff P st hlt hk).mpr hM) r a b h
    exact key K (Nat.le_refl _) r a b hM
  · intro hD
    induction hD with
    | base hf =>
      rename_i r a b
      have : lvl P st (st r) r a b := (lvl_unfold P st _ _ _ _).mpr (Or.inr (DerL.base hf rfl))
      exact (lvl_eq P st (Nat.le_refl _) (hb r)).mpr this
    | rule ρ hρ v hpos hneg hneq hcnt hd hh ih =>
      have hk := hb hd.1
      suffices H : lvl P st (st hd.1) hd.1 (v hd.2.1) (v hd.2.2) from
        (lvl_eq P st (Nat.le_refl _) hk).mpr H
      refine (lvl_unfold P st _ _ _ _).mpr (Or.inr ?_)
      refine DerL.rule ρ hρ v ?_ ?_ ?_ hneq ?_ hd hh rfl
      · intro r' x y hm hlt
        exact (lo_iff P st hlt hk).mpr (ih r' x y hm)
      · intro r' x y hm heq
        have h' : lvl P st (st hd.1) r' (v x) (v y) :=
          (lvl_eq P st (by omega) hk).mp (ih r' x y hm)
        rcases (lvl_unfold P st _ _ _ _).mp h' with hl | hl
        · have := lo_lt P st hl; omega
        · exact hl
      · intro r' x y hm hl
        exact hneg r' x y hm ((lo_iff P st (lo_lt P st hl) hk).mp hl)
      · intro r' x n hm
        exact cnt_mono (fun y hl => (lo_iff P st (lo_lt P st hl) hk).mp hl) (hcnt r' x n hm)

theorem P6b_core (hs : Strat P st) {K : Nat} (hb : Bounded st K)
    (M : Model α ι) (hM : Stable P M) : M = lvl P st K := by
  have C : ∀ k, k ≤ K + 1 → ∀ r a b, st r < k → (M r a b ↔ lvl P st K r a b) := by
    intro k
    induction k with
    | zero => intro _ r a b hlt; exact absurd hlt (Nat.not_lt_zero _)
    | succ k ih =>
      intro hkK r a b hlt
      have ih' := ih (by omega)
      by_cases hlt' : st r < k
      · exact ih' r a b hlt'
      · have heq : st r = k := by omega
        have hk : k ≤ K := by have := hb r; omega
        have fwd : ∀ r a b, Der M P r a b → st r = k → DerL P st k (lo P st k) r a b := by
          intro r a b hd
          induction hd with
          | base hf => intro hr; exact DerL.base hf hr
          | rule ρ hρ v hpos hneg hneq hcnt hd' hh ih2 =>
            intro hr
            refine DerL.rule ρ hρ v ?_ ?_ ?_ hneq ?_ hd' hh hr
            · intro r' x y hm hlt2
              have h1 := (hM _ _ _).mpr (hpos r' x y hm)
              exact (lo_iff P st hlt2 hk).mpr ((ih' _ _ _ hlt2).mp h1)
            · intro r' x y hm heq'
              exact ih2 r' x y hm heq'
            · intro r' x y hm hl
              have hlt2 := lo_lt P st hl
              exact hneg r' x y hm ((ih' _ _ _ hlt2).mpr ((lo_iff P st hlt2 hk).mp hl))
            · intro r' x n hm
              exact cnt_mono (fun y hl =>
                (ih' _ _ _ (lo_lt P st hl)).mpr ((lo_iff P st (lo_lt P st hl) hk).mp hl))
                (hcnt r' x n hm)
        have bwd : ∀ r a b, DerL P st k (lo P st k) r a b → Der M P r a b :=
          derL_to_Der P st hs M k (lo P st k)
            (fun r a b hlt2 hl => (hM _ _ _).mp ((ih' _ _ _ hlt2).mpr ((lo_iff P st hlt2 hk).mp hl)))
            (fun r a b hlt2 h => (lo_iff P st hlt2 hk).mpr ((ih' _ _ _ hlt2).mp h))
        constructor
        · intro h
          have hd := fwd r a b ((hM _ _ _).mp h) heq
          exact (lvl_eq P st (by omega) hk).mpr ((lvl_unfold P st _ _ _ _).mpr (Or.inr hd))
        · intro h
          have h' := (lvl_eq P st (by omega) hk).mp h
          rcases (lvl_unfold P st _ _ _ _).mp h' with hl | hl
          · have := lo_lt P st hl; omega
          · exact (hM _ _ _).mpr (bwd r a b hl)
  funext r a b
  exact propext (C (K + 1) (Nat.le_refl _) r a b (by have := hb r; omega))

theorem P6c_core (st₁ st₂ : ι → Nat) {K₁ K₂ : Nat}
    (h₁ : Strat P st₁) (h₂ : Strat P st₂) (b₁ : Bounded st₁ K₁) (b₂ : Bounded st₂ K₂) :
    lvl P st₁ K₁ = lvl P st₂ K₂ :=
  P6b_core P st₂ h₂ b₂ _ (P6a_core P st₁ h₁ b₁)

/- 事前登録（Statements.lean）と同じ文。 -/
/-- P6f-a: 層の割り当てが正しければ、層ごとの完全モデルは安定モデルである。 -/
theorem P6a_stable {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) (K : Nat)
    (hs : Strat P st) (hb : Bounded st K) : Stable P (lvl P st K) := by
  exact P6a_core P st hs hb

/-- P6f-b: 安定モデルは、層ごとの完全モデルに限られる。 -/
theorem P6b_unique {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) (K : Nat)
    (hs : Strat P st) (hb : Bounded st K) (M : Model α ι) (hM : Stable P M) :
    M = lvl P st K := by
  exact P6b_core P st hs hb M hM

/-- P6f-c: 層の割り当てによらない。 -/
theorem P6c_indep {α : Type u} {ι : Type} (P : Prog α ι) (st₁ st₂ : ι → Nat) (K₁ K₂ : Nat)
    (h₁ : Strat P st₁) (h₂ : Strat P st₂) (b₁ : Bounded st₁ K₁) (b₂ : Bounded st₂ K₂) :
    lvl P st₁ K₁ = lvl P st₂ K₂ := by
  exact P6c_core P st₁ st₂ h₁ h₂ b₁ b₂
