/- 実験 P6h-d の証明。命題の文は Statements.lean と同じ。Mathlib は使わない。土台は P6h-a の Proofs.lean（P6a_stable を含む）。 -/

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


/- ---- P6d の命題（P6a〜c を証明したあとに、別の commit で追加）----
   型検査器 `evaluate` を形式化した評価器。層ごとに、規則の前提を今の F に当てて頭の文を足すことを、
   増えなくなるまで繰り返す（naive 評価。Python の半素朴評価（増えた文だけを使う）は、同じ閉包を
   速く求める最適化で、その一致は P6d に含めない）。層は 0 から K まで順に処理する
   （Python は、頭がある層だけを昇順に処理する。頭のない層では F は変わらないので、同じ）。
   最初の F には、全部の層の関係の事実が入っている（Python と同じ）。 -/

/-- 第 k 層の1段: 頭の層が k の規則を、今の F に当てて、頭の文を足す。 -/
def stepK {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) (k : Nat) (F : Model α ι) :
    Model α ι :=
  fun r a b => F r a b ∨
    ∃ ρ ∈ P.rules, ∃ v : Nat → α,
      (∀ r' x y, ALit.pos r' x y ∈ ρ.body → F r' (v x) (v y)) ∧
      (∀ r' x y, ALit.neg r' x y ∈ ρ.body → ¬ F r' (v x) (v y)) ∧
      (∀ x y, ALit.neq x y ∈ ρ.body → v x ≠ v y) ∧
      (∀ r' x n, ALit.cnt r' x n ∈ ρ.body → CntLe (fun y => F r' (v x) y) n) ∧
      ∃ h ∈ ρ.head, st h.1 = k ∧ r = h.1 ∧ a = v h.2.1 ∧ b = v h.2.2

/-- f を n 回適用する（標準ライブラリに無いので定義する）。 -/
def iter {β : Type u} (f : β → β) : Nat → β → β
  | 0, x => x
  | n + 1, x => iter f n (f x)

/-- 増えなくなるまで繰り返した極限（有限回で止まるとは限らないので、n 段目の和集合で定義）。 -/
def closeK {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) (k : Nat) (F : Model α ι) :
    Model α ι :=
  fun r a b => ∃ n, iter (stepK P st k) n F r a b

/-- 評価器: 最初の事実から、層 0, 1, …, K の順に閉じる。 -/
def evalLvl {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) : Nat → Model α ι
  | 0 => closeK P st 0 P.facts
  | k + 1 => closeK P st (k + 1) (evalLvl P st k)


section P6d
variable {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat)

theorem iter_succ' {β : Type u} (f : β → β) (n : Nat) (x : β) : iter f (n + 1) x = f (iter f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [show iter f (n + 1 + 1) x = iter f (n + 1) (f x) from rfl, ih]; rfl

theorem G_mono (k : Nat) (F : Model α ι) {n m : Nat} (h : n ≤ m) {r : ι} {a b : α}
    (hn : iter (stepK P st k) n F r a b) : iter (stepK P st k) m F r a b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact hn
  | succ d ih => rw [← Nat.add_assoc, iter_succ']; exact Or.inl (ih (Nat.le_add_right _ _))

theorem step_low {k : Nat} {F : Model α ι} {r : ι} {a b : α} (hne : st r ≠ k) :
    stepK P st k F r a b ↔ F r a b := by
  constructor
  · rintro (h | ⟨ρ, _, v, _, _, _, _, hd, _, hk, rfl, _, _⟩)
    · exact h
    · exact absurd hk hne
  · exact Or.inl

theorem G_low {k : Nat} (F : Model α ι) {r : ι} {a b : α} (hne : st r ≠ k) (n : Nat) :
    iter (stepK P st k) n F r a b ↔ F r a b := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih => rw [iter_succ']; exact (step_low P st hne).trans ih

theorem exists_uniform {Q : Nat → ι → Nat → Nat → Prop}
    (mono : ∀ n m r x y, n ≤ m → Q n r x y → Q m r x y) :
    ∀ l : List (ALit ι), (∀ r x y, ALit.pos r x y ∈ l → ∃ n, Q n r x y) →
      ∃ N, ∀ r x y, ALit.pos r x y ∈ l → Q N r x y := by
  intro l
  induction l with
  | nil => intro _; exact ⟨0, by simp⟩
  | cons a l ih =>
    intro h
    obtain ⟨N', hN'⟩ := ih (fun r x y hm => h r x y (List.mem_cons_of_mem _ hm))
    cases a with
    | neg r0 x0 y0 =>
      refine ⟨N', fun r x y hm => hN' r x y ?_⟩
      rcases List.mem_cons.mp hm with h1 | h1
      · cases h1
      · exact h1
    | neq x0 y0 =>
      refine ⟨N', fun r x y hm => hN' r x y ?_⟩
      rcases List.mem_cons.mp hm with h1 | h1
      · cases h1
      · exact h1
    | cnt r0 x0 n0 =>
      refine ⟨N', fun r x y hm => hN' r x y ?_⟩
      rcases List.mem_cons.mp hm with h1 | h1
      · cases h1
      · exact h1
    | pos r0 x0 y0 =>
      obtain ⟨n0, hn0⟩ := h r0 x0 y0 (List.mem_cons_self ..)
      refine ⟨max n0 N', fun r x y hm => ?_⟩
      rcases List.mem_cons.mp hm with h1 | h1
      · cases h1; exact mono _ _ _ _ _ (Nat.le_max_left _ _) hn0
      · exact mono _ _ _ _ _ (Nat.le_max_right _ _) (hN' r x y h1)

/-- 評価器の1層は、第 k 層の導出に一致する。 -/
theorem closeK_char (hs : Strat P st) (k : Nat) (F Lo : Model α ι)
    (hF : ∀ r a b, F r a b ↔ ((st r < k ∧ Lo r a b) ∨ (k ≤ st r ∧ P.facts r a b)))
    (hLo : ∀ r a b, Lo r a b → st r < k) (r : ι) (a b : α) :
    closeK P st k F r a b ↔
      ((st r < k ∧ Lo r a b) ∨ (st r = k ∧ DerL P st k Lo r a b) ∨ (k < st r ∧ P.facts r a b)) := by
  constructor
  · rintro ⟨n, hn⟩
    have key : ∀ n r a b, iter (stepK P st k) n F r a b →
        ((st r < k ∧ Lo r a b) ∨ (st r = k ∧ DerL P st k Lo r a b) ∨ (k < st r ∧ P.facts r a b)) := by
      intro n
      induction n with
      | zero =>
        intro r a b h
        rcases (hF r a b).mp h with h | ⟨h1, h2⟩
        · exact Or.inl h
        · rcases Nat.lt_or_ge k (st r) with h3 | h3
          · exact Or.inr (Or.inr ⟨h3, h2⟩)
          · exact Or.inr (Or.inl ⟨by omega, DerL.base h2 (by omega)⟩)
      | succ n ih =>
        intro r a b h
        rw [iter_succ'] at h
        rcases h with h | ⟨ρ, hρ, v, hp, hn, hq, hc, hd, hh, hk, rfl, rfl, rfl⟩
        · exact ih r a b h
        · refine Or.inr (Or.inl ⟨hk, DerL.rule ρ hρ v ?_ ?_ ?_ hq ?_ hd hh hk⟩)
          · intro r' x y hm hlt
            rcases ih _ _ _ (hp r' x y hm) with h | h | h
            · exact h.2
            · omega
            · omega
          · intro r' x y hm heq
            rcases ih _ _ _ (hp r' x y hm) with h | h | h
            · omega
            · exact h.2
            · omega
          · intro r' x y hm hl
            have hlt := hLo _ _ _ hl
            apply hn r' x y hm
            exact (G_low P st F (by omega) n).mpr ((hF _ _ _).mpr (Or.inl ⟨hlt, hl⟩))
          · intro r' x n' hm
            have hlt : st r' < k := by have := (hs ρ hρ hd hh).2.2 r' x n' hm; omega
            exact cnt_mono (fun y hl => (G_low P st F (by omega) n).mpr ((hF _ _ _).mpr (Or.inl ⟨hlt, hl⟩)))
              (hc r' x n' hm)
    exact key n r a b hn
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨0, (hF r a b).mpr (Or.inl ⟨h1, h2⟩)⟩
    · induction h2 with
      | base hf hk => exact ⟨0, (hF _ _ _).mpr (Or.inr ⟨by omega, hf⟩)⟩
      | rule ρ hρ v hposLo hposK hneg hneq hcnt hd hh hk ihK =>
        have hpos : ∀ r' x y, ALit.pos r' x y ∈ ρ.body →
            ∃ n, iter (stepK P st k) n F r' (v x) (v y) := by
          intro r' x y hm
          have hle := (hs ρ hρ hd hh).1 r' x y hm
          rcases Nat.lt_or_ge (st r') k with hlt | hge
          · exact ⟨0, (hF _ _ _).mpr (Or.inl ⟨hlt, hposLo r' x y hm hlt⟩)⟩
          · exact ihK r' x y hm (by omega) (by omega)
        obtain ⟨N, hN⟩ := exists_uniform
          (Q := fun n r' x y => iter (stepK P st k) n F r' (v x) (v y))
          (fun n m r x y hnm h => G_mono P st k F hnm h) ρ.body hpos
        refine ⟨N + 1, ?_⟩
        rw [iter_succ']
        refine Or.inr ⟨ρ, hρ, v, hN, ?_, hneq, ?_, hd, hh, hk, rfl, rfl, rfl⟩
        · intro r' x y hm hG
          have hlt := (hs ρ hρ hd hh).2.1 r' x y hm
          have := (G_low P st F (by omega) N).mp hG
          rcases (hF _ _ _).mp this with ⟨_, hl⟩ | ⟨h3, _⟩
          · exact hneg r' x y hm hl
          · omega
        · intro r' x n' hm
          have hlt := (hs ρ hρ hd hh).2.2 r' x n' hm
          refine cnt_mono (fun y hG => ?_) (hcnt r' x n' hm)
          have := (G_low P st F (by omega) N).mp hG
          rcases (hF _ _ _).mp this with ⟨_, hl⟩ | ⟨h3, _⟩
          · exact hl
          · omega
    · exact ⟨0, (hF r a b).mpr (Or.inr ⟨by omega, h2⟩)⟩

theorem eval_inv (hs : Strat P st) : ∀ (k : Nat) (r : ι) (a b : α),
    evalLvl P st k r a b ↔
      ((st r ≤ k ∧ lvl P st k r a b) ∨ (k < st r ∧ P.facts r a b)) := by
  intro k
  induction k with
  | zero =>
    intro r a b
    have := closeK_char P st hs 0 P.facts (fun _ _ _ => False)
      (fun r a b => ⟨fun h => Or.inr ⟨Nat.zero_le _, h⟩, fun h => h.elim (fun h => h.2.elim) (fun h => h.2)⟩)
      (fun _ _ _ h => h.elim) r a b
    show closeK P st 0 P.facts r a b ↔ _
    rw [this]
    constructor
    · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact h.2.elim
      · exact Or.inl ⟨Nat.le_of_eq h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inr (Or.inl ⟨Nat.le_zero.mp h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
  | succ j ih =>
    intro r a b
    have := closeK_char P st hs (j + 1) (evalLvl P st j) (lvl P st j)
      (fun r a b => by
        rw [ih]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact Or.inl ⟨by omega, h2⟩
          · exact Or.inr ⟨by omega, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact Or.inl ⟨by omega, h2⟩
          · exact Or.inr ⟨by omega, h2⟩)
      (fun r a b h => Nat.lt_succ_of_le (lvl_le P st j r a b h)) r a b
    show closeK P st (j + 1) (evalLvl P st j) r a b ↔ _
    rw [this]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨by omega, Or.inl h2⟩
      · exact Or.inl ⟨Nat.le_of_eq h1, Or.inr h2⟩
      · exact Or.inr ⟨h1, h2⟩
    · rintro (⟨h1, h2 | h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨by have := lvl_le P st j r a b h2; omega, h2⟩
      · exact Or.inr (Or.inl ⟨derL_rel P st h2, h2⟩)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)

theorem P6d_core (hs : Strat P st) {K : Nat} (hb : Bounded st K) :
    evalLvl P st K = lvl P st K := by
  funext r a b
  apply propext
  rw [eval_inv P st hs]
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact h
    · have := hb r; omega
  · intro h; exact Or.inl ⟨hb r, h⟩

end P6d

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

/-- P6h-a: 評価器は、≠・個数の限定を含む規則でも、層ごとの完全モデルを計算する。 -/
theorem P6h_eval {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) (K : Nat)
    (hs : Strat P st) (hb : Bounded st K) : evalLvl P st K = lvl P st K := by
  exact P6d_core P st hs hb



/-- 一階の論理でのモデル: 最初の事実と、すべての規則を満たす解釈。前提の否定・個数の限定は、そのモデルでの否定・個数。
    ≠ は要素の名前の違いで、解釈に依らない。 -/
def Models {α : Type u} {ι : Type} (P : Prog α ι) (M : Model α ι) : Prop :=
  (∀ r a b, P.facts r a b → M r a b) ∧
  ∀ ρ ∈ P.rules, ∀ v : Nat → α,
    (∀ r x y, ALit.pos r x y ∈ ρ.body → M r (v x) (v y)) →
    (∀ r x y, ALit.neg r x y ∈ ρ.body → ¬ M r (v x) (v y)) →
    (∀ x y, ALit.neq x y ∈ ρ.body → v x ≠ v y) →
    (∀ r x n, ALit.cnt r x n ∈ ρ.body → CntLe (fun y => M r (v x) y) n) →
    ∀ h ∈ ρ.head, M h.1 (v h.2.1) (v h.2.2)

/-- 閉世界に依存しうる関係: 否定または個数の限定の前提をもつ規則が導く関係と、その関係を肯定の前提に使う規則が導く関係。
    規則の形だけから決まる（世界を見ない）。≠ の前提は依存の源にしない。 -/
inductive Tainted {α : Type u} {ι : Type} (P : Prog α ι) : ι → Prop
  | viaNeg (ρ : ARule ι) (hρ : ρ ∈ P.rules) (h : ι × Nat × Nat) (hh : h ∈ ρ.head)
      (r : ι) (x y : Nat) (hm : ALit.neg r x y ∈ ρ.body) : Tainted P h.1
  | viaCnt (ρ : ARule ι) (hρ : ρ ∈ P.rules) (h : ι × Nat × Nat) (hh : h ∈ ρ.head)
      (r : ι) (x n : Nat) (hm : ALit.cnt r x n ∈ ρ.body) : Tainted P h.1
  | viaPos (ρ : ARule ι) (hρ : ρ ∈ P.rules) (h : ι × Nat × Nat) (hh : h ∈ ρ.head)
      (r : ι) (x y : Nat) (hm : ALit.pos r x y ∈ ρ.body) (ht : Tainted P r) : Tainted P h.1

theorem derL_inv {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) {k : Nat} {Lo : Model α ι}
    {r : ι} {a b : α} (h : DerL P st k Lo r a b) :
    (P.facts r a b ∧ st r = k) ∨ ∃ ρ ∈ P.rules, ∃ h ∈ ρ.head, r = h.1 ∧ st h.1 = k := by
  cases h with
  | base hf hk => exact Or.inl ⟨hf, hk⟩
  | rule ρ hρ v _ _ _ _ _ hd hh hk => exact Or.inr ⟨ρ, hρ, hd, hh, rfl, hk⟩

theorem P17h_sound {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) (K : Nat)
    (hs : Strat P st) (hb : Bounded st K) (r : ι) (a b : α)
    (hr : ¬ Tainted P r) (h : lvl P st K r a b) :
    ∀ M : Model α ι, Models P M → M r a b := by
  intro M hM
  have hD := (P6a_stable P st K hs hb r a b).mp h
  have key : ∀ r a b, Der (lvl P st K) P r a b → ¬ Tainted P r → M r a b := by
    intro r a b hd
    induction hd with
    | base hf => intro _; exact hM.1 _ _ _ hf
    | rule ρ hρ v hpos hneg hneq hcnt hd' hh ih =>
      intro ht
      exact hM.2 ρ hρ v
        (fun r' x y hm => ih r' x y hm (fun tr => ht (Tainted.viaPos ρ hρ hd' hh r' x y hm tr)))
        (fun r' x y hm _ => ht (Tainted.viaNeg ρ hρ hd' hh r' x y hm))
        hneq
        (fun r' x n hm => absurd (Tainted.viaCnt ρ hρ hd' hh r' x n hm) ht) hd' hh
  exact key r a b hD hr

theorem P17h_needed_cnt :
    ∃ (P : Prog Unit Bool) (st : Bool → Nat) (K : Nat) (r : Bool) (a b : Unit),
      Strat P st ∧ Bounded st K ∧ Tainted P r ∧ lvl P st K r a b ∧
      ∃ M : Model Unit Bool, Models P M ∧ ¬ M r a b := by
  let ρ : ARule Bool := ⟨[ALit.cnt false 0 0], [(true, 0, 0)]⟩
  let P : Prog Unit Bool := ⟨[ρ], fun _ _ _ => False⟩
  let st : Bool → Nat := fun b => if b then 1 else 0
  have hρ : ρ ∈ P.rules := List.mem_singleton_self _
  have hh : ((true, 0, 0) : Bool × Nat × Nat) ∈ ρ.head := List.mem_singleton_self _
  have hm : ALit.cnt false 0 0 ∈ ρ.body := List.mem_singleton_self _
  refine ⟨P, st, 1, true, (), (), ?_, ?_, Tainted.viaCnt ρ hρ _ hh false 0 0 hm, ?_, ?_⟩
  · intro ρ' hρ' h hh'
    have e : ρ' = ρ := List.mem_singleton.mp hρ'
    subst e
    have e2 : h = (true, 0, 0) := List.mem_singleton.mp hh'
    subst e2
    refine ⟨?_, ?_, ?_⟩
    · intro r x y hm'; simp [ρ] at hm'
    · intro r x y hm'; simp [ρ] at hm'
    · intro r x n hm'
      simp [ρ] at hm'
      obtain ⟨rfl, _, _⟩ := hm'
      simp [st]
  · intro r; cases r <;> simp [st]
  · refine Or.inr (DerL.rule ρ hρ (fun _ => ()) ?_ ?_ ?_ ?_ ?_ _ hh rfl)
    · intro r x y hm' _; simp [ρ] at hm'
    · intro r x y hm' _; simp [ρ] at hm'
    · intro r x y hm' _; simp [ρ] at hm'
    · intro x y hm'; simp [ρ] at hm'
    · intro r x n hm'
      simp [ρ] at hm'
      obtain ⟨rfl, _, _⟩ := hm'
      rintro ⟨l, hnd, hlen, hall⟩
      cases l with
      | nil => simp at hlen
      | cons y t =>
        have hl := hall y (List.mem_cons_self ..)
        rcases derL_inv P st hl with ⟨hf, _⟩ | ⟨ρ', hρ', h', hh', he, _⟩
        · exact hf
        · have e : ρ' = ρ := List.mem_singleton.mp hρ'
          subst e
          have e2 : h' = (true, 0, 0) := List.mem_singleton.mp hh'
          subst e2
          simp at he
  · refine ⟨fun r _ _ => r = false, ⟨fun _ _ _ hf => hf.elim, ?_⟩, ?_⟩
    · intro ρ' hρ' v _ _ _ hc h hh'
      have e : ρ' = ρ := List.mem_singleton.mp hρ'
      subst e
      exfalso
      apply hc false 0 0 hm
      exact ⟨[v 0], by simp, by simp, fun y hy => by simp at hy; simp⟩
    · simp

#print axioms P17h_sound
#print axioms P17h_needed_cnt
