/- 実験 P2 事前登録: 証明する命題。証明を書いたもの。命題の文は Statements.lean と同じ。
   Base.lean（実験P6 のコピー）の定義の上に置く。Mathlib は使わない。
   結果を見たあとで命題の文を変えるときは、理由を commit のメッセージに書き、元の文は消さない。 -/

/-- 置換可能性: 同値な要素を、各引数で入れ替えても、関係が変わらない（実験Q と同じ）。 -/
def Subst {α : Type u} (s : Setoid α) (R : α → α → Prop) : Prop :=
  ∀ x x' y y', s.r x x' → s.r y y' → R x y → R x' y'

/-- 併合した世界: 要素を同値類にし、類の間の関係は、代表のどれかが関係すること（実験Q と同じ）。 -/
def quotModel {α : Type u} {ι : Type} (s : Setoid α) (M : Model α ι) : Model (Quotient s) ι :=
  fun r a b => ∃ x y, Quotient.mk s x = a ∧ Quotient.mk s y = b ∧ M r x y

/-- 併合した世界で導き直す: 規則はそのまま、最初の事実を併合した世界に移す。
    （意味づけの選択。規則の前提と頭は、併合した世界の要素について読む。） -/
def quotProg {α : Type u} {ι : Type} (s : Setoid α) (P : Prog α ι) : Prog (Quotient s) ι :=
  ⟨P.rules, quotModel s P.facts⟩

/-- 商の代表（選択公理を使う）。 -/
noncomputable def rep {α : Type u} {s : Setoid α} (q : Quotient s) : α :=
  Classical.choose (Quotient.exists_rep q)

theorem rep_spec {α : Type u} {s : Setoid α} (q : Quotient s) : Quotient.mk s (rep q) = q :=
  Classical.choose_spec (Quotient.exists_rep q)

/-- P2a: 元の世界の完全モデルが置換可能なら、併合した世界で導き直した完全モデルは、
    元の完全モデルの商（quotModel）と一致する。 -/
theorem P2a_commute {α : Type u} {ι : Type} (s : Setoid α) (P : Prog α ι) (st : ι → Nat) (K : Nat)
    (hs : Strat P st) (hb : Bounded st K) (hsub : ∀ r, Subst s (lvl P st K r)) :
    lvl (quotProg s P) st K = quotModel s (lvl P st K) := by
  have hst : Stable P (lvl P st K) := P6a_stable P st K hs hb
  have hsq : Strat (quotProg s P) st := hs
  have hstq : Stable (quotProg s P) (quotModel s (lvl P st K)) := by
    intro r A B
    constructor
    · rintro ⟨x, y, rfl, rfl, h⟩
      have key : ∀ r x y, Der (lvl P st K) P r x y →
          Der (quotModel s (lvl P st K)) (quotProg s P) r (Quotient.mk s x) (Quotient.mk s y) := by
        intro r x y hD
        induction hD with
        | base hf => exact Der.base ⟨_, _, rfl, rfl, hf⟩
        | rule ρ hρ v hpos hneg hd hh ih =>
          refine Der.rule (P := quotProg s P) ρ hρ (fun n => Quotient.mk s (v n)) ?_ ?_ hd hh
          · intro r' x y hm; exact ih r' x y hm
          · intro r' x y hm hq
            obtain ⟨x0, y0, hx, hy, h0⟩ := hq
            exact hneg r' x y hm (hsub r' x0 (v x) y0 (v y) (Quotient.exact hx) (Quotient.exact hy) h0)
      exact key r x y ((hst r x y).mp h)
    · intro hD
      induction hD with
      | base hf =>
        obtain ⟨x, y, hx, hy, hf'⟩ := hf
        exact ⟨x, y, hx, hy, (hst _ _ _).mpr (Der.base hf')⟩
      | rule ρ hρ v hpos hneg hd hh ih =>
        have hu : ∀ n, Quotient.mk s (rep (v n)) = v n := fun n => rep_spec (v n)
        refine ⟨rep (v hd.2.1), rep (v hd.2.2), hu _, hu _, (hst _ _ _).mpr
          (Der.rule (P := P) ρ hρ (fun n => rep (v n)) ?_ ?_ hd hh)⟩
        · intro r' x y hm
          obtain ⟨x0, y0, hx, hy, h0⟩ := ih r' x y hm
          exact (hst _ _ _).mp (hsub r' x0 (rep (v x)) y0 (rep (v y))
            (Quotient.exact (hx.trans (hu x).symm)) (Quotient.exact (hy.trans (hu y).symm)) h0)
        · intro r' x y hm hM
          exact hneg r' x y hm ⟨rep (v x), rep (v y), hu x, hu y, hM⟩
  exact (P6b_unique (quotProg s P) st K hsq hb _ hstq).symm
theorem derL_inv2 {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) {k : Nat} {Lo : Model α ι}
    {r : ι} {a b : α} (h : DerL P st k Lo r a b) :
    (P.facts r a b ∧ st r = k) ∨
    ∃ ρ ∈ P.rules, ∃ v : Nat → α, ∃ hd ∈ ρ.head, r = hd.1 ∧ a = v hd.2.1 ∧ b = v hd.2.2 ∧
      (∀ r' x y, ALit.pos r' x y ∈ ρ.body → st r' < k → Lo r' (v x) (v y)) ∧
      (∀ r' x y, ALit.pos r' x y ∈ ρ.body → st r' = k → DerL P st k Lo r' (v x) (v y)) := by
  cases h with
  | base hf hk => exact Or.inl ⟨hf, hk⟩
  | rule ρ hρ v hlo hk _ hd hh _ => exact Or.inr ⟨ρ, hρ, v, hd, hh, rfl, rfl, rfl, hlo, hk⟩

/-- P2b: 置換可能でないと、一致するとは限らない。反例: 連鎖の規則 R(x,y) ∧ S(y,z) → T(x,z)。
    要素 0,1,2 で 1 と 2 を併合し、R(0,1)、S(2,0) を最初の事実とする。 -/
theorem P2b_needs_subst :
    ∃ (s : Setoid (Fin 3)) (P : Prog (Fin 3) (Fin 3)) (st : Fin 3 → Nat) (K : Nat),
      Strat P st ∧ Bounded st K ∧
      lvl (quotProg s P) st K ≠ quotModel s (lvl P st K) := by
  let s : Setoid (Fin 3) := ⟨fun a b => a = b ∨ (a ≠ 0 ∧ b ≠ 0), ⟨by decide, by decide, by decide⟩⟩
  let ρ : ARule (Fin 3) := ⟨[ALit.pos 0 0 1, ALit.pos 1 1 2], [(2, 0, 2)]⟩
  let P : Prog (Fin 3) (Fin 3) :=
    ⟨[ρ], fun r a b => (r = 0 ∧ a = 0 ∧ b = 1) ∨ (r = 1 ∧ a = 2 ∧ b = 0)⟩
  have hρ : ρ ∈ P.rules := List.mem_singleton_self _
  have hh : ((2, 0, 2) : Fin 3 × Nat × Nat) ∈ ρ.head := List.mem_singleton_self _
  have hm1 : ALit.pos 0 0 1 ∈ ρ.body := by simp [ρ]
  have hm2 : ALit.pos 1 1 2 ∈ ρ.body := by simp [ρ]
  refine ⟨s, P, fun _ => 0, 0, ?_, fun _ => Nat.le_refl _, ?_⟩
  · intro ρ' hρ' h hh'
    have e : ρ' = ρ := List.mem_singleton.mp hρ'
    subst e
    refine ⟨?_, ?_⟩
    · intro r x y _; exact Nat.le_refl _
    · intro r x y hm'; simp [ρ] at hm'
  · intro heq
    have hq : lvl (quotProg s P) (fun _ => 0) 0 2 (Quotient.mk s 0) (Quotient.mk s 0) := by
      show DerL (quotProg s P) (fun _ => 0) 0 _ 2 _ _
      have h := DerL.rule (P := quotProg s P) (st := fun _ => 0) (k := 0) (Lo := fun _ _ _ => False) ρ hρ
        (fun n => Quotient.mk s (match n with | 0 => (0 : Fin 3) | 1 => 1 | _ => 0)) ?_ ?_ ?_ _ hh rfl
      · exact h
      · intro r x y _ hlt; exact absurd hlt (Nat.not_lt_zero _)
      · intro r x y hm' _
        simp [ρ] at hm'
        rcases hm' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact DerL.base ⟨0, 1, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩ rfl
        · refine DerL.base ⟨2, 0, Quotient.sound (Or.inr ⟨by decide, by decide⟩), rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩ rfl
      · intro r x y hm' hl; exact hl
    rw [heq] at hq
    obtain ⟨x, y, _, _, hD⟩ := hq
    have no : ∀ (r : Fin 3) (a b : Fin 3), DerL P (fun _ => 0) 0 (fun _ _ _ => False) r a b →
        (r = 0 → a = 0 ∧ b = 1) ∧ (r = 1 → a = 2 ∧ b = 0) := by
      intro r a b hD
      rcases derL_inv2 P _ hD with ⟨hf, _⟩ | ⟨ρ', hρ', v, hd, hhd, hr, _, _, _, _⟩
      · rcases hf with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
        · subst h0; exact ⟨fun _ => ⟨h1, h2⟩, fun h => absurd h (by decide)⟩
        · subst h0; exact ⟨fun h => absurd h (by decide), fun _ => ⟨h1, h2⟩⟩
      · have e : ρ' = ρ := List.mem_singleton.mp hρ'
        subst e
        have e2 : hd = (2, 0, 2) := List.mem_singleton.mp hhd
        subst e2
        subst hr
        exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    rcases derL_inv2 P _ hD with ⟨hf, _⟩ | ⟨ρ', hρ', v, hd, hhd, hr, _, _, hlo, hk⟩
    · rcases hf with ⟨h0, _⟩ | ⟨h0, _⟩ <;> exact absurd h0 (by decide)
    · have e : ρ' = ρ := List.mem_singleton.mp hρ'
      subst e
      have h1 := (no _ _ _ (hk 0 0 1 hm1 rfl)).1 rfl
      have h2 := (no _ _ _ (hk 1 1 2 hm2 rfl)).2 rfl
      rw [h1.2] at h2
      exact absurd h2.1 (by decide)
