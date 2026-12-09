/- 実験 P6e 事前登録: 証明する命題。証明を書いたもの。命題の文は Statements.lean と同じ。
   Base.lean（実験P6 のコピー）の定義の上に置く。Mathlib は使わない。
   結果を見たあとで命題の文を変えるときは、理由を commit のメッセージに書き、元の文は消さない。 -/

/-- 規則の前提を G に当てて得られる、頭の層が k の文（stepK から、元の G を除いたもの）。 -/
def headOf {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) (k : Nat) (G : Model α ι) :
    Model α ι :=
  fun r a b =>
    ∃ ρ ∈ P.rules, ∃ v : Nat → α,
      (∀ r' x y, ALit.pos r' x y ∈ ρ.body → G r' (v x) (v y)) ∧
      (∀ r' x y, ALit.neg r' x y ∈ ρ.body → ¬ G r' (v x) (v y)) ∧
      ∃ h ∈ ρ.head, st h.1 = k ∧ r = h.1 ∧ a = v h.2.1 ∧ b = v h.2.2

/-- 上に加えて、肯定の前提のうち少なくとも1つが、増えた文 Δ に当たるもの（半素朴評価）。 -/
def headOfΔ {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) (k : Nat) (G Δ : Model α ι) :
    Model α ι :=
  fun r a b =>
    ∃ ρ ∈ P.rules, ∃ v : Nat → α,
      (∀ r' x y, ALit.pos r' x y ∈ ρ.body → G r' (v x) (v y)) ∧
      (∀ r' x y, ALit.neg r' x y ∈ ρ.body → ¬ G r' (v x) (v y)) ∧
      (∃ r' x y, ALit.pos r' x y ∈ ρ.body ∧ Δ r' (v x) (v y)) ∧
      ∃ h ∈ ρ.head, st h.1 = k ∧ r = h.1 ∧ a = v h.2.1 ∧ b = v h.2.2

/-- 型検査器 `evaluate` の1層の、半素朴評価の状態（F, Δ）。最初は、全部の前提で当てた新しい文を Δ とする。
    次からは、Δ を F に足し、足したあとの F で、Δ に当たる前提をもつ規則だけを当てて、F にない頭を新しい Δ とする。 -/
def sn {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) (k : Nat) (F0 : Model α ι) :
    Nat → Model α ι × Model α ι
  | 0 => (F0, fun r a b => ¬ F0 r a b ∧ headOf P st k F0 r a b)
  | n + 1 =>
    let F' : Model α ι := fun r a b => (sn P st k F0 n).1 r a b ∨ (sn P st k F0 n).2 r a b
    (F', fun r a b => ¬ F' r a b ∧ headOfΔ P st k F' (sn P st k F0 n).2 r a b)

theorem G_succ {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) (k : Nat) (F0 : Model α ι)
    (n : Nat) (r : ι) (a b : α) :
    iter (stepK P st k) (n + 1) F0 r a b ↔
      (iter (stepK P st k) n F0 r a b ∨ headOf P st k (iter (stepK P st k) n F0) r a b) := by
  rw [iter_succ']; exact Iff.rfl

/-- P6e: n 段目の半素朴評価の F は、naive 評価の n 段目と一致し、Δ は naive 評価の n+1 段目で
    新しく増えた文と一致する。したがって、半素朴評価の極限は、naive 評価の極限 `closeK` と一致する。 -/
theorem P6e_semi_naive {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) (k : Nat)
    (F0 : Model α ι) : ∀ n,
    (∀ r a b, (sn P st k F0 n).1 r a b ↔ iter (stepK P st k) n F0 r a b) ∧
    (∀ r a b, (sn P st k F0 n).2 r a b ↔
      (iter (stepK P st k) (n + 1) F0 r a b ∧ ¬ iter (stepK P st k) n F0 r a b)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun r a b => Iff.rfl, fun r a b => ?_⟩
    show (¬ F0 r a b ∧ headOf P st k F0 r a b) ↔ _
    rw [G_succ]
    constructor
    · rintro ⟨hn, hh⟩; exact ⟨Or.inr hh, hn⟩
    · rintro ⟨h | h, hn⟩
      · exact absurd h hn
      · exact ⟨hn, h⟩
  | succ n ih =>
    obtain ⟨ihF, ihΔ⟩ := ih
    have hF' : ∀ r a b, ((sn P st k F0 n).1 r a b ∨ (sn P st k F0 n).2 r a b) ↔
        iter (stepK P st k) (n + 1) F0 r a b := by
      intro r a b
      constructor
      · rintro (h | h)
        · exact G_mono P st k F0 (Nat.le_succ n) ((ihF r a b).mp h)
        · exact ((ihΔ r a b).mp h).1
      · intro h
        by_cases hn : iter (stepK P st k) n F0 r a b
        · exact Or.inl ((ihF r a b).mpr hn)
        · exact Or.inr ((ihΔ r a b).mpr ⟨h, hn⟩)
    refine ⟨fun r a b => hF' r a b, fun r a b => ?_⟩
    show (¬ ((sn P st k F0 n).1 r a b ∨ (sn P st k F0 n).2 r a b) ∧
      headOfΔ P st k (fun r a b => (sn P st k F0 n).1 r a b ∨ (sn P st k F0 n).2 r a b)
        (sn P st k F0 n).2 r a b) ↔ _
    rw [G_succ P st k F0 (n + 1) r a b]
    constructor
    · rintro ⟨hn, ρ, hρ, v, hp, hneg, _, hd, hh, hk, hr, ha, hb⟩
      refine ⟨Or.inr ⟨ρ, hρ, v, fun r' x y hm => (hF' _ _ _).mp (hp r' x y hm),
        fun r' x y hm hq => hneg r' x y hm ((hF' _ _ _).mpr hq), hd, hh, hk, hr, ha, hb⟩,
        fun g => hn ((hF' _ _ _).mpr g)⟩
    · rintro ⟨hG2 | hG2, hnG1⟩
      · exact absurd hG2 hnG1
      · obtain ⟨ρ, hρ, v, hp, hneg, hd, hh, hk, hr, ha, hb⟩ := hG2
        have hn : ¬ ((sn P st k F0 n).1 r a b ∨ (sn P st k F0 n).2 r a b) :=
          fun h => hnG1 ((hF' _ _ _).mp h)
        by_cases hex : ∃ r' x y, ALit.pos r' x y ∈ ρ.body ∧ (sn P st k F0 n).2 r' (v x) (v y)
        · exact ⟨hn, ρ, hρ, v, fun r' x y hm => (hF' _ _ _).mpr (hp r' x y hm),
            fun r' x y hm hq => hneg r' x y hm ((hF' _ _ _).mp hq), hex, hd, hh, hk, hr, ha, hb⟩
        · exfalso
          apply hnG1
          rw [G_succ P st k F0 n]
          refine Or.inr ⟨ρ, hρ, v, ?_, ?_, hd, hh, hk, hr, ha, hb⟩
          · intro r' x y hm
            by_cases hG : iter (stepK P st k) n F0 r' (v x) (v y)
            · exact hG
            · exact absurd ⟨r', x, y, hm, (ihΔ _ _ _).mpr ⟨hp r' x y hm, hG⟩⟩ hex
          · intro r' x y hm hG
            exact hneg r' x y hm (G_mono P st k F0 (Nat.le_succ n) hG)

theorem P6e_limit {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) (k : Nat)
    (F0 : Model α ι) (r : ι) (a b : α) :
    closeK P st k F0 r a b ↔ ∃ n, (sn P st k F0 n).1 r a b :=
  ⟨fun ⟨n, h⟩ => ⟨n, ((P6e_semi_naive P st k F0 n).1 r a b).mpr h⟩,
   fun ⟨n, h⟩ => ⟨n, ((P6e_semi_naive P st k F0 n).1 r a b).mp h⟩⟩
