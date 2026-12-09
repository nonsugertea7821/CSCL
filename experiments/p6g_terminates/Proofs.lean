/- 実験 P6g 事前登録: 証明する命題。証明を書いたもの。命題の文は Statements.lean と同じ。
   Base.lean（実験P6 のコピー）の定義の上に置く。Mathlib は使わない。
   結果を見たあとで命題の文を変えるときは、理由を commit のメッセージに書き、元の文は消さない。 -/

/-- 単調に増える命題の列は、ある段から変わらない（真になるか、ずっと偽）。 -/
theorem prop_stab (G : Nat → Prop) (mono : ∀ n m, n ≤ m → G n → G m) :
    ∃ N, ∀ n, N ≤ n → (G n ↔ G N) := by
  by_cases h : ∃ m, G m
  · obtain ⟨m, hm⟩ := h
    exact ⟨m, fun n hn => ⟨fun _ => hm, fun _ => mono m n hn hm⟩⟩
  · exact ⟨0, fun n _ => ⟨fun g => absurd ⟨n, g⟩ h, fun g => absurd ⟨0, g⟩ h⟩⟩

/-- 一覧 U の文は、すべて、ある段から変わらない。 -/
theorem list_stab {β : Type u} (G : Nat → β → Prop) (mono : ∀ n m f, n ≤ m → G n f → G m f) :
    ∀ U : List β, ∃ N, ∀ n, N ≤ n → ∀ f ∈ U, (G n f ↔ G N f) := by
  intro U
  induction U with
  | nil => exact ⟨0, by simp⟩
  | cons f U ih =>
    obtain ⟨N1, h1⟩ := ih
    obtain ⟨N2, h2⟩ := prop_stab (fun n => G n f) (fun n m h => mono n m f h)
    refine ⟨max N1 N2, fun n hn g hg => ?_⟩
    have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have hM1 : N1 ≤ max N1 N2 := Nat.le_max_left _ _
    have hM2 : N2 ≤ max N1 N2 := Nat.le_max_right _ _
    rcases List.mem_cons.mp hg with rfl | hg'
    · exact (h2 n hn2).trans (h2 _ hM2).symm
    · exact (h1 n hn1 g hg').trans (h1 _ hM1 g hg').symm

/-- P6g: 文の全体が有限（すべての文が、ある一覧 U に載っている）なら、評価器の1層の繰り返しは、
    有限回で変わらなくなり、極限 closeK はその段の集まりと一致する。 -/
theorem P6g_terminates {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) (k : Nat)
    (F : Model α ι) (U : List (ι × α × α)) (hU : ∀ r a b, (r, a, b) ∈ U) :
    ∃ N, ∀ r a b, closeK P st k F r a b ↔ iter (stepK P st k) N F r a b := by
  obtain ⟨N, hN⟩ := list_stab (fun n (f : ι × α × α) => iter (stepK P st k) n F f.1 f.2.1 f.2.2)
    (fun n m f h hn => G_mono P st k F h hn) U
  refine ⟨N, fun r a b => ⟨?_, fun h => ⟨N, h⟩⟩⟩
  rintro ⟨n, hn⟩
  rcases Nat.lt_or_ge n N with h | h
  · exact G_mono P st k F (Nat.le_of_lt h) hn
  · exact (hN n h _ (hU r a b)).mp hn
