/- 実験 P17 事前登録: 証明する命題。証明を書いたもの。命題の文は Statements.lean と同じ。
   Base.lean（実験P6 のコピー）の定義の上に置く。Mathlib は使わない。
   結果を見たあとで命題の文を変えるときは、理由を commit のメッセージに書き、元の文は消さない。 -/

/-- 一階の論理でのモデル: 最初の事実と、すべての規則（前提の否定は、そのモデルでの否定）を満たす解釈。 -/
def Models {α : Type u} {ι : Type} (P : Prog α ι) (M : Model α ι) : Prop :=
  (∀ r a b, P.facts r a b → M r a b) ∧
  ∀ ρ ∈ P.rules, ∀ v : Nat → α,
    (∀ r x y, ALit.pos r x y ∈ ρ.body → M r (v x) (v y)) →
    (∀ r x y, ALit.neg r x y ∈ ρ.body → ¬ M r (v x) (v y)) →
    ∀ h ∈ ρ.head, M h.1 (v h.2.1) (v h.2.2)

/-- 閉世界に依存しうる関係: 否定の前提をもつ規則が導く関係と、その関係を肯定の前提に使う規則が導く関係。
    規則の形だけから決まる（世界を見ない）。 -/
inductive Tainted {α : Type u} {ι : Type} (P : Prog α ι) : ι → Prop
  | viaNeg (ρ : ARule ι) (hρ : ρ ∈ P.rules) (h : ι × Nat × Nat) (hh : h ∈ ρ.head)
      (r : ι) (x y : Nat) (hm : ALit.neg r x y ∈ ρ.body) : Tainted P h.1
  | viaPos (ρ : ARule ι) (hρ : ρ ∈ P.rules) (h : ι × Nat × Nat) (hh : h ∈ ρ.head)
      (r : ι) (x y : Nat) (hm : ALit.pos r x y ∈ ρ.body) (ht : Tainted P r) : Tainted P h.1

theorem derL_inv {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) {k : Nat} {Lo : Model α ι}
    {r : ι} {a b : α} (h : DerL P st k Lo r a b) :
    (P.facts r a b ∧ st r = k) ∨ ∃ ρ ∈ P.rules, ∃ h ∈ ρ.head, r = h.1 ∧ st h.1 = k := by
  cases h with
  | base hf hk => exact Or.inl ⟨hf, hk⟩
  | rule ρ hρ v _ _ _ hd hh hk => exact Or.inr ⟨ρ, hρ, hd, hh, rfl, hk⟩

/-- P17a（健全性）: 閉世界に依存しうる関係に入らない関係の、完全モデルの文は、一階の論理の帰結である
    （最初の事実と規則を満たす、どの解釈でも成り立つ）。 -/
theorem P17a_sound {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) (K : Nat)
    (hs : Strat P st) (hb : Bounded st K) (r : ι) (a b : α)
    (hr : ¬ Tainted P r) (h : lvl P st K r a b) :
    ∀ M : Model α ι, Models P M → M r a b := by
  intro M hM
  have hD := (P6a_stable P st K hs hb r a b).mp h
  have key : ∀ r a b, Der (lvl P st K) P r a b → ¬ Tainted P r → M r a b := by
    intro r a b hd
    induction hd with
    | base hf => intro _; exact hM.1 _ _ _ hf
    | rule ρ hρ v hpos hneg hd' hh ih =>
      intro ht
      exact hM.2 ρ hρ v
        (fun r' x y hm => ih r' x y hm (fun tr => ht (Tainted.viaPos ρ hρ hd' hh r' x y hm tr)))
        (fun r' x y hm _ => ht (Tainted.viaNeg ρ hρ hd' hh r' x y hm)) hd' hh
  exact key r a b hD hr

/-- P17b（判定を弱められない）: 閉世界に依存しうる関係の文は、一階の論理の帰結とは限らない。
    反例: 否定を前提にもつ規則が導く関係。 -/
theorem P17b_needed :
    ∃ (P : Prog Unit Bool) (st : Bool → Nat) (K : Nat) (r : Bool) (a b : Unit),
      Strat P st ∧ Bounded st K ∧ Tainted P r ∧ lvl P st K r a b ∧
      ∃ M : Model Unit Bool, Models P M ∧ ¬ M r a b := by
  let ρ : ARule Bool := ⟨[ALit.neg false 0 0], [(true, 0, 0)]⟩
  let P : Prog Unit Bool := ⟨[ρ], fun _ _ _ => False⟩
  let st : Bool → Nat := fun b => if b then 1 else 0
  have hρ : ρ ∈ P.rules := List.mem_singleton_self _
  have hh : ((true, 0, 0) : Bool × Nat × Nat) ∈ ρ.head := List.mem_singleton_self _
  have hm : ALit.neg false 0 0 ∈ ρ.body := List.mem_singleton_self _
  refine ⟨P, st, 1, true, (), (), ?_, ?_, Tainted.viaNeg ρ hρ _ hh false 0 0 hm, ?_, ?_⟩
  · intro ρ' hρ' h hh'
    have e : ρ' = ρ := List.mem_singleton.mp hρ'
    subst e
    have e2 : h = (true, 0, 0) := List.mem_singleton.mp hh'
    subst e2
    refine ⟨?_, ?_⟩
    · intro r x y hm'; simp [ρ] at hm'
    · intro r x y hm'
      simp [ρ] at hm'
      obtain ⟨rfl, _, _⟩ := hm'
      simp [st]
  · intro r; cases r <;> simp [st]
  · refine Or.inr (DerL.rule ρ hρ (fun _ => ()) ?_ ?_ ?_ _ hh rfl)
    · intro r x y hm' _; simp [ρ] at hm'
    · intro r x y hm' _; simp [ρ] at hm'
    · intro r x y hm' hl
      simp [ρ] at hm'
      obtain ⟨rfl, _, _⟩ := hm'
      rcases derL_inv P st hl with ⟨hf, _⟩ | ⟨ρ', hρ', h', hh', he, _⟩
      · exact hf
      · have e : ρ' = ρ := List.mem_singleton.mp hρ'
        subst e
        have e2 : h' = (true, 0, 0) := List.mem_singleton.mp hh'
        subst e2
        simp at he
  · refine ⟨fun r _ _ => r = false, ⟨fun _ _ _ hf => hf.elim, ?_⟩, ?_⟩
    · intro ρ' hρ' v _ hn h hh'
      have e : ρ' = ρ := List.mem_singleton.mp hρ'
      subst e
      exact absurd rfl (hn false 0 0 hm)
    · simp
