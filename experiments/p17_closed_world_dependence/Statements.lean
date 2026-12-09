/- 実験 P17 事前登録: 証明する命題。証明はまだ書かない（sorry）。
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

/-- P17a（健全性）: 閉世界に依存しうる関係に入らない関係の、完全モデルの文は、一階の論理の帰結である
    （最初の事実と規則を満たす、どの解釈でも成り立つ）。 -/
theorem P17a_sound {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) (K : Nat)
    (hs : Strat P st) (hb : Bounded st K) (r : ι) (a b : α)
    (hr : ¬ Tainted P r) (h : lvl P st K r a b) :
    ∀ M : Model α ι, Models P M → M r a b := by
  sorry

/-- P17b（判定を弱められない）: 閉世界に依存しうる関係の文は、一階の論理の帰結とは限らない。
    反例: 否定を前提にもつ規則が導く関係。 -/
theorem P17b_needed :
    ∃ (P : Prog Unit Bool) (st : Bool → Nat) (K : Nat) (r : Bool) (a b : Unit),
      Strat P st ∧ Bounded st K ∧ Tainted P r ∧ lvl P st K r a b ∧
      ∃ M : Model Unit Bool, Models P M ∧ ¬ M r a b := by
  sorry
