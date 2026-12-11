/- 限界の確認 #78・#79・#80・#81・#84 の命題（事前登録）。 -/
namespace P6

/-! ## #78 有限の一覧の上の更新は、一覧の大きさ以内の段で変わらなくなる -/
/-- 文の集まり: 一覧 U（Fin n）の部分集合 -/
abbrev Set' (n : Nat) := Fin n → Bool

def iter {n : Nat} (step : Set' n → Set' n) (s0 : Set' n) : Nat → Set' n
  | 0 => s0
  | k + 1 => step (iter step s0 k)

theorem stabilizes_by_card (n : Nat) (step : Set' n → Set' n)
    (hinfl : ∀ s i, s i = true → step s i = true) (s0 : Set' n) :
    step (iter step s0 n) = iter step s0 n := by
  sorry

/-! ## #79 実装の更新関数とモデルの更新関数 -/
def iterate {α : Type} (f : α → α) : Nat → α → α
  | 0, a => a
  | k + 1, a => f (iterate f k a)

theorem iterates_eq_of_step_eq {α : Type} (f g : α → α) (h : ∀ a, f a = g a) (k : Nat) (a : α) :
    iterate f k a = iterate g k a := by
  sorry

theorem limits_agree_stages_differ :
    ∃ f g : Nat → Nat, iterate f 5 0 = iterate g 5 0 ∧ ∃ k, iterate f k 0 ≠ iterate g k 0 := by
  sorry

/-! ## #80 Tainted は必要条件でない -/
/-- 規則: 頭の原子、肯定の前提、否定の前提（原子は番号） -/
structure Rule where
  head : Nat
  pos : List Nat
  neg : List Nat

/-- 閉世界に依存しうる: 否定の前提をもつ規則が頭に持つ原子（直接の場合） -/
def Tainted (prog : List Rule) (a : Nat) : Prop := ∃ r ∈ prog, r.head = a ∧ r.neg ≠ []

/-- 一階の論理のモデル: すべての規則を満たす解釈（原子の真偽） -/
def Models (prog : List Rule) (I : Nat → Prop) : Prop :=
  ∀ r ∈ prog, (∀ p ∈ r.pos, I p) → (∀ q ∈ r.neg, ¬ I q) → I r.head

/-- 帰結: 事実 facts を含むすべてのモデルで真 -/
def Entails (prog : List Rule) (facts : List Nat) (a : Nat) : Prop :=
  ∀ I : Nat → Prop, Models prog I → (∀ f ∈ facts, I f) → I a

theorem tainted_not_necessary :
    ∃ (prog : List Rule) (facts : List Nat) (a : Nat), Tainted prog a ∧ Entails prog facts a := by
  sorry

/-! ## #81 該当数 -/
def coverage {α : Type} (p : α → Bool) (rs : List α) : Nat := rs.countP p

theorem coverage_eq_of_agree {α : Type} (p q : α → Bool) (rs : List α)
    (h : ∀ r ∈ rs, p r = q r) : coverage p rs = coverage q rs := by
  sorry

theorem coverage_differs :
    ∃ (p q : Nat → Bool) (rs : List Nat), (∀ r ∈ rs.tail, p r = q r) ∧ coverage p rs ≠ coverage q rs := by
  sorry

/-! ## #84 持ち上げ -/
/-- 類の大きさ m の中に、k 個の互いに ≠ の変数を別々の元に割り当てる -/
def Liftable (k m : Nat) : Prop := ∃ f : Fin k → Fin m, ∀ i j, i ≠ j → f i ≠ f j

theorem liftable_iff (k m : Nat) : Liftable k m ↔ k ≤ m := by
  sorry

end P6
