/- 実験Q 事前登録: 証明する命題（形式化した文）。証明はまだ書かない（sorry）。
   結果を見たあとで、命題の文を変えるときは、理由を commit のメッセージに書き、元の文は消さない。
   Mathlib は使わない（Lean の標準ライブラリのみ）。 -/

universe u

/-- 関係の名前の型 ι、要素の型 α 上の解釈（2項の関係）。 -/
abbrev Model (α : Type u) (ι : Type) := ι → α → α → Prop

/-- 同値 s の下で、関係 R を各引数で閉じたもの（実験P の eq_R）。 -/
def eqView {α : Type u} (s : Setoid α) (R : α → α → Prop) : α → α → Prop :=
  fun x y => ∃ x' y', R x' y' ∧ s.r x x' ∧ s.r y y'

/-- 置換可能性: 同値な要素を、各引数で入れ替えても、関係が変わらない。 -/
def Subst {α : Type u} (s : Setoid α) (R : α → α → Prop) : Prop :=
  ∀ x x' y y', s.r x x' → s.r y y' → R x y → R x' y'

/-- 併合した世界: 要素を同値類にし、類の間の関係は、代表のどれかが関係すること。 -/
def quotModel {α : Type u} {ι : Type} (s : Setoid α) (M : Model α ι) : Model (Quotient s) ι :=
  fun r a b => ∃ x y, Quotient.mk s x = a ∧ Quotient.mk s y = b ∧ M r x y

/-- 規則の言語の断片。変数は番号。原子は2項。 -/
inductive Lit (ι : Type) where
  | pos (r : ι) (x y : Nat)          -- r(x,y)
  | neg (r : ι) (x y : Nat)          -- ¬r(x,y)（書かれていない）
  | neq (x y : Nat)                  -- same の否定（x ≠ y）
  | cntLe (r : ι) (x : Nat) (n : Nat) -- r(x,·) を満たす相手が n 個以下

structure Rule (ι : Type) where
  body : List (Lit ι)
  head : List (ι × Nat × Nat)        -- 導く（または求める）文。肯定のみ

def Lit.holds {α : Type u} {ι : Type} (M : Model α ι) (v : Nat → α) : Lit ι → Prop
  | .pos r x y => M r (v x) (v y)
  | .neg r x y => ¬ M r (v x) (v y)
  | .neq x y => v x ≠ v y
  | .cntLe r x n => ¬ ∃ l : List α, l.Nodup ∧ l.length = n + 1 ∧ ∀ y ∈ l, M r (v x) y

/-- 規則が成り立つ: 前提を満たす束縛では、頭の文がすべて成り立つ。 -/
def Rule.holds {α : Type u} {ι : Type} (M : Model α ι) (ρ : Rule ι) : Prop :=
  ∀ v : Nat → α, (∀ l ∈ ρ.body, l.holds M v) → ∀ h ∈ ρ.head, M h.1 (v h.2.1) (v h.2.2)

/-- 否定・≠・個数の限定を使わない、肯定の前提だけの規則。 -/
def Rule.positive {ι : Type} (ρ : Rule ι) : Prop := ∀ l ∈ ρ.body, ∃ r x y, l = Lit.pos r x y

/-- 原子の否定までを許す規則（個数の限定と ≠ を使わない）。 -/
def Rule.atomic {ι : Type} (ρ : Rule ι) : Prop :=
  ∀ l ∈ ρ.body, (∃ r x y, l = Lit.pos r x y) ∨ (∃ r x y, l = Lit.neg r x y)

/-- S1a: 元の関係は、eqView に含まれる。 -/
theorem S1_extends {α : Type u} (s : Setoid α) (R : α → α → Prop) :
    ∀ x y, R x y → eqView s R x y := by sorry

/-- S1b: eqView は置換可能性を満たす。 -/
theorem S1_subst {α : Type u} (s : Setoid α) (R : α → α → Prop) : Subst s (eqView s R) := by sorry

/-- S1c: eqView は、R を含み置換可能性を満たす関係のうち、最小である。 -/
theorem S1_least {α : Type u} (s : Setoid α) (R S : α → α → Prop) :
    (∀ x y, R x y → S x y) → Subst s S → ∀ x y, eqView s R x y → S x y := by sorry

/-- S1d: 併合した世界の関係は、eqView を類に落としたもの。 -/
theorem S1_quot {α : Type u} {ι : Type} (s : Setoid α) (M : Model α ι) (r : ι) (x y : α) :
    quotModel s M r (Quotient.mk s x) (Quotient.mk s y) ↔ eqView s (M r) x y := by sorry

/-- S2: すべての関係が置換可能性を満たす世界では、原子の否定までを使う規則は、併合の前後で成り立ちが変わらない。 -/
theorem S2_preserved {α : Type u} {ι : Type} (s : Setoid α) (M : Model α ι)
    (hsub : ∀ r, Subst s (M r)) (ρ : Rule ι) (hρ : ρ.atomic) :
    ρ.holds M ↔ ρ.holds (quotModel s M) := by sorry

/-- S3: 置換可能性の仮定がないと、肯定の前提だけの規則でも、併合で成り立たなくなる例がある。 -/
theorem S3_counter_positive :
    ∃ (s : Setoid Nat) (M : Model Nat Nat) (ρ : Rule Nat),
      ρ.positive ∧ ρ.holds M ∧ ¬ ρ.holds (quotModel s M) := by sorry

/-- S4a: 置換可能性を満たす世界でも、≠ を使う規則は、併合の前後で成り立ちが変わりうる。 -/
theorem S4_counter_neq :
    ∃ (s : Setoid Nat) (M : Model Nat Nat) (ρ : Rule Nat),
      (∀ r, Subst s (M r)) ∧ (¬ (ρ.holds M ↔ ρ.holds (quotModel s M))) ∧ (∀ l ∈ ρ.body, (∃ r x y, l = Lit.pos r x y) ∨ (∃ x y, l = Lit.neq x y)) := by sorry

/-- S4b: 置換可能性を満たす世界でも、個数の限定を使う規則は、併合の前後で成り立ちが変わりうる。 -/
theorem S4_counter_count :
    ∃ (s : Setoid Nat) (M : Model Nat Nat) (ρ : Rule Nat),
      (∀ r, Subst s (M r)) ∧ (¬ (ρ.holds M ↔ ρ.holds (quotModel s M))) ∧ (∀ l ∈ ρ.body, (∃ r x y, l = Lit.pos r x y) ∨ (∃ r x n, l = Lit.cntLe r x n)) := by sorry
