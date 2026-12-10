/-! 実験AE: 軸の必要性・非同一視の主張（事前登録。証明は後の commit） -/

structure Expr where
  rest : Nat
  ax : Nat → Option Nat

def strip (A : Nat) (e : Expr) : Expr :=
  { e with ax := fun a => if a = A then none else e.ax a }

/-- A を除くと、いま別の2つのノードが同じ式になる。 -/
def Necessary (W : List Expr) (A : Nat) : Prop :=
  ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ strip A x = strip A y

/-- 軸 A の値を、値の対応 f を通して軸 B に移す（B の値があれば B を優先）。 -/
def merge (A B : Nat) (f : Nat → Nat) (e : Expr) : Expr :=
  { e with ax := fun a =>
      if a = A then none
      else if a = B then (match e.ax B with
        | some v => some v
        | none => (e.ax A).map f)
      else e.ax a }

/-- A を B に移すと、いま別の2つのノードが同じ式になる。 -/
def Collides (W : List Expr) (A B : Nat) (f : Nat → Nat) : Prop :=
  ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ merge A B f x = merge A B f y

-- 1.
theorem necessary_uses (W : List Expr) (A : Nat) :
    Necessary W A → ∃ x ∈ W, x.ax A ≠ none := by sorry

-- 2.
theorem not_necessary_of_unused (W : List Expr) (A : Nat)
    (h : ∀ x ∈ W, x.ax A = none) : ¬ Necessary W A := by sorry

theorem not_necessary_nil (A : Nat) : ¬ Necessary [] A := by sorry

-- 3.
theorem necessary_mono (W W' : List Expr) (A : Nat)
    (h : ∀ x ∈ W, x ∈ W') : Necessary W A → Necessary W' A := by sorry

-- 4.
theorem no_collision_of_unused (W : List Expr) (A B : Nat) (f : Nat → Nat)
    (h : ∀ x ∈ W, x.ax A = none) : ¬ Collides W A B f := by sorry

-- 5.
theorem collides_uses (W : List Expr) (A B : Nat) (f : Nat → Nat)
    (hf : Function.Injective f) :
    Collides W A B f → (∃ x ∈ W, x.ax A ≠ none) ∧ (∃ x ∈ W, x.ax B ≠ none) := by sorry

-- 6. 具体例。軸の番号: truth = 0、model = 1。値: false = 0、true = 1、perfect = 0、stable = 1。
def closedW : Expr := ⟨1, fun a => if a = 0 then some 0 else none⟩
def perfectW : Expr := ⟨1, fun a => if a = 1 then some 0 else none⟩
def stableW : Expr := ⟨1, fun a => if a = 1 then some 1 else none⟩
def modelWorld : List Expr := [closedW, perfectW, stableW]

theorem model_necessary : Necessary modelWorld 1 := by sorry

theorem model_not_truth (f : Nat → Nat)
    (h0 : f 0 = 0 ∨ f 0 = 1) (h1 : f 1 = 0 ∨ f 1 = 1) (hne : f 0 ≠ f 1) :
    Collides modelWorld 1 0 f := by sorry
