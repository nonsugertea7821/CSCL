/- 実験 P10 事前登録: 証明する命題。証明はまだ書かない（sorry）。
   実験Q・R と同じ `Lit`・`Rule`・`Rule.holds`（規則を含意として読んだ成り立ち）を使う。Mathlib は使わない。
   結果を見たあとで命題の文を変えるときは、理由を commit のメッセージに書き、元の文は消さない。 -/

universe u

abbrev Model (α : Type u) (ι : Type) := ι → α → α → Prop

inductive Lit (ι : Type) where
  | pos (r : ι) (x y : Nat)
  | neg (r : ι) (x y : Nat)
  | neq (x y : Nat)
  | cntLe (r : ι) (x : Nat) (n : Nat)

structure Rule (ι : Type) where
  body : List (Lit ι)
  head : List (ι × Nat × Nat)

def Lit.holds {α : Type u} {ι : Type} (M : Model α ι) (v : Nat → α) : Lit ι → Prop
  | .pos r x y => M r (v x) (v y)
  | .neg r x y => ¬ M r (v x) (v y)
  | .neq x y => v x ≠ v y
  | .cntLe r x n => ¬ ∃ l : List α, l.Nodup ∧ l.length = n + 1 ∧ ∀ y ∈ l, M r (v x) y

def Rule.holds {α : Type u} {ι : Type} (M : Model α ι) (ρ : Rule ι) : Prop :=
  ∀ v : Nat → α, (∀ l ∈ ρ.body, l.holds M v) → ∀ h ∈ ρ.head, M h.1 (v h.2.1) (v h.2.2)

/-- 文が mention する変数（個数の限定の n は数なので、変数は x だけ）。 -/
def Lit.mentions {ι : Type} : Lit ι → Nat → Prop
  | .pos _ x y, n => n = x ∨ n = y
  | .neg _ x y, n => n = x ∨ n = y
  | .neq x y, n => n = x ∨ n = y
  | .cntLe _ x _, n => n = x

/-- 規則に現れる変数（前提と頭）。 -/
def Rule.vars {ι : Type} (ρ : Rule ι) (n : Nat) : Prop :=
  (∃ l ∈ ρ.body, l.mentions n) ∨ ∃ h ∈ ρ.head, n = h.2.1 ∨ n = h.2.2

/-- 変数の範囲が肯定の前提で限られている規則（range-restricted）:
    規則に現れる各変数が、肯定の原子の前提のどれかに現れる。 -/
def Rule.safe {ι : Type} (ρ : Rule ι) : Prop :=
  ∀ n, ρ.vars n → ∃ r x y, Lit.pos r x y ∈ ρ.body ∧ (n = x ∨ n = y)

/-- 参照されない要素: どの関係の文にも、始点にも終点にも現れない。 -/
def Unref {α : Type u} {ι : Type} (M : Model α ι) (e : α) : Prop :=
  ∀ r x, ¬ M r e x ∧ ¬ M r x e

/-- 要素 e を消した世界。 -/
def restrict {α : Type u} {ι : Type} (M : Model α ι) (e : α) : Model {x : α // x ≠ e} ι :=
  fun r a b => M r a.1 b.1

/-- P10: 参照されない要素を消しても、変数の範囲が肯定の前提で限られている規則の成り立ちは変わらない。
    否定・≠・個数の限定の前提をもつ規則でも成り立つ（変数の範囲の条件だけを使う）。 -/
theorem P10_remove {α : Type u} {ι : Type} (M : Model α ι) (e : α) (hu : Unref M e)
    (ρ : Rule ι) (hs : ρ.safe) : ρ.holds M ↔ ρ.holds (restrict M e) := by
  sorry

/-- P10b: 条件を外せない。変数の範囲が肯定の前提で限られていない規則（前提が否定だけ）では、
    参照されない要素を消すと、成り立ちが変わりうる。 -/
theorem P10b_needs_safe :
    ∃ (M : Model Bool Bool) (e : Bool) (ρ : Rule Bool), Unref M e ∧ ¬ ρ.safe ∧
      ¬ ρ.holds M ∧ ρ.holds (restrict M e) := by
  sorry
