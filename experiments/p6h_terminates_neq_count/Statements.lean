/- 実験 P6h-b の命題（事前登録）。定義は実験 P6h-a の Statements.lean と同じ（≠・個数の限定を stepK に含む）。Mathlib は使わない。
   結果を見たあとで命題の文を変えるときは、理由を commit のメッセージに書き、元の文は消さない。 -/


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



/-- P6h-b（P6g の拡張）: 文の全体が有限（すべての文が、ある一覧 U に載っている）なら、≠・個数の限定を含む規則でも、
    評価器の1層の繰り返しは有限回で変わらなくなり、極限 closeK はその段の集まりと一致する。 -/
theorem P6h_terminates {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) (k : Nat)
    (F : Model α ι) (U : List (ι × α × α)) (hU : ∀ r a b, (r, a, b) ∈ U) :
    ∃ N, ∀ r a b, closeK P st k F r a b ↔ iter (stepK P st k) N F r a b := by
  sorry
