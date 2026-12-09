/- 実験 P6 事前登録: 証明する命題（形式化した文）。証明はまだ書かない（sorry）。
   結果を見たあとで、命題の文を変えるときは、理由を commit のメッセージに書き、元の文は消さない。
   Mathlib は使わない（Lean の標準ライブラリのみ）。 -/

universe u

/-- 関係の名前の型 ι、要素の型 α 上の解釈（2項の関係）。実験Q・R と同じ。 -/
abbrev Model (α : Type u) (ι : Type) := ι → α → α → Prop

/-- 前提の文。肯定の原子と、原子の否定だけ（≠・same・個数の限定は、この実験の範囲外）。 -/
inductive ALit (ι : Type) where
  | pos (r : ι) (x y : Nat)
  | neg (r : ι) (x y : Nat)

structure ARule (ι : Type) where
  body : List (ALit ι)
  head : List (ι × Nat × Nat)        -- 導く文。肯定のみ

/-- 規則の集まりと、最初から成り立つ文（型検査器の F）。 -/
structure Prog (α : Type u) (ι : Type) where
  rules : List (ARule ι)
  facts : Model α ι

/-- M を否定の判定に使い、肯定の前提は導出で積み上げる導出。 -/
inductive Der {α : Type u} {ι : Type} (M : Model α ι) (P : Prog α ι) : Model α ι
  | base {r a b} : P.facts r a b → Der M P r a b
  | rule (ρ : ARule ι) (hρ : ρ ∈ P.rules) (v : Nat → α)
      (hpos : ∀ r x y, ALit.pos r x y ∈ ρ.body → Der M P r (v x) (v y))
      (hneg : ∀ r x y, ALit.neg r x y ∈ ρ.body → ¬ M r (v x) (v y))
      (h : ι × Nat × Nat) (hh : h ∈ ρ.head) : Der M P h.1 (v h.2.1) (v h.2.2)

/-- 安定モデル: M の文は、M を否定の判定に使った導出で得られる文と一致する。 -/
def Stable {α : Type u} {ι : Type} (P : Prog α ι) (M : Model α ι) : Prop :=
  ∀ r a b, M r a b ↔ Der M P r a b

/-- 層の割り当て: 導く関係は、肯定の前提の関係以上、否定の前提の関係より後の層。 -/
def Strat {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) : Prop :=
  ∀ ρ ∈ P.rules, ∀ h ∈ ρ.head,
    (∀ r x y, ALit.pos r x y ∈ ρ.body → st r ≤ st h.1) ∧
    (∀ r x y, ALit.neg r x y ∈ ρ.body → st r < st h.1)

def Bounded {ι : Type} (st : ι → Nat) (K : Nat) : Prop := ∀ r, st r ≤ K

/-- 第 k 層の導出。k より前の層の文 Lo は、否定の判定と、前提の肯定に使う。 -/
inductive DerL {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) (k : Nat) (Lo : Model α ι) :
    Model α ι
  | base {r a b} : P.facts r a b → st r = k → DerL P st k Lo r a b
  | rule (ρ : ARule ι) (hρ : ρ ∈ P.rules) (v : Nat → α)
      (hposLo : ∀ r x y, ALit.pos r x y ∈ ρ.body → st r < k → Lo r (v x) (v y))
      (hposK : ∀ r x y, ALit.pos r x y ∈ ρ.body → st r = k → DerL P st k Lo r (v x) (v y))
      (hneg : ∀ r x y, ALit.neg r x y ∈ ρ.body → ¬ Lo r (v x) (v y))
      (h : ι × Nat × Nat) (hh : h ∈ ρ.head) (hk : st h.1 = k) :
      DerL P st k Lo h.1 (v h.2.1) (v h.2.2)

/-- 層 0..k までの完全モデル（型検査器の evaluate が層ごとに足して閉じるもの）。 -/
def lvl {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) : Nat → Model α ι
  | 0 => DerL P st 0 (fun _ _ _ => False)
  | k + 1 => fun r a b => lvl P st k r a b ∨ DerL P st (k + 1) (lvl P st k) r a b

/-- P6a: 層の割り当てが正しければ、層ごとの完全モデルは安定モデルである。 -/
theorem P6a_stable {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) (K : Nat)
    (hs : Strat P st) (hb : Bounded st K) : Stable P (lvl P st K) := by
  sorry

/-- P6b: 層の割り当てが正しければ、安定モデルは層ごとの完全モデルに限られる（一意）。 -/
theorem P6b_unique {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) (K : Nat)
    (hs : Strat P st) (hb : Bounded st K) (M : Model α ι) (hM : Stable P M) :
    M = lvl P st K := by
  sorry

/-- P6c: 層の割り当てによらない。 -/
theorem P6c_indep {α : Type u} {ι : Type} (P : Prog α ι) (st₁ st₂ : ι → Nat) (K₁ K₂ : Nat)
    (h₁ : Strat P st₁) (h₂ : Strat P st₂) (b₁ : Bounded st₁ K₁) (b₂ : Bounded st₂ K₂) :
    lvl P st₁ K₁ = lvl P st₂ K₂ := by
  sorry

/- ---- P6d の命題（P6a〜c を証明したあとに、別の commit で追加）----
   型検査器 `evaluate` を形式化した評価器。層ごとに、規則の前提を今の F に当てて頭の文を足すことを、
   増えなくなるまで繰り返す（naive 評価。Python の半素朴評価（増えた文だけを使う）は、同じ閉包を
   速く求める最適化で、その一致は P6d に含めない）。層は 0 から K まで順に処理する
   （Python は、頭がある層だけを昇順に処理する。頭のない層では F は変わらないので、同じ）。
   最初の F には、全部の層の関係の事実が入っている（Python と同じ）。 -/

/-- 第 k 層の1段: 頭の層が k の規則を、今の F に当てて、頭の文を足す。 -/
def stepK {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) (k : Nat) (F : Model α ι) :
    Model α ι :=
  fun r a b => F r a b ∨
    ∃ ρ ∈ P.rules, ∃ v : Nat → α,
      (∀ r' x y, ALit.pos r' x y ∈ ρ.body → F r' (v x) (v y)) ∧
      (∀ r' x y, ALit.neg r' x y ∈ ρ.body → ¬ F r' (v x) (v y)) ∧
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

/-- P6d: 評価器は、層ごとの完全モデルを計算する。 -/
theorem P6d_eval {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) (K : Nat)
    (hs : Strat P st) (hb : Bounded st K) : evalLvl P st K = lvl P st K := by
  sorry
