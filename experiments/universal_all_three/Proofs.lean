/- 全称の概念として案 A・B・C が同時に成り立つ形の有無（#229）。証明（命題は事前登録のまま）。 -/
namespace AllThree

inductive Obj
  | ind (n : Nat) | rel (n : Nat) | pos (n : Nat) | law (n : Nat)
  | fact (r : Nat) (x y : Obj)
  deriving DecidableEq

abbrev World := Obj → Prop

def preRel : Nat := 0
def headRel : Nat := 1
def inclRel : Nat := 2

/-- 案 A（関係の個体を変数にした全称法則）・案 B（事実の個体）・案 C（法則の構造の事実から宣言を導く法則）を、1 つの世界の上で当てはめる閉包。 -/
inductive Clo (base : World) : World
  | base f : base f → Clo base f
  | decl n r s : Clo base (.fact preRel (.law n) (.rel r)) → Clo base (.fact headRel (.law n) (.rel s)) → Clo base (.fact inclRel (.rel r) (.rel s))
  | incl r s x y : Clo base (.fact inclRel (.rel r) (.rel s)) → Clo base (.fact r x y) → Clo base (.fact s x y)

/-- 閉じている: 2 本の法則の頭が、前提の成り立つ世界に入る。 -/
def Closed (base W : World) : Prop :=
  (∀ f, base f → W f) ∧
  (∀ n r s, W (.fact preRel (.law n) (.rel r)) → W (.fact headRel (.law n) (.rel s)) → W (.fact inclRel (.rel r) (.rel s))) ∧
  (∀ r s x y, W (.fact inclRel (.rel r) (.rel s)) → W (.fact r x y) → W (.fact s x y))

/-- 1. 最小の閉じた世界。 -/
theorem closed (base : World) : Closed base (Clo base) :=
  ⟨fun f h => Clo.base f h, fun n r s h1 h2 => Clo.decl n r s h1 h2, fun r s x y h1 h2 => Clo.incl r s x y h1 h2⟩
theorem least (base W : World) (h : Closed base W) : ∀ f, Clo base f → W f := by
  intro f hf
  induction hf with
  | base f hb => exact h.1 f hb
  | decl n r s _ _ ih1 ih2 => exact h.2.1 n r s ih1 ih2
  | incl r s x y _ _ ih1 ih2 => exact h.2.2 r s x y ih1 ih2

/-- 2. 法則の上の法則が導いた宣言が、構造の事実（法則についての事実）の入力になる。
基礎: 法則 1 は前提 7 → 頭 3 の包含。法則 2 は前提 8 → 頭 0（preRel。構造の事実の関係）の包含。法則 2 の構造の事実から導いた宣言 `incl(8, 0)` が、関係 8 の事実 `8(law 1, rel 7)` を、構造の事実 `0(law 1, rel 7)` に変える。 -/
def base2 : World := fun f =>
  f = .fact preRel (.law 2) (.rel 8) ∨ f = .fact headRel (.law 2) (.rel preRel) ∨
  f = .fact 8 (.law 1) (.rel 7) ∨ f = .fact headRel (.law 1) (.rel 3)
theorem reflexive : Clo base2 (.fact inclRel (.rel 7) (.rel 3)) := by
  have hd : Clo base2 (.fact inclRel (.rel 8) (.rel 0)) :=
    Clo.decl 2 8 0 (Clo.base _ (Or.inl rfl)) (Clo.base _ (Or.inr (Or.inl rfl)))
  have hp : Clo base2 (.fact preRel (.law 1) (.rel 7)) :=
    Clo.incl 8 0 (.law 1) (.rel 7) hd (Clo.base _ (Or.inr (Or.inr (Or.inl rfl))))
  exact Clo.decl 1 7 3 hp (Clo.base _ (Or.inr (Or.inr (Or.inr rfl))))

/-- 3. 関係を変数にした書き方と、事実を個体にした書き方は、同じ集合を導く（#161）。 -/
def toWorld (H : Nat → Obj → Obj → Prop) : World := fun f => ∃ r x y, f = .fact r x y ∧ H r x y
theorem adequacy (H : Nat → Obj → Obj → Prop) (r : Nat) (x y : Obj) : toWorld H (.fact r x y) ↔ H r x y := by
  constructor
  · rintro ⟨r', x', y', h, hH⟩
    injection h with h1 h2 h3
    subst h1; subst h2; subst h3
    exact hH
  · intro h
    exact ⟨r, x, y, rfl, h⟩

/-- 4. 構造の事実から、宣言が導かれる。 -/
theorem decl_from_structure (base : World) (n r s : Nat)
    (h1 : base (.fact preRel (.law n) (.rel r))) (h2 : base (.fact headRel (.law n) (.rel s))) :
    Clo base (.fact inclRel (.rel r) (.rel s)) :=
  Clo.decl n r s (Clo.base _ h1) (Clo.base _ h2)

/-- 5. 否定を全関係にわたって無制限に使う全称法則（`s(x,y) ← ¬r(x,y)`、r・s は全関係。基礎の事実は空）には、支持された完全モデルが存在しない。 -/
def stepNeg (W : World) : World := fun f => ∃ r x y, f = .fact r x y ∧ ¬ W (.fact r x y)
theorem unrestricted_negation_no_model : ¬ ∃ W : World, ∀ f, W f ↔ stepNeg W f := by
  rintro ⟨W, h⟩
  have key := h (.fact 0 (.ind 0) (.ind 0))
  by_cases hw : W (.fact 0 (.ind 0) (.ind 0))
  · obtain ⟨r, x, y, he, hn⟩ := key.mp hw
    injection he with h1 h2 h3
    subst h1; subst h2; subst h3
    exact hn hw
  · exact hw (key.mpr ⟨0, .ind 0, .ind 0, rfl, hw⟩)

/-- 6. 関係に層を付け、否定を下の層の関係に限ると、支持された完全モデルが存在する（具体例: 関係 10 は層 0 で事実なし、関係 11 は層 1 で `11(x,y) ← ¬10(x,y)`）。 -/
def stepStrat (W : World) : World := fun f => ∃ x y, f = .fact 11 x y ∧ ¬ W (.fact 10 x y)
theorem stratified_model : ∃ W : World, ∀ f, W f ↔ stepStrat W f := by
  refine ⟨fun f => ∃ x y, f = .fact 11 x y, fun f => ?_⟩
  constructor
  · rintro ⟨x, y, rfl⟩
    refine ⟨x, y, rfl, ?_⟩
    rintro ⟨a, b, h⟩
    injection h with h1
    omega
  · rintro ⟨x, y, rfl, _⟩
    exact ⟨x, y, rfl⟩

end AllThree
