/- #230・#231（事前登録の追加。命題だけ。証明は `sorry`）。定義は `Statements.lean` と同じものを写した。 -/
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

end AllThree
open AllThree

namespace AllThree2
def compRel : Nat := 3

/-- #230: 合成の型を足した体系。宣言 `compRel(rel r, compRel(rel s, rel t))`（入れ子の事実の個体）と、`r(x,z) ∧ s(z,y) → t(x,y)`。 -/
inductive Clo2 (base : World) : World
  | base f : base f → Clo2 base f
  | decl n r s : Clo2 base (.fact preRel (.law n) (.rel r)) → Clo2 base (.fact headRel (.law n) (.rel s)) → Clo2 base (.fact inclRel (.rel r) (.rel s))
  | incl r s x y : Clo2 base (.fact inclRel (.rel r) (.rel s)) → Clo2 base (.fact r x y) → Clo2 base (.fact s x y)
  | comp r s t x z y : Clo2 base (.fact compRel (.rel r) (.fact compRel (.rel s) (.rel t))) → Clo2 base (.fact r x z) → Clo2 base (.fact s z y) → Clo2 base (.fact t x y)

def Closed2 (base W : World) : Prop :=
  (∀ f, base f → W f) ∧
  (∀ n r s, W (.fact preRel (.law n) (.rel r)) → W (.fact headRel (.law n) (.rel s)) → W (.fact inclRel (.rel r) (.rel s))) ∧
  (∀ r s x y, W (.fact inclRel (.rel r) (.rel s)) → W (.fact r x y) → W (.fact s x y)) ∧
  (∀ r s t x z y, W (.fact compRel (.rel r) (.fact compRel (.rel s) (.rel t))) → W (.fact r x z) → W (.fact s z y) → W (.fact t x y))

theorem closed2 (base : World) : Closed2 base (Clo2 base) := by sorry
theorem least2 (base W : World) (h : Closed2 base W) : ∀ f, Clo2 base f → W f := by sorry
theorem conservative (base : World) : ∀ f, Clo base f → Clo2 base f := by sorry
/-- 合成の具体例: 宣言 `comp(10, 11, 12)`、事実 `10(a,b)`・`11(b,c)` から `12(a,c)`。 -/
def base3 : World := fun f =>
  f = .fact compRel (.rel 10) (.fact compRel (.rel 11) (.rel 12)) ∨ f = .fact 10 (.ind 0) (.ind 1) ∨ f = .fact 11 (.ind 1) (.ind 2)
theorem comp_example : Clo2 base3 (.fact 12 (.ind 0) (.ind 2)) := by sorry

/-- #231: 層を付けた否定。`lvl r < lvl s` の組 `P r s` について、`s(x,y) ← ¬r(x,y)`。基礎の事実 `bs`。 -/
def stepL (lvl : Nat → Nat) (P : Nat → Nat → Prop) (bs : Nat → Obj → Obj → Prop) (W : World) : World :=
  fun f => ∃ s x y, f = .fact s x y ∧ (bs s x y ∨ ∃ r, lvl r < lvl s ∧ P r s ∧ ¬ W (.fact r x y))
theorem strat_exists (lvl : Nat → Nat) (P : Nat → Nat → Prop) (bs : Nat → Obj → Obj → Prop) :
    ∃ W : World, ∀ f, W f ↔ stepL lvl P bs W f := by sorry
theorem strat_unique (lvl : Nat → Nat) (P : Nat → Nat → Prop) (bs : Nat → Obj → Obj → Prop) (W W' : World)
    (h : ∀ f, W f ↔ stepL lvl P bs W f) (h' : ∀ f, W' f ↔ stepL lvl P bs W' f) : ∀ f, W f ↔ W' f := by sorry
end AllThree2
