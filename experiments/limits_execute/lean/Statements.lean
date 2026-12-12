/- #230・#231 の実行（事前登録。命題だけ。証明は `sorry`）。
   包含・合成・層を付けた否定を、1 つの閉包 `ClS` に入れる。
   層 `lvl : Nat → Nat` は、関係の番号に付ける数。各規則は、前提の関係の層が、導く文の関係の層以下（否定の前提は、真に小さい）のときだけ働く。
   `ClS L`: 否定の前提を、世界 L で判定する閉包（L は引数なので、帰納的な定義は正の位置だけに ClS を持つ）。
   完全モデル `W`: `W f ↔ ClS W f`（否定の前提を、W 自身で判定したときに、W が閉じている）。 -/
namespace Mix

inductive Obj
  | ind (n : Nat) | rel (n : Nat) | pos (n : Nat) | law (n : Nat)
  | fact (r : Nat) (x y : Obj)
  deriving DecidableEq

abbrev World := Obj → Prop

def preRel : Nat := 0
def headRel : Nat := 1
def inclRel : Nat := 2
def compRel : Nat := 3

/-- 事実の関係の層。事実でない個体は 0。 -/
def lvlF (lvl : Nat → Nat) : Obj → Nat
  | .fact r _ _ => lvl r
  | _ => 0

/-- `P r s`: 否定の規則 `s(x,y) ← ¬r(x,y)` が宣言された組。`bs`: 基礎の事実。 -/
inductive ClS (lvl : Nat → Nat) (P : Nat → Nat → Prop) (base : World) (L : World) : World
  | base f : base f → ClS lvl P base L f
  | decl n r s : lvl preRel ≤ lvl inclRel → lvl headRel ≤ lvl inclRel →
      ClS lvl P base L (.fact preRel (.law n) (.rel r)) → ClS lvl P base L (.fact headRel (.law n) (.rel s)) →
      ClS lvl P base L (.fact inclRel (.rel r) (.rel s))
  | incl r s x y : lvl inclRel ≤ lvl s → lvl r ≤ lvl s →
      ClS lvl P base L (.fact inclRel (.rel r) (.rel s)) → ClS lvl P base L (.fact r x y) →
      ClS lvl P base L (.fact s x y)
  | comp r s t x z y : lvl compRel ≤ lvl t → lvl r ≤ lvl t → lvl s ≤ lvl t →
      ClS lvl P base L (.fact compRel (.rel r) (.fact compRel (.rel s) (.rel t))) →
      ClS lvl P base L (.fact r x z) → ClS lvl P base L (.fact s z y) →
      ClS lvl P base L (.fact t x y)
  | neg r s x y : lvl r < lvl s → P r s → ¬ L (.fact r x y) → ClS lvl P base L (.fact s x y)

/-- 完全モデル。 -/
def Model (lvl : Nat → Nat) (P : Nat → Nat → Prop) (base : World) (W : World) : Prop :=
  ∀ f, W f ↔ ClS lvl P base W f

/-- #231: 完全モデルは存在する（任意の層・否定の組・基礎の事実）。 -/
theorem model_exists (lvl : Nat → Nat) (P : Nat → Nat → Prop) (base : World) :
    ∃ W, Model lvl P base W := by sorry

/-- #231: 完全モデルは一意。 -/
theorem model_unique (lvl : Nat → Nat) (P : Nat → Nat → Prop) (base : World) (W W' : World)
    (h : Model lvl P base W) (h' : Model lvl P base W') : ∀ f, W f ↔ W' f := by sorry

/-- #230: 層が一定で、否定の組が空なら、閉包は、包含・合成だけの閉包（`Clo2` と同じ導出規則）と同じ文を導く。 -/
inductive Clo2 (base : World) : World
  | base f : base f → Clo2 base f
  | decl n r s : Clo2 base (.fact preRel (.law n) (.rel r)) → Clo2 base (.fact headRel (.law n) (.rel s)) → Clo2 base (.fact inclRel (.rel r) (.rel s))
  | incl r s x y : Clo2 base (.fact inclRel (.rel r) (.rel s)) → Clo2 base (.fact r x y) → Clo2 base (.fact s x y)
  | comp r s t x z y : Clo2 base (.fact compRel (.rel r) (.fact compRel (.rel s) (.rel t))) → Clo2 base (.fact r x z) → Clo2 base (.fact s z y) → Clo2 base (.fact t x y)

theorem conservative (base L : World) (c : Nat) (P : Nat → Nat → Prop) (hP : ∀ r s, ¬ P r s) :
    ∀ f, ClS (fun _ => c) P base L f ↔ Clo2 base f := by sorry

/-- #230: 閉包は、基礎の事実の上で最小（`Closed` を満たす世界のうち）。 -/
def Closed (lvl : Nat → Nat) (P : Nat → Nat → Prop) (base W L : World) : Prop :=
  (∀ f, base f → W f) ∧
  (∀ n r s, lvl preRel ≤ lvl inclRel → lvl headRel ≤ lvl inclRel → W (.fact preRel (.law n) (.rel r)) → W (.fact headRel (.law n) (.rel s)) → W (.fact inclRel (.rel r) (.rel s))) ∧
  (∀ r s x y, lvl inclRel ≤ lvl s → lvl r ≤ lvl s → W (.fact inclRel (.rel r) (.rel s)) → W (.fact r x y) → W (.fact s x y)) ∧
  (∀ r s t x z y, lvl compRel ≤ lvl t → lvl r ≤ lvl t → lvl s ≤ lvl t → W (.fact compRel (.rel r) (.fact compRel (.rel s) (.rel t))) → W (.fact r x z) → W (.fact s z y) → W (.fact t x y)) ∧
  (∀ r s x y, lvl r < lvl s → P r s → ¬ L (.fact r x y) → W (.fact s x y))

theorem closedS (lvl : Nat → Nat) (P : Nat → Nat → Prop) (base L : World) : Closed lvl P base (ClS lvl P base L) L := by sorry
theorem leastS (lvl : Nat → Nat) (P : Nat → Nat → Prop) (base L W : World) (h : Closed lvl P base W L) : ∀ f, ClS lvl P base L f → W f := by sorry

/-- 3 つの規則が 1 つの世界で一緒に働く具体例: 層 0 の合成と包含、層 1 の否定。
    宣言 `comp(10, 11, 12)`、事実 `10(a,b)`・`11(b,c)` から `12(a,c)`（合成）。
    宣言 `incl(12, 13)`（`include(12,13)`）から `13(a,c)`（包含）。
    否定 `P 20 21`（層 20 = 0、層 21 = 1）: `21(a,c) ← ¬20(a,c)`。`20(a,c)` は導かれないので `21(a,c)` が導かれる。
    `P 13 21` なら `13(a,c)` が導かれるので `21(a,c)` は導かれない。 -/
def lvlEx : Nat → Nat := fun r => if r = 21 then 1 else 0
def baseEx : World := fun f =>
  f = .fact compRel (.rel 10) (.fact compRel (.rel 11) (.rel 12)) ∨ f = .fact 10 (.ind 0) (.ind 1) ∨ f = .fact 11 (.ind 1) (.ind 2)
  ∨ f = .fact inclRel (.rel 12) (.rel 13)
def PEx1 : Nat → Nat → Prop := fun r s => r = 20 ∧ s = 21
def PEx2 : Nat → Nat → Prop := fun r s => r = 13 ∧ s = 21
theorem ex_comp (W : World) (h : Model lvlEx PEx1 baseEx W) : W (.fact 12 (.ind 0) (.ind 2)) := by sorry
theorem ex_incl (W : World) (h : Model lvlEx PEx1 baseEx W) : W (.fact 13 (.ind 0) (.ind 2)) := by sorry
theorem ex_neg1 (W : World) (h : Model lvlEx PEx1 baseEx W) : W (.fact 21 (.ind 0) (.ind 2)) := by sorry
theorem ex_neg2 (W : World) (h : Model lvlEx PEx2 baseEx W) : ¬ W (.fact 21 (.ind 0) (.ind 2)) := by sorry

end Mix
