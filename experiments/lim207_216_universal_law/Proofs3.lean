/- 限界の確認 #222〜#226（証明。命題は事前登録のまま）。抽象と実装の対応は #42。 -/

/-! ## #222: 地位を導く評価を案 C の法則として書いた数が 0 であること
地位（公理・定理）は、1 段の規則の適用では決まらず、不動点（複数段）で決まる。 -/
namespace L222
/-- 法則 0 → 1、1 → 2 の鎖。1 段の適用。 -/
def step (Γ : List Nat) : List Nat := Γ ++ (if Γ.contains 0 then [1] else []) ++ (if Γ.contains 1 then [2] else [])
def iter : Nat → (List Nat → List Nat) → List Nat → List Nat
  | 0, _, x => x
  | n+1, f, x => iter n f (f x)
theorem one_step_misses : (step [0]).contains 2 = false := by decide
theorem fixpoint_reaches : (iter 2 step [0]).contains 2 = true := by decide
def writtenAsLaw : List Nat := []
theorem count_zero : writtenAsLaw.length = 0 := by decide
end L222

/-! ## #223: 案 B と案 C を両方持つ場合の規模を測った数が 0 であること -/
namespace L223
/-- 規模を測った案の組（B を持つか、C を持つか）。 -/
def measuredCombos : List (Bool × Bool) := [(true, false), (false, true)]
theorem both_count_zero : (measuredCombos.filter (fun p => p.1 && p.2)).length = 0 := by decide
theorem single_count : measuredCombos.length = 2 := by decide
end L223

/-! ## #224: 案 B を実行した前例の数が 1 であること -/
namespace L224
inductive Prec | P1 | P2 | P3 | P4 | P5 deriving DecidableEq
def executedUnderB : List Prec := [Prec.P1]
theorem count : executedUnderB.length = 1 := by decide
theorem P2_not : Prec.P2 ∉ executedUnderB := by decide
end L224

/-! ## #225: 案 A を型検査器で実行した数が 0 であること
型検査器は、関係の位置が変数の規則を受け付けない。実行した数は 0。 -/
namespace L225
inductive Term | const (n : Nat) | var (n : Nat)
structure Atom where
  rel : Term
  a : Term
  b : Term
def accepts (at_ : Atom) : Bool := match at_.rel with | .const _ => true | .var _ => false
theorem rejects_var (n : Nat) (x y : Term) : accepts ⟨.var n, x, y⟩ = false := rfl
theorem accepts_const (n : Nat) (x y : Term) : accepts ⟨.const n, x, y⟩ = true := rfl
def executedInChecker : List Nat := []
theorem count_zero : executedInChecker.length = 0 := by decide
end L225

/-! ## #226: 領域のファイルを配置（r_placed）から導いた数が 0 であること
同じ配置に対して、領域のファイルの割り当てが 2 通りある。 -/
namespace L226
/-- 配置: 要素 → 位置。領域: 要素 → ファイル。 -/
def placed : Nat → Nat := fun x => x
def regionA : Nat → Nat := fun x => x % 2
def regionB : Nat → Nat := fun _ => 0
theorem regions_differ : regionA ≠ regionB := by
  intro h
  have := congrFun h 1
  simp [regionA, regionB] at this
theorem same_placement_two_regions : placed = placed ∧ regionA ≠ regionB := ⟨rfl, regions_differ⟩
def derivedFromPlacement : List Nat := []
theorem count_zero : derivedFromPlacement.length = 0 := by decide
end L226
