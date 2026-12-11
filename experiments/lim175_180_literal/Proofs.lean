/- 限界の確認 #175・#176・#177・#179・#180 の証明（命題は事前登録のまま）。抽象と実装の対応は #42。
   #178（語義数の言語）は、人が不要と判断するまで扱わない。 -/

/-- リテラル: （語の番号、直接の上位の番号、表示の番号、内容の種類の番号）。 -/
abbrev Lit := Nat × Nat × Nat × Nat
def distinctCount (xs : List Nat) : Nat := (xs.eraseDups).length
/-- M1: 語を共有するリテラルが持つ、直接の上位の数（語ごとの上位の数の合計）。 -/
def m1 (ls : List Lit) : Nat := ((ls.map (·.1)).eraseDups).foldl (fun acc w => acc + distinctCount ((ls.filter (·.1 == w)).map (·.2.1))) 0
/-- M2: 表示を共有するリテラルの組の数（表示の衝突数）。 -/
def m2 (ls : List Lit) : Nat := ls.foldl (fun acc l => acc + (ls.filter fun l' => l'.2.2.1 == l.2.2.1).length - 1) 0
/-- M3: 内容の種類の数。 -/
def m3 (ls : List Lit) : Nat := distinctCount (ls.map (·.2.2.2))
/-- 語義数の表（M4: 語ごとの語義数）。 -/
def senses : Nat → Nat | 0 => 3 | 1 => 2 | _ => 1
def m4 (ls : List Lit) : Nat := ((ls.map (·.1)).eraseDups).foldl (fun acc w => acc + senses w) 0
/-- M5（測っていない量）: 直接の上位の異なり数。 -/
def m5 (ls : List Lit) : Nat := distinctCount (ls.map (·.2.1))

/-! ## #175: 測った曖昧度の量が、M1〜M4 の4つであること -/
namespace L175
/-- M1〜M4 が同じで、測っていない M5 が違う2つの構造。 -/
def sC : List Lit := [(0, 0, 0, 0), (1, 1, 1, 0)]
def sD : List Lit := [(0, 0, 0, 0), (1, 0, 1, 0)]

theorem measured_same : m1 sC = m1 sD ∧ m2 sC = m2 sD ∧ m3 sC = m3 sD ∧ m4 sC = m4 sD := by decide
theorem unmeasured_differs : m5 sC ≠ m5 sD := by decide
end L175

/-! ## #176: 語の多義度の類の粒度が、直接の上位（1段）であること -/
namespace L176
/-- 上位の写像: 0 → 1 → 2（根）。 -/
def up : Nat → Nat | 0 => 1 | 1 => 2 | n => n
/-- k 段上の上位。 -/
def upK : Nat → Nat → Nat | 0, n => n | k+1, n => upK k (up n)
def ls3 : List Nat := [0, 1]   -- 直接の上位が異なるリテラル（0 と 1）
def classes (k : Nat) : Nat := distinctCount (ls3.map (upK k))

theorem one_step : classes 1 = 2 := by decide
theorem two_step : classes 2 = 1 := by decide
theorem granularity_matters : classes 1 ≠ classes 2 := by decide
end L176

/-! ## #177: M3 を測った概念の数が、法則の概念（S0・S158 は 3、SP は 4）であること -/
namespace L177
/-- 概念 6 つ（番号 0〜2 が法則の概念）と、その個体の内容の種類。 -/
def contents : Nat → List Nat
  | 0 => [0, 1] | 1 => [0] | 2 => [1] | 3 => [0, 1, 2] | 4 => [2, 3] | _ => []
def lawConcepts : List Nat := [0, 1, 2]
def allConcepts : List Nat := [0, 1, 2, 3, 4, 5]
def m3c (c : Nat) : Nat := distinctCount (contents c)

theorem measured_card : lawConcepts.length = 3 := by decide
theorem all_card : allConcepts.length = 6 := by decide
theorem unmeasured_concept : ∃ c ∈ allConcepts, c ∉ lawConcepts ∧ m3c c ≠ 0 := by decide
end L177

/-! ## #179: リテラルに課す制約の案の数が 0 であること -/
namespace L179
/-- 制約の形: M1 が k 以下。 -/
def constraintLe (k : Nat) (ls : List Lit) : Bool := decide (m1 ls ≤ k)
def proposals : List (Nat × String) := []
def sOk : List Lit := [(0, 0, 0, 0)]
def sBad : List Lit := [(0, 0, 0, 0), (0, 1, 1, 0), (0, 2, 2, 0)]

theorem proposals_zero : proposals.length = 0 := by decide
/-- 制約を置けば、構造を分ける（案の空間は空でない）。 -/
theorem constraint_separates : constraintLe 1 sOk = true ∧ constraintLe 1 sBad = false := by decide
end L179

/-! ## #180: LLM が名前から内容を当てる測定の数が 0 であること -/
namespace L180
/-- 名前の番号 → 当てた内容の種類。 -/
def guessA : Nat → Nat := fun n => n % 2
def guessB : Nat → Nat := fun _ => 0
/-- 本当の内容の種類。 -/
def truth : Nat → Nat := fun n => n % 2
/-- 当たった数（名前 0〜3）。 -/
def hits (g : Nat → Nat) : Nat := (List.range 4).filter (fun n => g n == truth n) |>.length
def measurements : List (Nat → Nat) := []

theorem measurements_zero : measurements.length = 0 := by decide
theorem guessers_differ : hits guessA ≠ hits guessB := by decide
end L180

#print axioms L175.unmeasured_differs
