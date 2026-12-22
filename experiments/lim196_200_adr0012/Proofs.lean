/- 限界の確認 mem_o_lean_196〜200（ADR 0012 の限界）の証明（命題は事前登録のまま）。抽象と実装の対応は mem_o_lean_42。 -/

set_option autoImplicit false

def sameSet {α : Type} [DecidableEq α] (xs ys : List α) : Bool := xs.all (· ∈ ys) && ys.all (· ∈ xs)

/-! ## mem_o_lean_196: 構造 S の符号化が、式・事実・法則の関係の構造（構文の一致）であること -/
namespace L196
/-- 関係の番号: 0 = P、1 = Q、2 = T（T は P ∧ Q と定義される導いた関係）。 -/
abbrev Law := List Nat
/-- 構造 S の符号化: 前提の関係の集合（構文）。 -/
def encode (l : Law) : List Nat := l.eraseDups
/-- 意味: 原子 P・Q・T の真偽の割り当て v のもとで、T は P ∧ Q と定義されるとき、前提がすべて真。 -/
def holds (v : Bool × Bool) (l : Law) : Bool := l.all fun r => if r == 0 then v.1 else if r == 1 then v.2 else v.1 && v.2
def lawA : Law := [0, 1]
def lawB : Law := [0, 1, 2]
def vals : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]

theorem same_meaning : ∀ v ∈ vals, holds v lawA = holds v lawB := by decide
theorem different_encoding : sameSet (encode lawA) (encode lawB) = false := by decide
end L196

/-! ## mem_o_lean_197: 段階 ≈_k と ≈_Aut の一致の確かめが、色の細分化 1 段階の測定であること -/
namespace L197
/-- 7 頂点: 三角形 0-1-2 と、4 頂点の輪 3-4-5-6 の非交和。 -/
def adj : Fin 7 → Fin 7 → Bool
  | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 0, 2 | 2, 0 => true
  | 3, 4 | 4, 3 | 4, 5 | 5, 4 | 5, 6 | 6, 5 | 6, 3 | 3, 6 => true
  | _, _ => false
/-- 色の細分化 1 段階: 次数。 -/
def deg (v : Fin 7) : Nat := ((List.finRange 7).filter fun w => adj v w).length

theorem same_colour : deg 0 = deg 3 := by decide
theorem no_automorphism : ¬ ∃ π : Fin 7 → Fin 7, (∀ a b, adj a b = true → adj (π a) (π b) = true) ∧ (∀ a b, a ≠ b → π a ≠ π b) ∧ π 0 = 3 := by
  intro ⟨π, h1, h2, h3⟩
  have e01 := h1 0 1 (by decide)
  have e02 := h1 0 2 (by decide)
  have e12 := h1 1 2 (by decide)
  have n12 := h2 1 2 (by decide)
  rw [h3] at e01 e02
  revert e01 e02 e12 n12
  generalize π 1 = x
  generalize π 2 = y
  revert x y
  decide
end L197

/-! ## mem_o_lean_198: U(≈, A) と KeyS・KeyP の同値の、Lean での具体化の数が 0 であること -/
namespace L198
/-- 具体化の数（ADR 0012 の時点）。 -/
def instantiations : List String := []
theorem count_zero : instantiations.length = 0 := by decide
/-- 具体化の候補は、観察 ≈ を E として KeyS に当てる形（要素 2 つの例で成り立つ）。 -/
def U (eq : Fin 2 → Fin 2 → Bool) : Bool := (List.finRange 2).all fun e => (List.finRange 2).all fun e' => !eq e e' || e == e'
def KeyS' (E : Fin 2 → Fin 2 → Bool) : Bool := (List.finRange 2).all fun u => (List.finRange 2).all fun v => !E u v || u == v
theorem candidate_agrees (eq : Fin 2 → Fin 2 → Bool) : U eq = KeyS' eq := rfl
end L198

/-! ## mem_o_lean_199: 型検査器（Python）と Lean の形式化の一致の証明の数が 0 であること -/
namespace L199
def equivalenceProofs : List String := []
theorem count_zero : equivalenceProofs.length = 0 := by decide
/-- 試した入力で一致しても、試していない入力で違う2つの実装がある。 -/
def py (n : Nat) : Bool := n % 7 != 3
def lean (n : Nat) : Bool := n != 10
def tested : List Nat := [0, 1, 2, 4, 5, 6]
theorem agree_on_tested : ∀ n ∈ tested, py n = lean n := by decide
theorem differ_elsewhere : py 3 ≠ lean 3 := by decide
end L199

/-! ## mem_o_lean_200: 名前の付け替えに対する A(e) の不変性の、Lean での証明の数が 0 であること -/
namespace L200
def invarianceProofs : List String := []
theorem count_zero : invarianceProofs.length = 0 := by decide
/-- A(e): e と同じ観察の値を持つ要素の数（観察 obs）。 -/
def A (obs : Fin 3 → Nat) (e : Fin 3) : Nat := ((List.finRange 3).filter fun e' => obs e' == obs e).length
def obs0 : Fin 3 → Nat := fun e => if e = 0 then 5 else if e = 1 then 5 else 7
/-- 名前の付け替え（置換 ρ）。観察は名前でなく構造で決まるので、付け替えた世界の観察は obs ∘ ρ。 -/
def rho : Fin 3 → Fin 3 | 0 => 2 | 1 => 0 | 2 => 1
/-- この例では、付け替えても A の値の並びは同じ（例の確認であり、一般の証明ではない）。 -/
theorem example_invariant : ∀ e, A (obs0 ∘ rho) e = A obs0 (rho e) := by decide
end L200

#print axioms L197.no_automorphism
