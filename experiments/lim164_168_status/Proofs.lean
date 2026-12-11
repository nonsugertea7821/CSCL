/- 限界の確認 #164〜#168 の証明（命題は事前登録のまま）。抽象と実装の対応は #42。 -/

/-! ## #164: 他の法則から導けるかの検査の範囲が、前向きの不動点計算（Horn 規則と等号）であること -/
namespace L164

/-- 3つの原子 0・1・2 の真偽の組。 -/
abbrev St := Bool × Bool × Bool
def all8 : List St := [false, true].flatMap fun a => [false, true].flatMap fun b => [false, true].map fun c => (a, b, c)
/-- Horn 規則 0 → 1、1 → 2 の 1 段（頭の原子を足す。前提は肯定の原子だけ）。 -/
def step (s : St) : St := (s.1, s.1 || s.2.1, s.2.1 || s.2.2)
/-- 包含: s の真の原子は、t でも真。 -/
def sub (s t : St) : Bool := (!s.1 || t.1) && (!s.2.1 || t.2.1) && (!s.2.2 || t.2.2)
/-- 前提に否定を持つ規則（原子 0 が偽なら 1 を導く）の 1 段。 -/
def negStep (s : St) : St := (s.1, s.2.1 || !s.1, s.2.2)

theorem horn_step_monotone : ∀ s ∈ all8, ∀ t ∈ all8, sub s t = true → sub (step s) (step t) = true := by decide
theorem neg_not_monotone : ∃ s ∈ all8, ∃ t ∈ all8, sub s t = true ∧ sub (negStep s) (negStep t) = false := by decide

end L164

/-! ## #165: 法則の地位の分類の基準が、求める文の有無であること -/
namespace L165

/-- 法則: 求める文の原子の集合（番号の列）。 -/
abbrev Law := List Nat
/-- 分類の基準: 求める文がある。 -/
def hasRequire (l : Law) : Bool := !l.isEmpty
/-- 他の法則から導ける（求める文が、他の法則の求める文の和に含まれる）。 -/
def follows (others : List Law) (l : Law) : Bool := l.all fun a => others.any fun o => a ∈ o
def l1 : Law := [0]
def l2 : Law := [0, 1]

theorem same_class : hasRequire l1 = hasRequire l2 := by decide
theorem different_status : follows [l2] l1 = true ∧ follows [l1] l2 = false := by decide

end L165

/-! ## #166: 地位を表す概念の式が、足した動詞 v_follow 1つであること -/
namespace L166

/-- 地位の式の形: （使う動詞の番号: 0 = v_follow、1 = 別の動詞、否定するか）。 -/
abbrev Expr := Nat × Bool
def spaceE : List Expr := [(0, false), (0, true), (1, false), (1, true)]
/-- 観察した式: axiom_law は v_follow の否定、theorem_law は v_follow。 -/
def exploredE : List Expr := [(0, true), (0, false)]

theorem explored_uses_one_verb : ∀ e ∈ exploredE, e.1 = 0 := by decide
theorem space_larger : exploredE.length < spaceE.length := by decide
theorem other_verb_exists : ∃ e ∈ spaceE, e ∉ exploredE ∧ e.1 = 1 := by decide

end L166

/-! ## #167: Lean の公理が CSCL に置かれているかの判定が、名前の文字列の一致であること -/
namespace L167

/-- 名前が指す公理の番号（none = 公理でない）。 -/
def denote : String → Option Nat
  | "propext" => some 0
  | "Classical.choice" => some 1
  | "propext_alias" => some 0   -- CSCL が、同じ公理に付けた別の名前
  | _ => none
def leanAxioms : List String := ["propext", "Classical.choice", "Quot.sound"]
/-- 判定: CSCL の名前が、Lean の公理の名前と文字列として一致する。 -/
def byName (csclNames : List String) : Bool := csclNames.any fun n => n ∈ leanAxioms
/-- 意味で判定: CSCL の名前が指す公理の番号が、Lean の公理の番号に含まれる。 -/
def bySense (csclNames : List String) : Bool := csclNames.any fun n => (denote n).isSome

theorem alias_missed : byName ["propext_alias"] = false ∧ bySense ["propext_alias"] = true := by decide
theorem exact_found : byName ["propext"] = true ∧ bySense ["propext"] = true := by decide

end L167

/-! ## #168: 手順 D の命題が、概念を述語の集合に抽象したものの上にあること -/
namespace L168

/-- 概念の番号と、その個体の集合（3 個体の真偽）。 -/
def ext : Nat → Fin 3 → Bool
  | 0 => fun _ => true
  | 1 => fun i => i == 0 || i == 1
  | 2 => fun i => i == 0 || i == 1   -- 概念 1 と同じ個体の集合を持つ別の概念
  | _ => fun _ => false
/-- 述語の上の「下位」: 個体の集合の包含。 -/
def below (c d : Nat) : Bool := (List.finRange 3).all fun i => !ext c i || ext d i

theorem distinct_same_ext : (1 : Nat) ≠ 2 ∧ ∀ i, ext 1 i = ext 2 i := by decide
theorem below_symmetric_but_distinct : below 1 2 = true ∧ below 2 1 = true ∧ (1 : Nat) ≠ 2 := by decide

end L168

#print axioms L164.horn_step_monotone
#print axioms L164.neg_not_monotone
#print axioms L168.distinct_same_ext
