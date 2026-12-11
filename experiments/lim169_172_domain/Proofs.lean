/- 限界の確認 #169〜#172 の証明（命題は事前登録のまま）。抽象と実装の対応は #42。 -/

/-! ## #169: 領域の限定の形が、軸の個体（is: axis）の1通りであること -/
namespace L169

/-- 個体 4 つ: 円・円2（軸）、もの甲・もの乙（軸でない。次元と比を持つ）。 -/
def isAxis : Fin 4 → Bool := fun i => i == 0 || i == 1
def hasKind : Fin 4 → Bool := fun _ => true
/-- 領域の限定の形: 述語の番号（0 = 軸の個体、1 = 次元を持つ個体）。 -/
def restr : Nat → Fin 4 → Bool
  | 0 => isAxis
  | _ => hasKind
def dom (r : Nat) : List (Fin 4) := (List.finRange 4).filter fun i => restr r i
def exploredR : List Nat := [0]
def spaceR : List Nat := [0, 1]

theorem explored_one : exploredR.length = 1 := by decide
theorem space_more : exploredR.length < spaceR.length := by decide
theorem domains_differ : dom 0 ≠ dom 1 := by decide
theorem dom0_card : (dom 0).length = 2 ∧ (dom 1).length = 4 := by decide

end L169

/-! ## #170: 軸の限定の概念を足す変更が、既存の概念 axes の式の書き換え1か所を含む形であること -/
namespace L170

/-- 変更の形: （共通の中身に名前を付ける、axes の式を書き換える）。 -/
abbrev Change := Bool × Bool
/-- 検査器の誤りの数（#162 の結果の表。N0 = 2、N1 = 1、N2 = 0）。 -/
def errors : Change → Nat
  | (false, false) => 2
  | (false, true) => 1
  | (true, true) => 0
  | (true, false) => 2
def exploredC : List Change := [(false, false), (false, true), (true, true)]
def spaceC : List Change := [(false, false), (false, true), (true, false), (true, true)]

theorem zero_error_needs_rewrite : ∀ c ∈ exploredC, errors c = 0 → c.2 = true := by decide
theorem unexplored_change : ∃ c ∈ spaceC, c ∉ exploredC := by decide
theorem rewrite_free_has_errors : errors (true, false) = 2 := by decide

end L170

/-! ## #171: 領域の広げ方が、one_name の前提 r_pair を外した1通りであること -/
namespace L171

/-- 要素 3 つの順序つきの組。前提は3つ: 0 = r_pair（異なる）、1 = 左が右以下、2 = 右が 0 でない。 -/
def prem : Nat → Fin 3 → Fin 3 → Bool
  | 0 => fun a b => a != b
  | 1 => fun a b => a.val ≤ b.val
  | _ => fun _ b => b.val > 0
/-- 前提の集合 P を課したときの領域の大きさ。 -/
def domSize (P : List Nat) : Nat :=
  ((List.finRange 3).flatMap fun a => (List.finRange 3).filter fun b => P.all fun p => prem p a b).length
def exploredW : List (List Nat) := [[1, 2]]                 -- r_pair を外した1通り
def spaceW : List (List Nat) := [[0, 1, 2], [1, 2], [0, 2], [0, 1], [2], [1], [0], []]

theorem explored_in_space : ∀ w ∈ exploredW, w ∈ spaceW := by decide
theorem space_card : spaceW.length = 8 := by decide
theorem sizes : domSize [0, 1, 2] = 3 ∧ domSize [1, 2] = 5 ∧ domSize [] = 9 := by decide
theorem other_widening_differs : domSize [0, 2] ≠ domSize [1, 2] := by decide

end L171

/-! ## #172: 命題が、領域 E と観察する関数 f を型の変数に抽象したものの上であること -/
namespace L172

/-- KeyP: E の組で、異なるものは f の値が異なる。 -/
def KeyP {α β : Type} (E : α → α → Prop) (f : α → β) : Prop := ∀ u v, E u v → u ≠ v → f u ≠ f v
/-- KeyS: E の組は、同じ。 -/
def KeyS {α : Type} (E : α → α → Prop) : Prop := ∀ u v, E u v → u = v

/-- 命題: 型の変数 α・β、領域 E、関数 f のすべてについて、KeyP(E, f) と KeyS(E ∧ f u = f v) は同値。 -/
theorem keyP_iff_keyS {α β : Type} (E : α → α → Prop) (f : α → β) :
    KeyP E f ↔ KeyS (fun u v => E u v ∧ f u = f v) :=
  ⟨fun h u v ⟨e, hf⟩ => Classical.byContradiction fun hne => h u v e hne hf,
   fun h u v e hne hf => hne (h u v ⟨e, hf⟩)⟩

/-- 個別の実例の確認（E = 恒等でない組、f = 恒等）。 -/
theorem instance_check : KeyP (α := Fin 3) (β := Fin 3) (fun _ _ => True) id := by
  intro u v _ hne h; exact hne h

end L172

#print axioms L172.keyP_iff_keyS
#print axioms L170.zero_error_needs_rewrite
