/- 限界の確認 #151・#152 の証明（命題は事前登録のまま）。抽象と実装の対応は #42。 -/
namespace Census

/-- 規則の変数 x・y・z（番号 0・1・2）。 -/
abbrev Var := Fin 3
/-- 文: （関係の番号、始点の変数、終点の変数）。 -/
abbrev Atom := Nat × Var × Var
/-- 法則: 前提の文の列と、求める文 same(x, y)。 -/
structure Law where
  prem : List Atom
  concl : Var × Var

/-- x と y の入れ替え。 -/
def swapV : Var → Var
  | 0 => 1 | 1 => 0 | 2 => 2
def swapA (a : Atom) : Atom := (a.1, swapV a.2.1, swapV a.2.2)

/-- count.py が出す対称の旗: 前提の文の集合が、x と y の入れ替えで変わらない。 -/
def symFlag (l : Law) : Bool :=
  (l.prem.map swapA).all (· ∈ l.prem) && l.prem.all (· ∈ l.prem.map swapA)

/-- 前提の文の形（関係の番号を忘れた、変数の並び）。型の分類の基準。 -/
def shape (l : Law) : List (Var × Var) × (Var × Var) := (l.prem.map (fun a => (a.2.1, a.2.2)), l.concl)

/-- 変数 x・y・z の値の割り当て。 -/
def env (a b c : Fin 3) : Var → Fin 3 := fun i => if i = 0 then a else if i = 1 then b else c

/-- 関係の番号ごとの解釈 I のもとで、法則が成り立つ。 -/
def sat (I : Nat → Fin 3 → Fin 3 → Bool) (l : Law) : Bool :=
  (List.finRange 3).all fun a => (List.finRange 3).all fun b => (List.finRange 3).all fun c =>
    let v := env a b c
    !(l.prem.all fun t => I t.1 (v t.2.1) (v t.2.2)) || decide (v l.concl.1 = v l.concl.2)

/-- 一意性制約の形: R(x, z) と R(y, z) から x = y。 -/
def keyLaw (r : Nat) : Law := ⟨[(r, 0, 2), (r, 1, 2)], (0, 1)⟩
/-- 関数従属の形: R(z, x) と R(z, y) から x = y。 -/
def fdLaw (r : Nat) : Law := ⟨[(r, 2, 0), (r, 2, 1)], (0, 1)⟩
/-- 反対称性の形: R(x, y) と R(y, x) から x = y。 -/
def antiLaw (r : Nat) : Law := ⟨[(r, 0, 1), (r, 1, 0)], (0, 1)⟩

/-- 解釈: 関係 0 は恒等（x = z のとき成り立つ）、関係 1 は常に成り立つ。 -/
def I0 : Nat → Fin 3 → Fin 3 → Bool
  | 0 => fun a b => decide (a = b)
  | _ => fun _ _ => true

-- #151: 型の分類の基準が、規則の前提と求める文の書き方であること（法則の意味の分類の外）
/-- 関係が違っても、形は同じ。 -/
theorem same_shape : shape (keyLaw 0) = shape (keyLaw 1) := by decide
/-- 形が同じ2つの法則で、解釈 I0 のもとでの成り立ちが違う（形は意味を決めない）。 -/
theorem shape_not_meaning : sat I0 (keyLaw 0) = true ∧ sat I0 (keyLaw 1) = false := by decide

-- #152: 一意性制約・関数従属・反対称性への読み分けが、前提の文を人が読んだ結果であること
/-- 3つの形は、どれも対称の旗が真。 -/
theorem all_sym : symFlag (keyLaw 0) = true ∧ symFlag (fdLaw 0) = true ∧ symFlag (antiLaw 0) = true := by decide
/-- 3つの形は、互いに違う。 -/
theorem three_shapes_differ : shape (keyLaw 0) ≠ shape (fdLaw 0) ∧ shape (fdLaw 0) ≠ shape (antiLaw 0) ∧ shape (keyLaw 0) ≠ shape (antiLaw 0) := by decide
/-- 対称の旗だけの関数は、3つの形を区別できない。 -/
theorem flag_cannot_read {α : Type} (f : Bool → α) : f (symFlag (keyLaw 0)) = f (symFlag (fdLaw 0)) ∧ f (symFlag (fdLaw 0)) = f (symFlag (antiLaw 0)) := by
  have h : symFlag (keyLaw 0) = symFlag (fdLaw 0) ∧ symFlag (fdLaw 0) = symFlag (antiLaw 0) := by decide
  rw [h.1, h.2]; exact ⟨rfl, rfl⟩

end Census

#print axioms Census.shape_not_meaning
#print axioms Census.all_sym
#print axioms Census.three_shapes_differ
#print axioms Census.flag_cannot_read
