/- 限界の確認 #69・#70 の命題（証明）。 -/
namespace E

/-- ノード: リテラル（なし / あり）と、参照先の構造一致の類の番号の列 -/
structure Node where
  lit : Option Nat
  refs : List Nat
  deriving DecidableEq

def twin (a b : Node) : Prop :=
  a.lit = b.lit ∧ a.refs.length = b.refs.length ∧ ∀ i : Nat, a.refs[i]? = b.refs[i]?   -- 同じ位置の参照の類が等しい

theorem twin_iff (a b : Node) : twin a b ↔ a.lit = b.lit ∧ a.refs = b.refs := by
  unfold twin
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, List.ext_getElem? h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [h2], fun i => by rw [h2]⟩

/-- 軸の動詞: extends、始点（from）、終点（to）の類 -/
def verb (ext : Nat) (l : Option Nat) (f t : Nat) : Node := ⟨l, [ext, f, t]⟩

/-- 構造一致の順序つきの組の数（i ≠ j） -/
def ordPairs (l : List Node) : Nat :=
  (l.zipIdx.map fun (x, i) => (l.zipIdx.filter fun (y, j) => i != j && decide (x = y)).length).sum

-- #69
theorem extends_decides_twin (e1 e2 : Nat) (l : Option Nat) (f t : Nat) :
    twin (verb e1 l f t) (verb e2 l f t) ↔ e1 = e2 := by
  rw [twin_iff]
  simp [verb]

theorem eight_identical_56 (e f t : Nat) :
    ordPairs (List.replicate 8 (verb e none f t)) = 56 := by
  simp [ordPairs, List.replicate, List.zipIdx]

-- #70
theorem value_literal_separates (k k' m : Nat) (h : k ≠ k') :
    ¬ twin ⟨some k, [m]⟩ ⟨some k', [m]⟩ := by
  rw [twin_iff]
  simp [h]

theorem value_no_literal_twin (m : Nat) :
    twin ⟨none, [m]⟩ ⟨none, [m]⟩ := by
  rw [twin_iff]
  simp

theorem mod_form_separates (m c c' : Nat) (h : c ≠ c') :
    ¬ twin ⟨none, [m, c]⟩ ⟨none, [m, c']⟩ := by
  rw [twin_iff]
  simp [h]

theorem verb_twin_iff_value_class (e : Nat) (l : Option Nat) (f v1 v2 : Nat) :
    twin (verb e l f v1) (verb e l f v2) ↔ v1 = v2 := by
  rw [twin_iff]
  simp [verb]

end E
