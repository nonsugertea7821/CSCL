/- 限界の確認 #142〜#145 の命題（事前登録）。 -/
namespace G

/-- 合成のノードのキー: (動詞, 相手, 軸) -/
abbrev Node := Nat × Nat × Nat

/-- 構造一致の組の数: 列の i < j でキーが等しい組 -/
def pairsBy {β : Type} [DecidableEq β] (f : Node → β) : List Node → Nat
  | [] => 0
  | x :: xs => (xs.filter fun y => decide (f y = f x)).length + pairsBy f xs

/-- 軸を類 c に写したキー -/
def keyC (c : Nat → Nat) (x : Node) : Nat × Nat × Nat := (x.1, x.2.1, c x.2.2)
/-- 軸を消したキー（I0） -/
def keyV (x : Node) : Nat × Nat := (x.1, x.2.1)

/-- 区別が失われた組の数 -/
def lost (c : Nat → Nat) (ns : List Node) : Nat := pairsBy (keyC c) ns - pairsBy id ns

/-- 動詞2・相手3・軸10 のすべての組 60 -/
def cells : List Node :=
  (List.range 2).flatMap fun v => (List.range 3).flatMap fun p => (List.range 10).map fun a => (v, p, a)

/-- 動詞・相手の分布は cells と同じで、軸が 0 に偏った 60 -/
def skewed : List Node := cells.map fun x => (x.1, x.2.1, 0)

-- #142
theorem pairsBy_coarsen {β γ : Type} [DecidableEq β] [DecidableEq γ] (f : Node → β) (g : Node → γ)
    (h : ∀ x y, f x = f y → g x = g y) (ns : List Node) : pairsBy f ns ≤ pairsBy g ns := by
  sorry

theorem uniform_cells_no_twin : pairsBy id cells = 0 := by
  sorry

theorem constant_all_twin : pairsBy id (List.replicate 60 ((0, 0, 0) : Node)) = 1770 := by
  sorry

theorem lost_differs : lost (fun _ => 0) cells = 270 ∧ lost (fun _ => 0) skewed = 0 := by
  sorry

-- #143
theorem pairsBy_append_mono {β : Type} [DecidableEq β] (f : Node → β) (xs ys : List Node) :
    pairsBy f xs ≤ pairsBy f (xs ++ ys) := by
  sorry

theorem pairsBy_congr {β γ : Type} [DecidableEq β] [DecidableEq γ] (f : Node → β) (g : Node → γ)
    (h : ∀ x y, f x = f y ↔ g x = g y) (ns : List Node) : pairsBy f ns = pairsBy g ns := by
  sorry

theorem lost_zero_of_injective (c : Nat → Nat) (hc : ∀ a b, c a = c b → a = b) (ns : List Node) :
    lost c ns = 0 := by
  sorry

-- #144
theorem refine_less_lost (c c' : Nat → Nat) (h : ∀ a b, c a = c b → c' a = c' b) (ns : List Node) :
    pairsBy (keyC c) ns ≤ pairsBy (keyC c') ns := by
  sorry

theorem const_class_max (c : Nat → Nat) (ns : List Node) :
    pairsBy (keyC c) ns ≤ pairsBy (keyC (fun _ => 0)) ns := by
  sorry

theorem unused_axes_irrelevant (c c' : Nat → Nat) (ns : List Node)
    (h : ∀ x ∈ ns, c x.2.2 = c' x.2.2) : pairsBy (keyC c) ns = pairsBy (keyC c') ns := by
  sorry

-- #145
/-- 新しい違反: 変種の誤りのうち、基の誤りにないもの -/
def newErrs (base errs : List Nat) : List Nat := errs.filter fun e => e ∉ base

theorem new_subset_errs (base errs : List Nat) : ∀ e ∈ newErrs base errs, e ∈ errs := by
  sorry

theorem base_masks (base errs : List Nat) (e : Nat) (h : e ∈ base) : e ∉ newErrs base errs := by
  sorry

theorem new_eq_errs_of_base_empty (errs : List Nat) : newErrs [] errs = errs := by
  sorry

theorem new_antitone_base (b b' errs : List Nat) (h : ∀ e ∈ b, e ∈ b') :
    ∀ e ∈ newErrs b' errs, e ∈ newErrs b errs := by
  sorry

theorem masked_violation : ∃ base errs : List Nat, errs ≠ [] ∧ newErrs base errs = [] := by
  sorry

end G
