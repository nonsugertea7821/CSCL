/- 限界の確認 #142〜#145 の命題（証明）。 -/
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
  induction ns with
  | nil => simp [pairsBy]
  | cons x xs ih =>
    simp only [pairsBy]
    have : (xs.filter fun y => decide (f y = f x)).length ≤ (xs.filter fun y => decide (g y = g x)).length := by
      rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
      apply List.countP_mono_left
      intro a _ ha
      simp only [decide_eq_true_eq] at ha ⊢
      exact h _ _ ha
    omega

theorem uniform_cells_no_twin : pairsBy id cells = 0 := by
  decide +kernel

theorem constant_all_twin : pairsBy id (List.replicate 60 ((0, 0, 0) : Node)) = 1770 := by
  decide +kernel

theorem lost_differs : lost (fun _ => 0) cells = 270 ∧ lost (fun _ => 0) skewed = 0 := by
  constructor <;> decide +kernel

-- #143
theorem pairsBy_append_mono {β : Type} [DecidableEq β] (f : Node → β) (xs ys : List Node) :
    pairsBy f xs ≤ pairsBy f (xs ++ ys) := by
  induction xs with
  | nil => simp [pairsBy]
  | cons x xs ih =>
    simp only [List.cons_append, pairsBy, List.filter_append, List.length_append]
    omega

theorem pairsBy_congr {β γ : Type} [DecidableEq β] [DecidableEq γ] (f : Node → β) (g : Node → γ)
    (h : ∀ x y, f x = f y ↔ g x = g y) (ns : List Node) : pairsBy f ns = pairsBy g ns := by
  induction ns with
  | nil => simp [pairsBy]
  | cons x xs ih =>
    simp only [pairsBy]
    have : (xs.filter fun y => decide (f y = f x)) = (xs.filter fun y => decide (g y = g x)) := by
      apply List.filter_congr
      intro y _
      simp only [decide_eq_decide]
      exact h y x
    rw [this, ih]

theorem lost_zero_of_injective (c : Nat → Nat) (hc : ∀ a b, c a = c b → a = b) (ns : List Node) :
    lost c ns = 0 := by
  unfold lost
  have : pairsBy (keyC c) ns = pairsBy id ns := by
    apply pairsBy_congr
    intro x y
    obtain ⟨x1, x2, x3⟩ := x
    obtain ⟨y1, y2, y3⟩ := y
    simp only [keyC, id, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, hc _ _ h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, by rw [h3]⟩
  rw [this]; exact Nat.sub_self _

-- #144
theorem refine_less_lost (c c' : Nat → Nat) (h : ∀ a b, c a = c b → c' a = c' b) (ns : List Node) :
    pairsBy (keyC c) ns ≤ pairsBy (keyC c') ns := by
  apply pairsBy_coarsen
  intro x y hxy
  obtain ⟨x1, x2, x3⟩ := x
  obtain ⟨y1, y2, y3⟩ := y
  simp only [keyC, Prod.mk.injEq] at hxy ⊢
  exact ⟨hxy.1, hxy.2.1, h _ _ hxy.2.2⟩

theorem const_class_max (c : Nat → Nat) (ns : List Node) :
    pairsBy (keyC c) ns ≤ pairsBy (keyC (fun _ => 0)) ns := by
  exact refine_less_lost c (fun _ => 0) (fun _ _ _ => rfl) ns

theorem unused_axes_irrelevant (c c' : Nat → Nat) (ns : List Node)
    (h : ∀ x ∈ ns, c x.2.2 = c' x.2.2) : pairsBy (keyC c) ns = pairsBy (keyC c') ns := by
  induction ns with
  | nil => simp [pairsBy]
  | cons x xs ih =>
    simp only [pairsBy]
    have hx := h x (by simp)
    have : (xs.filter fun y => decide (keyC c y = keyC c x)) = (xs.filter fun y => decide (keyC c' y = keyC c' x)) := by
      apply List.filter_congr
      intro y hy
      have hy' := h y (by simp [hy])
      simp only [keyC, decide_eq_decide, Prod.mk.injEq, hx, hy']
    rw [this, ih (fun z hz => h z (by simp [hz]))]

-- #145
/-- 新しい違反: 変種の誤りのうち、基の誤りにないもの -/
def newErrs (base errs : List Nat) : List Nat := errs.filter fun e => e ∉ base

theorem new_subset_errs (base errs : List Nat) : ∀ e ∈ newErrs base errs, e ∈ errs := by
  intro e he
  exact (List.mem_filter.mp he).1

theorem base_masks (base errs : List Nat) (e : Nat) (h : e ∈ base) : e ∉ newErrs base errs := by
  intro he
  have := (List.mem_filter.mp he).2
  simp at this
  exact this h

theorem new_eq_errs_of_base_empty (errs : List Nat) : newErrs [] errs = errs := by
  simp [newErrs]

theorem new_antitone_base (b b' errs : List Nat) (h : ∀ e ∈ b, e ∈ b') :
    ∀ e ∈ newErrs b' errs, e ∈ newErrs b errs := by
  intro e he
  rw [newErrs, List.mem_filter] at he ⊢
  refine ⟨he.1, ?_⟩
  have := he.2
  simp only [decide_eq_true_eq] at this ⊢
  exact fun hb => this (h e hb)

theorem masked_violation : ∃ base errs : List Nat, errs ≠ [] ∧ newErrs base errs = [] := by
  exact ⟨[1], [1], by simp, by decide⟩

end G
