/-! 実験AE: 軸の必要性・非同一視の主張（証明） -/

structure Expr where
  rest : Nat
  ax : Nat → Option Nat

def strip (A : Nat) (e : Expr) : Expr :=
  { e with ax := fun a => if a = A then none else e.ax a }

/-- A を除くと、いま別の2つのノードが同じ式になる。 -/
def Necessary (W : List Expr) (A : Nat) : Prop :=
  ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ strip A x = strip A y

/-- 軸 A の値を、値の対応 f を通して軸 B に移す（B の値があれば B を優先）。 -/
def merge (A B : Nat) (f : Nat → Nat) (e : Expr) : Expr :=
  { e with ax := fun a =>
      if a = A then none
      else if a = B then (match e.ax B with
        | some v => some v
        | none => (e.ax A).map f)
      else e.ax a }

/-- A を B に移すと、いま別の2つのノードが同じ式になる。 -/
def Collides (W : List Expr) (A B : Nat) (f : Nat → Nat) : Prop :=
  ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ merge A B f x = merge A B f y

theorem Expr.ext' {x y : Expr} (h1 : x.rest = y.rest) (h2 : ∀ a, x.ax a = y.ax a) : x = y := by
  cases x with
  | mk r a =>
    cases y with
    | mk r' a' =>
      simp only at h1 h2
      subst h1
      have : a = a' := funext h2
      subst this
      rfl

theorem all_none (W : List Expr) (A : Nat) (hc : ¬ ∃ x ∈ W, x.ax A ≠ none) :
    ∀ x ∈ W, x.ax A = none := by
  intro x hx
  by_cases h : x.ax A = none
  · exact h
  · exact absurd ⟨x, hx, h⟩ hc

-- 1.
theorem necessary_uses (W : List Expr) (A : Nat) :
    Necessary W A → ∃ x ∈ W, x.ax A ≠ none := by
  rintro ⟨x, hx, y, hy, hne, heq⟩
  refine Classical.byContradiction fun hc0 => ?_
  have hc := all_none W A hc0
  apply hne
  have hr0 : (strip A x).rest = (strip A y).rest := congrArg Expr.rest heq
  have hr : x.rest = y.rest := hr0
  apply Expr.ext' hr
  intro a
  have h := congrFun (congrArg Expr.ax heq) a
  simp only [strip] at h
  by_cases ha : a = A
  · subst ha
    rw [hc x hx, hc y hy]
  · simpa [ha] using h

-- 2.
theorem not_necessary_of_unused (W : List Expr) (A : Nat)
    (h : ∀ x ∈ W, x.ax A = none) : ¬ Necessary W A := by
  intro hn
  obtain ⟨x, hx, hxA⟩ := necessary_uses W A hn
  exact hxA (h x hx)

theorem not_necessary_nil (A : Nat) : ¬ Necessary [] A :=
  not_necessary_of_unused [] A (by simp)

-- 3.
theorem necessary_mono (W W' : List Expr) (A : Nat)
    (h : ∀ x ∈ W, x ∈ W') : Necessary W A → Necessary W' A := by
  rintro ⟨x, hx, y, hy, hne, heq⟩
  exact ⟨x, h x hx, y, h y hy, hne, heq⟩

theorem merge_unused (A B : Nat) (f : Nat → Nat) (e : Expr) (h : e.ax A = none) :
    merge A B f e = e := by
  refine Expr.ext' (by rfl) ?_
  intro a
  show (if a = A then none else if a = B then (match e.ax B with
        | some v => some v
        | none => (e.ax A).map f) else e.ax a) = e.ax a
  by_cases ha : a = A
  · subst ha; simp [h]
  · by_cases hb : a = B
    · subst hb
      simp [ha]
      cases hh : e.ax a <;> simp [h]
    · simp [ha, hb]

-- 4.
theorem no_collision_of_unused (W : List Expr) (A B : Nat) (f : Nat → Nat)
    (h : ∀ x ∈ W, x.ax A = none) : ¬ Collides W A B f := by
  rintro ⟨x, hx, y, hy, hne, heq⟩
  apply hne
  rw [← merge_unused A B f x (h x hx), ← merge_unused A B f y (h y hy)]
  exact heq

-- 5.
theorem collides_uses (W : List Expr) (A B : Nat) (f : Nat → Nat)
    (hf : Function.Injective f) :
    Collides W A B f → (∃ x ∈ W, x.ax A ≠ none) ∧ (∃ x ∈ W, x.ax B ≠ none) := by
  intro hcol
  have hA : ∃ x ∈ W, x.ax A ≠ none := by
    refine Classical.byContradiction fun hc0 => ?_
    exact no_collision_of_unused W A B f (all_none W A hc0) hcol
  refine ⟨hA, ?_⟩
  obtain ⟨x, hx, y, hy, hne, heq⟩ := hcol
  refine Classical.byContradiction fun hc0 => ?_
  have hc := all_none W B hc0
  have hxB := hc x hx
  have hyB := hc y hy
  by_cases hBA : B = A
  · obtain ⟨z, hz, hzA⟩ := hA
    exact hzA (by rw [← hBA]; exact hc z hz)
  · apply hne
    have hr0 : (merge A B f x).rest = (merge A B f y).rest := congrArg Expr.rest heq
    have hr : x.rest = y.rest := hr0
    apply Expr.ext' hr
    intro a
    have h := congrFun (congrArg Expr.ax heq) a
    have hB := congrFun (congrArg Expr.ax heq) B
    simp only [merge] at h hB
    simp [hBA, hxB, hyB] at hB
    by_cases ha : a = A
    · subst ha
      have hinj : Function.Injective (Option.map f) := Option.map_injective hf
      exact hinj hB
    · by_cases hb : a = B
      · subst hb; rw [hxB, hyB]
      · simpa [ha, hb] using h

-- 6.
def closedW : Expr := ⟨1, fun a => if a = 0 then some 0 else none⟩
def perfectW : Expr := ⟨1, fun a => if a = 1 then some 0 else none⟩
def stableW : Expr := ⟨1, fun a => if a = 1 then some 1 else none⟩
def modelWorld : List Expr := [closedW, perfectW, stableW]

theorem perfect_ne_stable : perfectW ≠ stableW := by
  intro h
  have := congrFun (congrArg Expr.ax h) 1
  simp [perfectW, stableW] at this

theorem model_necessary : Necessary modelWorld 1 := by
  refine ⟨perfectW, by simp [modelWorld], stableW, by simp [modelWorld], perfect_ne_stable, ?_⟩
  refine Expr.ext' (by rfl) ?_
  intro a
  by_cases h : a = 1 <;> simp [strip, perfectW, stableW, h]

theorem closed_ne_perfect : closedW ≠ perfectW := by
  intro h
  have := congrFun (congrArg Expr.ax h) 0
  simp [closedW, perfectW] at this

theorem closed_ne_stable : closedW ≠ stableW := by
  intro h
  have := congrFun (congrArg Expr.ax h) 0
  simp [closedW, stableW] at this

theorem model_not_truth (f : Nat → Nat)
    (h0 : f 0 = 0 ∨ f 0 = 1) (h1 : f 1 = 0 ∨ f 1 = 1) (hne : f 0 ≠ f 1) :
    Collides modelWorld 1 0 f := by
  by_cases hf0 : f 0 = 0
  · refine ⟨closedW, by simp [modelWorld], perfectW, by simp [modelWorld], closed_ne_perfect, ?_⟩
    refine Expr.ext' (by rfl) ?_
    intro a
    by_cases h1' : a = 1
    · subst h1'; simp [merge, closedW, perfectW]
    · by_cases h0' : a = 0
      · subst h0'; simp [merge, closedW, perfectW, hf0]
      · simp [merge, closedW, perfectW, h1', h0']
  · have hf1 : f 1 = 0 := by omega
    refine ⟨closedW, by simp [modelWorld], stableW, by simp [modelWorld], closed_ne_stable, ?_⟩
    refine Expr.ext' (by rfl) ?_
    intro a
    by_cases h1' : a = 1
    · subst h1'; simp [merge, closedW, stableW]
    · by_cases h0' : a = 0
      · subst h0'; simp [merge, closedW, stableW, hf1]
      · simp [merge, closedW, stableW, h1', h0']

-- 追加（事前登録なし。「同じ」の根拠にならないことの形式化）
-- 7. 衝突は、ノードを足しても消えない。
theorem collides_mono (W W' : List Expr) (A B : Nat) (f : Nat → Nat)
    (h : ∀ x ∈ W, x ∈ W') : Collides W A B f → Collides W' A B f := by
  rintro ⟨x, hx, y, hy, hne, heq⟩
  exact ⟨x, h x hx, y, h y hy, hne, heq⟩

-- 8. 衝突がない世界が、ノードを足すと、衝突がある世界になる（model と truth、f = id）。
def smallWorld : List Expr := [perfectW, stableW]

theorem small_no_collision : ¬ Collides smallWorld 1 0 id := by
  rintro ⟨x, hx, y, hy, hne, heq⟩
  simp [smallWorld] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact hne rfl
  · have := congrFun (congrArg Expr.ax heq) 0
    simp [merge, perfectW, stableW] at this
  · have := congrFun (congrArg Expr.ax heq) 0
    simp [merge, perfectW, stableW] at this
  · exact hne rfl

theorem small_sub_model : ∀ x ∈ smallWorld, x ∈ modelWorld := by
  intro x hx
  simp [smallWorld, modelWorld] at hx ⊢
  rcases hx with h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem verdict_overturned :
    ¬ Collides smallWorld 1 0 id ∧ Collides modelWorld 1 0 id :=
  ⟨small_no_collision, model_not_truth id (by simp) (by simp) (by simp)⟩

#print axioms collides_mono
#print axioms verdict_overturned
