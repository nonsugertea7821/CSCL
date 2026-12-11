/- 限界の確認 #78・#79・#80・#81・#84 の命題（証明）。 -/
namespace P6

/-! ## #78 有限の一覧の上の更新は、一覧の大きさ以内の段で変わらなくなる -/
/-- 文の集まり: 一覧 U（Fin n）の部分集合 -/
abbrev Set' (n : Nat) := Fin n → Bool

def iter {n : Nat} (step : Set' n → Set' n) (s0 : Set' n) : Nat → Set' n
  | 0 => s0
  | k + 1 => step (iter step s0 k)

theorem stabilizes_by_card (n : Nat) (step : Set' n → Set' n)
    (hinfl : ∀ s i, s i = true → step s i = true) (s0 : Set' n) :
    step (iter step s0 n) = iter step s0 n := by
  have countP_lt : ∀ (l : List (Fin n)) (s t : Fin n → Bool), (∀ x, s x = true → t x = true) →
      ∀ i, i ∈ l → s i = false → t i = true → l.countP s < l.countP t := by
    intro l s t h i hi hs ht
    induction l with
    | nil => simp at hi
    | cons x xs ih =>
      have hmono : xs.countP s ≤ xs.countP t := List.countP_mono_left (fun a _ ha => h a ha)
      have hx : (if s x = true then 1 else 0) ≤ (if t x = true then 1 else 0) := by
        cases hsx : s x with
        | false => simp
        | true => simp [h x hsx]
      rcases List.mem_cons.mp hi with rfl | hxs
      · simp [List.countP_cons, hs, ht]; omega
      · have := ih hxs
        simp only [List.countP_cons]
        omega
  let cnt : Set' n → Nat := fun s => (List.finRange n).countP (fun i => s i)
  have hcnt : ∀ s, cnt s ≤ n := by
    intro s
    have := List.countP_le_length (p := fun i => s i) (l := List.finRange n)
    simpa using this
  have hstep : ∀ k, (∀ j, j < k → step (iter step s0 j) ≠ iter step s0 j) → k ≤ cnt (iter step s0 k) := by
    intro k
    induction k with
    | zero => intro _; omega
    | succ k ih =>
      intro hall
      have h1 := ih (fun j hj => hall j (by omega))
      have hne := hall k (by omega)
      have : ∃ i, iter step s0 k i = false ∧ step (iter step s0 k) i = true := by
        apply Classical.byContradiction
        intro hno
        apply hne
        funext i
        cases hs : iter step s0 k i with
        | true => exact hinfl _ _ hs
        | false =>
          cases ht : step (iter step s0 k) i with
          | false => rfl
          | true => exact absurd ⟨i, hs, ht⟩ hno
      obtain ⟨i, hi1, hi2⟩ := this
      have hlt : cnt (iter step s0 k) < cnt (step (iter step s0 k)) :=
        countP_lt _ _ _ (fun x hx => hinfl _ x hx) i (List.mem_finRange i) hi1 hi2
      show k + 1 ≤ cnt (step (iter step s0 k))
      omega
  have hfix : ∀ j, step (iter step s0 j) = iter step s0 j → ∀ k, iter step s0 (j + k) = iter step s0 j := by
    intro j hj k
    induction k with
    | zero => rfl
    | succ k ih => show step (iter step s0 (j + k)) = _; rw [ih]; exact hj
  by_cases hex : ∃ j, j ≤ n ∧ step (iter step s0 j) = iter step s0 j
  · obtain ⟨j, hjn, hj⟩ := hex
    have e1 := hfix j hj (n - j)
    have e2 := hfix j hj (n + 1 - j)
    have h1 : j + (n - j) = n := by omega
    have h2 : j + (n + 1 - j) = n + 1 := by omega
    rw [h1] at e1
    rw [h2] at e2
    show iter step s0 (n + 1) = iter step s0 n
    rw [e1, e2]
  · exfalso
    have hall : ∀ j, j < n + 1 → step (iter step s0 j) ≠ iter step s0 j := by
      intro j hj heq
      exact hex ⟨j, by omega, heq⟩
    have := hstep (n + 1) hall
    have := hcnt (iter step s0 (n + 1))
    omega

/-! ## #79 実装の更新関数とモデルの更新関数 -/
def iterate {α : Type} (f : α → α) : Nat → α → α
  | 0, a => a
  | k + 1, a => f (iterate f k a)

theorem iterates_eq_of_step_eq {α : Type} (f g : α → α) (h : ∀ a, f a = g a) (k : Nat) (a : α) :
    iterate f k a = iterate g k a := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iterate]; rw [ih, h]

theorem limits_agree_stages_differ :
    ∃ f g : Nat → Nat, iterate f 5 0 = iterate g 5 0 ∧ ∃ k, iterate f k 0 ≠ iterate g k 0 := by
  refine ⟨fun x => if x < 5 then x + 1 else 5, fun x => if x < 4 then x + 2 else 5, ?_, ?_⟩
  · decide
  · exact ⟨1, by decide⟩

/-! ## #80 Tainted は必要条件でない -/
/-- 規則: 頭の原子、肯定の前提、否定の前提（原子は番号） -/
structure Rule where
  head : Nat
  pos : List Nat
  neg : List Nat

/-- 閉世界に依存しうる: 否定の前提をもつ規則が頭に持つ原子（直接の場合） -/
def Tainted (prog : List Rule) (a : Nat) : Prop := ∃ r ∈ prog, r.head = a ∧ r.neg ≠ []

/-- 一階の論理のモデル: すべての規則を満たす解釈（原子の真偽） -/
def Models (prog : List Rule) (I : Nat → Prop) : Prop :=
  ∀ r ∈ prog, (∀ p ∈ r.pos, I p) → (∀ q ∈ r.neg, ¬ I q) → I r.head

/-- 帰結: 事実 facts を含むすべてのモデルで真 -/
def Entails (prog : List Rule) (facts : List Nat) (a : Nat) : Prop :=
  ∀ I : Nat → Prop, Models prog I → (∀ f ∈ facts, I f) → I a

theorem tainted_not_necessary :
    ∃ (prog : List Rule) (facts : List Nat) (a : Nat), Tainted prog a ∧ Entails prog facts a := by
  refine ⟨[⟨1, [0], []⟩, ⟨1, [0], [2]⟩], [0], 1, ⟨⟨1, [0], [2]⟩, by simp, rfl, by simp⟩, ?_⟩
  intro I hI hf
  exact hI ⟨1, [0], []⟩ (by simp) (by simpa using hf 0 (by simp)) (by simp)

/-! ## #81 該当数 -/
def coverage {α : Type} (p : α → Bool) (rs : List α) : Nat := rs.countP p

theorem coverage_eq_of_agree {α : Type} (p q : α → Bool) (rs : List α)
    (h : ∀ r ∈ rs, p r = q r) : coverage p rs = coverage q rs := by
  unfold coverage
  exact List.countP_congr (fun a ha => by simp [h a ha])

theorem coverage_differs :
    ∃ (p q : Nat → Bool) (rs : List Nat), (∀ r ∈ rs.tail, p r = q r) ∧ coverage p rs ≠ coverage q rs := by
  refine ⟨fun _ => true, fun r => decide (r ≠ 0), [0, 1], ?_, ?_⟩
  · intro r hr; simp at hr; simp [hr]
  · decide

/-! ## #84 持ち上げ -/
/-- 類の大きさ m の中に、k 個の互いに ≠ の変数を別々の元に割り当てる -/
def Liftable (k m : Nat) : Prop := ∃ f : Fin k → Fin m, ∀ i j, i ≠ j → f i ≠ f j

theorem liftable_iff (k m : Nat) : Liftable k m ↔ k ≤ m := by
  constructor
  · rintro ⟨f, hf⟩
    let l := (List.finRange k).map fun i => (f i).val
    have hnd : l.Nodup :=
      List.Pairwise.map (fun i => (f i).val) (fun a b hab h => hf a b hab (Fin.ext h)) (List.nodup_finRange k)
    have hsub : l ⊆ List.range m := by
      intro a ha
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      exact List.mem_range.mpr (f i).2
    have := List.Nodup.length_le_of_subset hnd hsub
    simpa [l] using this
  · intro h
    refine ⟨fun i => ⟨i.val, by omega⟩, ?_⟩
    intro i j hij hf
    exact hij (Fin.ext (by simpa using congrArg Fin.val hf))

end P6
