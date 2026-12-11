/- 限界の確認 #107 の命題（証明）。Sys・IsBisim・Twin・Dist は実験AF（exp/af-distinction-regress-lean）と同じ。 -/
namespace A39s

structure Sys where
  lit : Nat → Nat
  refs : Nat → List Nat

def IsBisim (S : Sys) (R : Nat → Nat → Prop) : Prop :=
  ∀ x y, R x y → S.lit x = S.lit y ∧ (S.refs x).length = (S.refs y).length ∧
    ∀ (i a b : Nat), (S.refs x)[i]? = some a → (S.refs y)[i]? = some b → R a b

def Twin (S : Sys) (x y : Nat) : Prop := ∃ R, IsBisim S R ∧ R x y

def Dist (S : Sys) : Nat → Nat → Nat → Prop
  | 0, x, y => S.lit x ≠ S.lit y ∨ (S.refs x).length ≠ (S.refs y).length
  | k + 1, x, y => Dist S k x y ∨
      ∃ (i a b : Nat), (S.refs x)[i]? = some a ∧ (S.refs y)[i]? = some b ∧ Dist S k a b

/-- 分割の細分の第 k 段の同値（参照の並びは順序つき）。第 0 段は全部同じ類。 -/
def E (S : Sys) : Nat → Nat → Nat → Prop
  | 0, _, _ => True
  | k + 1, x, y => E S k x y ∧ S.lit x = S.lit y ∧ (S.refs x).length = (S.refs y).length ∧
      ∀ (i a b : Nat), (S.refs x)[i]? = some a → (S.refs y)[i]? = some b → E S k a b

theorem twin_iff_no_witness (S : Sys) (x y : Nat) :
    Twin S x y ↔ ∀ k, ¬ Dist S k x y := by
  have bisim_nodist : ∀ (R : Nat → Nat → Prop), IsBisim S R → ∀ k x y, R x y → ¬ Dist S k x y := by
    intro R hb k
    induction k with
    | zero =>
      intro x y hR hD
      obtain ⟨hl, hn, _⟩ := hb x y hR
      unfold Dist at hD
      rcases hD with h | h
      · exact h hl
      · exact h hn
    | succ k ih =>
      intro x y hR hD
      unfold Dist at hD
      rcases hD with h | ⟨i, a, b, ha, hb', hd⟩
      · exact ih x y hR h
      · exact ih a b ((hb x y hR).2.2 i a b ha hb') hd
  constructor
  · rintro ⟨R, hb, hR⟩ k
    exact bisim_nodist R hb k x y hR
  · intro h
    refine ⟨fun a b => ∀ k, ¬ Dist S k a b, ?_, h⟩
    intro a b hab
    refine ⟨?_, ?_, ?_⟩
    · refine Classical.byContradiction fun hne => hab 0 ?_
      unfold Dist; exact Or.inl hne
    · refine Classical.byContradiction fun hne => hab 0 ?_
      unfold Dist; exact Or.inr hne
    · intro i a' b' ha hb k hd
      exact hab (k + 1) (by unfold Dist; exact Or.inr ⟨i, a', b', ha, hb, hd⟩)

theorem E_succ_iff_dist (S : Sys) (k x y : Nat) : E S (k + 1) x y ↔ ¬ Dist S k x y := by
  have d0 : ∀ k x y, Dist S 0 x y → Dist S k x y := by
    intro k
    induction k with
    | zero => intro x y h; exact h
    | succ k ih => intro x y h; unfold Dist; exact Or.inl (ih x y h)
  induction k generalizing x y with
  | zero =>
    constructor
    · rintro ⟨_, hl, hn, _⟩ hd
      unfold Dist at hd
      rcases hd with h | h
      · exact h hl
      · exact h hn
    · intro hd
      refine ⟨trivial, ?_, ?_, fun _ _ _ _ _ => trivial⟩
      · exact Classical.byContradiction fun hne => hd (by unfold Dist; exact Or.inl hne)
      · exact Classical.byContradiction fun hne => hd (by unfold Dist; exact Or.inr hne)
  | succ k ih =>
    constructor
    · rintro ⟨h1, hl, hn, h4⟩ hd
      unfold Dist at hd
      rcases hd with hd | ⟨i, a, b, ha, hb, hd⟩
      · exact (ih x y).1 h1 hd
      · exact (ih a b).1 (h4 i a b ha hb) hd
    · intro hnd
      have h1 : E S (k + 1) x y := (ih x y).2 (fun hd => hnd (by unfold Dist; exact Or.inl hd))
      refine ⟨h1, ?_, ?_, ?_⟩
      · exact Classical.byContradiction fun hne => hnd (d0 (k + 1) x y (by unfold Dist; exact Or.inl hne))
      · exact Classical.byContradiction fun hne => hnd (d0 (k + 1) x y (by unfold Dist; exact Or.inr hne))
      · intro i a b ha hb
        exact (ih a b).2 (fun hd => hnd (by unfold Dist; exact Or.inr ⟨i, a, b, ha, hb, hd⟩))

theorem stable_on_nodes_is_twin (S : Sys) (n : Nat) (hc : ∀ x, x < n → ∀ a ∈ S.refs x, a < n) (k : Nat)
    (h : ∀ x y, x < n → y < n → (E S (k + 1) x y ↔ E S k x y)) :
    ∀ x y, x < n → y < n → (E S k x y ↔ Twin S x y) := by
  have mem_of : ∀ x i a, (S.refs x)[i]? = some a → a ∈ S.refs x := fun x i a h => List.mem_of_getElem? h
  have anti : ∀ m j x y, E S (m + j) x y → E S m x y := by
    intro m j
    induction j with
    | zero => intro x y h; exact h
    | succ j ih => intro x y h; exact ih x y h.1
  have stay : ∀ j x y, x < n → y < n → (E S (k + j) x y ↔ E S k x y) := by
    intro j
    induction j with
    | zero => intro x y _ _; exact Iff.rfl
    | succ j ih =>
      intro x y hx hy
      have step : E S (k + j + 1) x y ↔ E S (k + 1) x y := by
        show (E S (k + j) x y ∧ S.lit x = S.lit y ∧ (S.refs x).length = (S.refs y).length ∧
            ∀ (i a b : Nat), (S.refs x)[i]? = some a → (S.refs y)[i]? = some b → E S (k + j) a b) ↔
          (E S k x y ∧ S.lit x = S.lit y ∧ (S.refs x).length = (S.refs y).length ∧
            ∀ (i a b : Nat), (S.refs x)[i]? = some a → (S.refs y)[i]? = some b → E S k a b)
        constructor
        · rintro ⟨h1, hl, hn, h4⟩
          exact ⟨(ih x y hx hy).1 h1, hl, hn, fun i a b ha hb =>
            (ih a b (hc x hx a (mem_of x i a ha)) (hc y hy b (mem_of y i b hb))).1 (h4 i a b ha hb)⟩
        · rintro ⟨h1, hl, hn, h4⟩
          exact ⟨(ih x y hx hy).2 h1, hl, hn, fun i a b ha hb =>
            (ih a b (hc x hx a (mem_of x i a ha)) (hc y hy b (mem_of y i b hb))).2 (h4 i a b ha hb)⟩
      exact step.trans (h x y hx hy)
  intro x y hx hy
  constructor
  · intro hE
    rw [twin_iff_no_witness]
    intro m
    have h1 : E S ((m + 1) + k) x y := by
      rw [Nat.add_comm]
      exact (stay (m + 1) x y hx hy).2 hE
    exact (E_succ_iff_dist S m x y).1 (anti (m + 1) k x y h1)
  · intro ht
    cases k with
    | zero => exact trivial
    | succ k' => exact (E_succ_iff_dist S k' x y).2 ((twin_iff_no_witness S x y).1 ht k')

theorem refinement_terminates (S : Sys) (n : Nat) (hc : ∀ x, x < n → ∀ a ∈ S.refs x, a < n) :
    ∃ k, k ≤ n * n ∧ ∀ x y, x < n → y < n → (E S (k + 1) x y ↔ E S k x y) := by
  classical
  have lt_countP : ∀ (l : List (Nat × Nat)) (p q : Nat × Nat → Bool), (∀ a, p a = true → q a = true) →
      ∀ a ∈ l, q a = true → p a = false → l.countP p < l.countP q := by
    intro l p q hpq
    induction l with
    | nil => intro a ha; simp at ha
    | cons b t ih =>
      intro a ha hqa hpa
      have hle : t.countP p ≤ t.countP q := List.countP_mono_left (fun c _ hc => hpq c hc)
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · simp [List.countP_cons, hqa, hpa]
        omega
      · have := ih a ha hqa hpa
        have hb : (if p b = true then 1 else 0) ≤ (if q b = true then 1 else 0) := by
          by_cases h : p b = true
          · simp [h, hpq b h]
          · simp [h]
        simp only [List.countP_cons]
        omega
  let ps : List (Nat × Nat) := (List.range n).flatMap fun x => (List.range n).map fun y => (x, y)
  have hlen : ps.length = n * n := by
    simp [ps, List.length_flatMap, List.map_const']
  have hmem : ∀ x y, x < n → y < n → (x, y) ∈ ps := by
    intro x y hx hy
    simp [ps, List.mem_flatMap, List.mem_range, hx, hy]
  let cnt : Nat → Nat := fun k => ps.countP fun p => decide (E S k p.1 p.2)
  apply Classical.byContradiction
  intro hno
  have hns : ∀ k, k ≤ n * n → ∃ x y, x < n ∧ y < n ∧ ¬ (E S (k + 1) x y ↔ E S k x y) := by
    intro k hk
    apply Classical.byContradiction
    intro hc
    exact hno ⟨k, hk, fun x y hx hy => Classical.byContradiction fun hh => hc ⟨x, y, hx, hy, hh⟩⟩
  have dec : ∀ k, k ≤ n * n → cnt (k + 1) < cnt k := by
    intro k hk
    obtain ⟨x, y, hx, hy, hne⟩ := hns k hk
    have hEk : E S k x y := by
      apply Classical.byContradiction
      intro h0
      exact hne ⟨fun h => h.1, fun h => absurd h h0⟩
    have hnk : ¬ E S (k + 1) x y := fun h => hne ⟨fun _ => hEk, fun _ => h⟩
    exact lt_countP ps (fun p => decide (E S (k + 1) p.1 p.2)) (fun p => decide (E S k p.1 p.2))
      (fun p hp => by simp at hp ⊢; exact hp.1) (x, y) (hmem x y hx hy) (by simp [hEk]) (by simp [hnk])
  have bound : ∀ j, j ≤ n * n + 1 → cnt j + j ≤ cnt 0 := by
    intro j
    induction j with
    | zero => intro _; omega
    | succ j ih =>
      intro hj
      have := ih (by omega)
      have := dec j (by omega)
      omega
  have h0 : cnt 0 ≤ n * n := by
    have : ps.countP (fun p => decide (E S 0 p.1 p.2)) ≤ ps.length := List.countP_le_length
    rw [hlen] at this
    exact this
  have := bound (n * n + 1) (by omega)
  omega

/-- 挿入ソート（昇順）。`sig_classes` の `sorted(canon(v))` に当たる -/
def ins (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: t => if a ≤ b then a :: b :: t else b :: ins a t

def isort : List Nat → List Nat
  | [] => []
  | a :: t => ins a (isort t)

/-- 類の番号 c のもとで、ノード z の鍵 = （今の類、リテラル、参照先の類の昇順の列） -/
def uKey (S : Sys) (c : Nat → Nat) (z : Nat) : Nat × Nat × List Nat :=
  (c z, S.lit z, isort ((S.refs z).map c))

/-- 鍵が同じノードのうち、最初のノードの位置を、新しい類の番号にする（番号の付け直し） -/
def uStep (S : Sys) (ns : List Nat) (c : Nat → Nat) : Nat → Nat :=
  fun x => ((ns.find? fun z => uKey S c z == uKey S c x).getD 0)

def uCls (S : Sys) (ns : List Nat) : Nat → Nat → Nat
  | 0 => fun _ => 0
  | k + 1 => uStep S ns (uCls S ns k)

theorem unordered_differs_from_twin :
    ∃ (S : Sys) (ns : List Nat) (x y : Nat),
      (∀ z ∈ ns, uCls S ns 4 z = uCls S ns 3 z) ∧ uCls S ns 3 x = uCls S ns 3 y ∧ ¬ Twin S x y := by
  refine ⟨⟨fun z => if z = 0 ∨ z = 3 then 0 else z, fun z => if z = 0 then [1, 2] else if z = 3 then [2, 1] else []⟩, [0, 1, 2, 3], 0, 3, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro h
    have := (twin_iff_no_witness _ _ _).1 h 1
    apply this
    unfold Dist
    exact Or.inr ⟨0, 1, 2, by decide, by decide, by unfold Dist; exact Or.inl (by decide)⟩

end A39s
