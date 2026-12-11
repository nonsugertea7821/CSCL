/- 限界の確認 #95〜#112 の命題（証明）。 -/
namespace A39

/-! ## 実験AF の Sys と Twin（最大の双模倣） -/
structure Sys where
  lit : Nat → Nat
  refs : Nat → List Nat

def IsBisim (S : Sys) (R : Nat → Nat → Prop) : Prop :=
  ∀ x y, R x y → S.lit x = S.lit y ∧ (S.refs x).length = (S.refs y).length ∧
    ∀ (i a b : Nat), (S.refs x)[i]? = some a → (S.refs y)[i]? = some b → R a b

def Twin (S : Sys) (x y : Nat) : Prop := ∃ R, IsBisim S R ∧ R x y

theorem twin_unfold (S : Sys) (x y : Nat) :
    Twin S x y ↔ S.lit x = S.lit y ∧ (S.refs x).length = (S.refs y).length ∧
      ∀ (i a b : Nat), (S.refs x)[i]? = some a → (S.refs y)[i]? = some b → Twin S a b := by
  constructor
  · rintro ⟨R, hb, hR⟩
    obtain ⟨hl, hn, hi⟩ := hb x y hR
    exact ⟨hl, hn, fun i a b ha hb' => ⟨R, hb, hi i a b ha hb'⟩⟩
  · rintro ⟨hl, hn, hi⟩
    refine ⟨fun a b => Twin S a b ∨ (a = x ∧ b = y), ?_, Or.inr ⟨rfl, rfl⟩⟩
    intro a b hab
    rcases hab with ht | ⟨ha, hb⟩
    · obtain ⟨R, hb, hR⟩ := ht
      obtain ⟨hl', hn', hi'⟩ := hb a b hR
      exact ⟨hl', hn', fun i a' b' ha hb' => Or.inl ⟨R, hb, hi' i a' b' ha hb'⟩⟩
    · subst ha; subst hb
      exact ⟨hl, hn, fun i a b ha hb' => Or.inl (hi i a b ha hb')⟩

-- #95
theorem same_def_twin (S : Sys) (a b : Nat) (hl : S.lit a = S.lit b) (hr : S.refs a = S.refs b) :
    Twin S a b := by
  refine ⟨fun x y => x = y ∨ (x = a ∧ y = b), ?_, Or.inr ⟨rfl, rfl⟩⟩
  intro x y h
  rcases h with rfl | ⟨rfl, rfl⟩
  · refine ⟨rfl, rfl, ?_⟩
    intro i a' b' ha hb
    rw [ha] at hb
    exact Or.inl (Option.some.inj hb)
  · refine ⟨hl, by rw [hr], ?_⟩
    intro i a' b' ha hb
    rw [hr] at ha
    rw [ha] at hb
    exact Or.inl (Option.some.inj hb)

theorem structural_judgment_same (S : Sys) (f : Nat → Bool) (hf : ∀ x y, Twin S x y → f x = f y)
    (a b : Nat) (hl : S.lit a = S.lit b) (hr : S.refs a = S.refs b) : f a = f b := by
  exact hf a b (same_def_twin S a b hl hr)

theorem meaning_not_structural :
    ∃ (S : Sys) (a b : Nat) (g : Nat → Bool), Twin S a b ∧ g a ≠ g b := by
  exact ⟨⟨fun _ => 0, fun _ => []⟩, 0, 1, fun n => decide (n = 0), same_def_twin _ 0 1 rfl rfl, by decide⟩

/-! ## 軸のノードの小さなモデル: (リテラル, 軸, 値) -/
structure N where
  lit : Nat
  ax : Nat
  val : Nat
  deriving DecidableEq

def classes {β : Type} [DecidableEq β] (key : N → β) (W : List N) : Nat := (W.map key).eraseDups.length
def withAx (n : N) : Nat × Nat := (n.lit, n.ax)
def noAx (n : N) : Nat × Nat := (n.lit, 0)

/-- 軸が違うために比べられない組の数（i < j で軸が違う） -/
def blocked : List N → Nat
  | [] => 0
  | x :: xs => (xs.filter fun y => decide (y.ax ≠ x.ax)).length + blocked xs

-- #96
theorem class_measure_misses_effect :
    ∃ W : List N, classes withAx W = classes noAx W ∧ 0 < blocked W := by
  exact ⟨[⟨1, 1, 0⟩, ⟨2, 2, 0⟩], by decide, by decide⟩

-- #98
theorem measure_world_dependent :
    ∃ W1 W2 : List N, classes withAx W1 = classes noAx W1 ∧ classes withAx W2 ≠ classes noAx W2 := by
  exact ⟨[⟨1, 1, 0⟩, ⟨2, 2, 0⟩], [⟨1, 1, 0⟩, ⟨1, 2, 0⟩], by decide, by decide⟩

-- #97: 履歴。コミットごとの (パス, 名前) の列
def firstByPath (h : List (List (Nat × Nat))) (p : Nat × Nat) : Option Nat :=
  h.findIdx? fun s => s.contains p
def firstByName (h : List (List (Nat × Nat))) (n : Nat) : Option Nat :=
  h.findIdx? fun s => s.any fun q => q.2 == n

theorem move_shifts_first_seen :
    ∃ (h : List (List (Nat × Nat))) (p : Nat × Nat), firstByName h p.2 = some 0 ∧ firstByPath h p = some 3 := by
  exact ⟨[[(0, 5)], [(0, 5)], [(0, 5)], [(1, 5)]], (1, 5), by decide, by decide⟩

-- #99・#110: 鍵
abbrev Node := Nat → Nat
def upd (n : Node) (k v : Nat) : Node := fun j => if j = k then v else n j
def Reads (R : List Nat) (law : Node → Bool) : Prop := ∀ n m : Node, (∀ k ∈ R, n k = m k) → law n = law m

theorem unread_key_irrelevant (R : List Nat) (law : Node → Bool) (h : Reads R law) (k : Nat) (hk : k ∉ R)
    (n : Node) (v : Nat) : law (upd n k v) = law n := by
  apply h
  intro j hj
  have hjk : j ≠ k := fun e => hk (e ▸ hj)
  simp [upd, hjk]

theorem read_key_can_matter :
    ∃ (R : List Nat) (law : Node → Bool) (k : Nat) (n : Node) (v : Nat),
      Reads R law ∧ k ∈ R ∧ law (upd n k v) ≠ law n := by
  refine ⟨[0], fun n => decide (n 0 = 0), 0, fun _ => 0, 1, ?_, by simp, by simp [upd]⟩
  intro n m h
  have := h 0 (by simp)
  simp [this]

theorem extra_key_changes_classes :
    ∃ W : List N, classes (fun n => n.lit) W ≠ classes (fun n => (n.lit, n.val)) W := by
  exact ⟨[⟨1, 0, 0⟩, ⟨1, 0, 1⟩], by decide⟩

-- #100: 範囲
theorem scope_closed :
    ∃ (f g : Nat → Nat) (D : List Nat) (x : Nat), (∀ y ∈ D, f y = g y) ∧ x ∉ D ∧ f x ≠ g x := by
  exact ⟨id, fun x => if x = 0 then 0 else x + 1, [0], 1, by decide, by decide, by decide⟩

/-! ## 書き換えと衝突 -/
def collides (W : List N) (ρ : N → N) : Prop := ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ ρ x = ρ y

-- #101
theorem rewrite_world_dependent :
    ∃ (ρ : N → N) (W1 W2 : List N), collides W1 ρ ∧ ¬ collides W2 ρ := by
  refine ⟨fun n => ⟨n.lit, 0, 0⟩, [⟨1, 1, 0⟩, ⟨1, 2, 0⟩], [⟨1, 1, 0⟩, ⟨2, 2, 0⟩], ?_, ?_⟩
  · unfold collides; decide
  · unfold collides; decide

-- #102: 軸 A を B に同一視し、値を f で写す
def identify (A B : Nat) (f : Nat → Nat) (n : N) : N :=
  if n.ax = A then ⟨n.lit, B, f n.val⟩ else n

theorem identify_unit_collides :
    ∃ (A B : Nat) (f : Nat → Nat) (W : List N), A ≠ B ∧ collides W (identify A B f) := by
  exact ⟨1, 2, fun v => v / 150, [⟨1, 1, 150⟩, ⟨1, 2, 1⟩], by decide, by unfold collides identify; decide⟩

theorem identify_nonunit_no_collide :
    ∃ (A B : Nat) (f : Nat → Nat) (W : List N), A ≠ B ∧ ¬ collides W (identify A B f) := by
  exact ⟨1, 2, fun v => v, [⟨1, 1, 0⟩, ⟨1, 2, 1⟩], by decide, by unfold collides identify; decide⟩

-- #103: k 値の全単射の数
def allMaps : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | k + 1, m => (allMaps k m).flatMap fun l => (List.range m).map fun v => v :: l

def bijections (k : Nat) : Nat := ((allMaps k k).filter fun l => l.Nodup).length

theorem bijections_count : bijections 2 = 2 ∧ bijections 3 = 6 ∧ bijections 4 = 24 := by
  decide

theorem noninjective_collides :
    ∃ (f : Nat → Nat) (W : List N), (∃ x y : Nat, x ≠ y ∧ f x = f y) ∧ collides W (identify 0 1 f) := by
  exact ⟨fun _ => 0, [⟨1, 0, 0⟩, ⟨1, 0, 1⟩], ⟨0, 1, by decide, rfl⟩, by unfold collides identify; decide⟩

-- #105・#106
theorem collides_mono (W W' : List N) (hsub : ∀ x ∈ W, x ∈ W') (ρ : N → N) :
    collides W ρ → collides W' ρ := by
  rintro ⟨x, hx, y, hy, hne, he⟩
  exact ⟨x, hsub x hx, y, hsub y hy, hne, he⟩

theorem collides_iff_not_injOn (W : List N) (ρ : N → N) :
    collides W ρ ↔ ¬ (∀ x ∈ W, ∀ y ∈ W, ρ x = ρ y → x = y) := by
  constructor
  · rintro ⟨x, hx, y, hy, hne, he⟩ hinj
    exact hne (hinj x hx y hy he)
  · intro h
    apply Classical.byContradiction
    intro hno
    apply h
    intro x hx y hy he
    apply Classical.byContradiction
    intro hne
    exact hno ⟨x, hx, y, hy, hne, he⟩

-- #104・#109・#111: 参照
theorem refs_separate : ∃ (S : Sys) (a b : Nat), S.lit a = S.lit b ∧ ¬ Twin S a b := by
  refine ⟨⟨fun n => if n = 2 then 1 else 0, fun n => if n = 0 then [2] else if n = 1 then [3] else []⟩, 0, 1, by simp, ?_⟩
  intro h
  have h1 := ((twin_unfold _ 0 1).mp h).2.2 0 2 3 (by simp) (by simp)
  have h2 := ((twin_unfold _ 2 3).mp h1).1
  simp at h2

/-- 順序のある参照と、順序を除いた比べ -/
theorem positional_vs_unordered :
    ∃ (S : Sys) (a b : Nat), ¬ Twin S a b ∧ (S.refs a).Perm (S.refs b) := by
  refine ⟨⟨fun n => if n = 2 then 1 else 0, fun n => if n = 0 then [2, 3] else if n = 1 then [3, 2] else []⟩, 0, 1, ?_, by decide⟩
  intro h
  have h1 := ((twin_unfold _ 0 1).mp h).2.2 0 2 3 (by simp) (by simp)
  have h2 := ((twin_unfold _ 2 3).mp h1).1
  simp at h2

/-- 換算の数が同じリテラルでも、換算の相手を参照にすると、相手の構造が違えば Twin でない -/
theorem conv_ref_vs_literal :
    ∃ (S : Sys) (a b r1 r2 : Nat), S.lit r1 = S.lit r2 ∧ S.refs a = [r1] ∧ S.refs b = [r2] ∧
      S.lit a = S.lit b ∧ ¬ Twin S a b := by
  refine ⟨⟨fun n => if n = 2 ∨ n = 3 then 150 else 0, fun n => if n = 0 then [2] else if n = 1 then [3] else if n = 2 then [4] else []⟩, 0, 1, 2, 3, by simp, by simp, by simp, by simp, ?_⟩
  intro h
  have h1 := ((twin_unfold _ 0 1).mp h).2.2 0 2 3 (by simp) (by simp)
  have h2 := ((twin_unfold _ 2 3).mp h1).2.1
  simp at h2

-- #108: 法則を足すと違反は増えるだけ
structure M where
  name : Nat
  lit : Nat
  deriving DecidableEq

def oneName (W : List M) : Prop := ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ x.name = y.name
def oneStructure (W : List M) : Prop := ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ x.lit = y.lit

theorem violations_mono (W W' : List M) (hsub : ∀ x ∈ W, x ∈ W') : oneName W → oneName W' := by
  rintro ⟨x, hx, y, hy, hne, he⟩
  exact ⟨x, hsub x hx, y, hsub y hy, hne, he⟩

theorem one_name_only_violation : ∃ W : List M, oneName W ∧ ¬ oneStructure W := by
  exact ⟨[⟨1, 5⟩, ⟨1, 6⟩], by unfold oneName; decide, by unfold oneStructure; decide⟩

-- #112: 自己同型
theorem twin_preserved_by_automorphism (S : Sys) (σ : Nat → Nat)
    (hl : ∀ x, S.lit (σ x) = S.lit x) (hr : ∀ x, S.refs (σ x) = (S.refs x).map σ) (a b : Nat) :
    Twin S a b → Twin S (σ a) (σ b) := by
  rintro ⟨R, hb, hR⟩
  refine ⟨fun x y => ∃ c d, R c d ∧ x = σ c ∧ y = σ d, ?_, ⟨a, b, hR, rfl, rfl⟩⟩
  rintro x y ⟨c, d, hcd, rfl, rfl⟩
  obtain ⟨hl1, hn, hi⟩ := hb c d hcd
  refine ⟨by rw [hl c, hl d]; exact hl1, by rw [hr c, hr d]; simpa using hn, ?_⟩
  intro i a' b' ha hb'
  rw [hr c, List.getElem?_map] at ha
  rw [hr d, List.getElem?_map] at hb'
  cases hc : (S.refs c)[i]? with
  | none => simp [hc] at ha
  | some c' =>
    cases hd : (S.refs d)[i]? with
    | none => simp [hd] at hb'
    | some d' =>
      simp [hc] at ha
      simp [hd] at hb'
      exact ⟨c', d', hi i c' d' hc hd, ha.symm, hb'.symm⟩

theorem no_automorphism_pair_differs :
    ∃ (S : Sys) (a b c d : Nat), Twin S a b ∧ ¬ Twin S c d := by
  refine ⟨⟨fun n => if n = 2 then 1 else 0, fun _ => []⟩, 0, 1, 2, 3, same_def_twin _ 0 1 rfl rfl, ?_⟩
  intro h
  have := ((twin_unfold _ 2 3).mp h).1
  simp at this

end A39
