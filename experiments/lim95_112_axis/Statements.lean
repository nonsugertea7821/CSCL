/- 限界の確認 #95〜#112 の命題（事前登録）。 -/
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
  sorry

-- #95
theorem same_def_twin (S : Sys) (a b : Nat) (hl : S.lit a = S.lit b) (hr : S.refs a = S.refs b) :
    Twin S a b := by
  sorry

theorem structural_judgment_same (S : Sys) (f : Nat → Bool) (hf : ∀ x y, Twin S x y → f x = f y)
    (a b : Nat) (hl : S.lit a = S.lit b) (hr : S.refs a = S.refs b) : f a = f b := by
  sorry

theorem meaning_not_structural :
    ∃ (S : Sys) (a b : Nat) (g : Nat → Bool), Twin S a b ∧ g a ≠ g b := by
  sorry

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
  sorry

-- #98
theorem measure_world_dependent :
    ∃ W1 W2 : List N, classes withAx W1 = classes noAx W1 ∧ classes withAx W2 ≠ classes noAx W2 := by
  sorry

-- #97: 履歴。コミットごとの (パス, 名前) の列
def firstByPath (h : List (List (Nat × Nat))) (p : Nat × Nat) : Option Nat :=
  h.findIdx? fun s => s.contains p
def firstByName (h : List (List (Nat × Nat))) (n : Nat) : Option Nat :=
  h.findIdx? fun s => s.any fun q => q.2 == n

theorem move_shifts_first_seen :
    ∃ (h : List (List (Nat × Nat))) (p : Nat × Nat), firstByName h p.2 = some 0 ∧ firstByPath h p = some 3 := by
  sorry

-- #99・#110: 鍵
abbrev Node := Nat → Nat
def upd (n : Node) (k v : Nat) : Node := fun j => if j = k then v else n j
def Reads (R : List Nat) (law : Node → Bool) : Prop := ∀ n m : Node, (∀ k ∈ R, n k = m k) → law n = law m

theorem unread_key_irrelevant (R : List Nat) (law : Node → Bool) (h : Reads R law) (k : Nat) (hk : k ∉ R)
    (n : Node) (v : Nat) : law (upd n k v) = law n := by
  sorry

theorem read_key_can_matter :
    ∃ (R : List Nat) (law : Node → Bool) (k : Nat) (n : Node) (v : Nat),
      Reads R law ∧ k ∈ R ∧ law (upd n k v) ≠ law n := by
  sorry

theorem extra_key_changes_classes :
    ∃ W : List N, classes (fun n => n.lit) W ≠ classes (fun n => (n.lit, n.val)) W := by
  sorry

-- #100: 範囲
theorem scope_closed :
    ∃ (f g : Nat → Nat) (D : List Nat) (x : Nat), (∀ y ∈ D, f y = g y) ∧ x ∉ D ∧ f x ≠ g x := by
  sorry

/-! ## 書き換えと衝突 -/
def collides (W : List N) (ρ : N → N) : Prop := ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ ρ x = ρ y

-- #101
theorem rewrite_world_dependent :
    ∃ (ρ : N → N) (W1 W2 : List N), collides W1 ρ ∧ ¬ collides W2 ρ := by
  sorry

-- #102: 軸 A を B に同一視し、値を f で写す
def identify (A B : Nat) (f : Nat → Nat) (n : N) : N :=
  if n.ax = A then ⟨n.lit, B, f n.val⟩ else n

theorem identify_unit_collides :
    ∃ (A B : Nat) (f : Nat → Nat) (W : List N), A ≠ B ∧ collides W (identify A B f) := by
  sorry

theorem identify_nonunit_no_collide :
    ∃ (A B : Nat) (f : Nat → Nat) (W : List N), A ≠ B ∧ ¬ collides W (identify A B f) := by
  sorry

-- #103: k 値の全単射の数
def allMaps : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | k + 1, m => (allMaps k m).flatMap fun l => (List.range m).map fun v => v :: l

def bijections (k : Nat) : Nat := ((allMaps k k).filter fun l => l.Nodup).length

theorem bijections_count : bijections 2 = 2 ∧ bijections 3 = 6 ∧ bijections 4 = 24 := by
  sorry

theorem noninjective_collides :
    ∃ (f : Nat → Nat) (W : List N), (∃ x y : Nat, x ≠ y ∧ f x = f y) ∧ collides W (identify 0 1 f) := by
  sorry

-- #105・#106
theorem collides_mono (W W' : List N) (hsub : ∀ x ∈ W, x ∈ W') (ρ : N → N) :
    collides W ρ → collides W' ρ := by
  sorry

theorem collides_iff_not_injOn (W : List N) (ρ : N → N) :
    collides W ρ ↔ ¬ (∀ x ∈ W, ∀ y ∈ W, ρ x = ρ y → x = y) := by
  sorry

-- #104・#109・#111: 参照
theorem refs_separate : ∃ (S : Sys) (a b : Nat), S.lit a = S.lit b ∧ ¬ Twin S a b := by
  sorry

/-- 順序のある参照と、順序を除いた比べ -/
theorem positional_vs_unordered :
    ∃ (S : Sys) (a b : Nat), ¬ Twin S a b ∧ (S.refs a).Perm (S.refs b) := by
  sorry

/-- 換算の数が同じリテラルでも、換算の相手を参照にすると、相手の構造が違えば Twin でない -/
theorem conv_ref_vs_literal :
    ∃ (S : Sys) (a b r1 r2 : Nat), S.lit r1 = S.lit r2 ∧ S.refs a = [r1] ∧ S.refs b = [r2] ∧
      S.lit a = S.lit b ∧ ¬ Twin S a b := by
  sorry

-- #108: 法則を足すと違反は増えるだけ
structure M where
  name : Nat
  lit : Nat
  deriving DecidableEq

def oneName (W : List M) : Prop := ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ x.name = y.name
def oneStructure (W : List M) : Prop := ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ x.lit = y.lit

theorem violations_mono (W W' : List M) (hsub : ∀ x ∈ W, x ∈ W') : oneName W → oneName W' := by
  sorry

theorem one_name_only_violation : ∃ W : List M, oneName W ∧ ¬ oneStructure W := by
  sorry

-- #112: 自己同型
theorem twin_preserved_by_automorphism (S : Sys) (σ : Nat → Nat)
    (hl : ∀ x, S.lit (σ x) = S.lit x) (hr : ∀ x, S.refs (σ x) = (S.refs x).map σ) (a b : Nat) :
    Twin S a b → Twin S (σ a) (σ b) := by
  sorry

theorem no_automorphism_pair_differs :
    ∃ (S : Sys) (a b c d : Nat), Twin S a b ∧ ¬ Twin S c d := by
  sorry

end A39
