/- 限界の確認 #113〜#128 の命題（証明）。 -/
namespace A40

/-- 概念: 軸（なし = 軸を持たない）と kind -/
structure Cp where
  ax : Option Nat
  kd : Option Nat
  deriving DecidableEq

/-- D3: kind が違う、または同じ kind で換算が結ばれない。軸を持たない概念を含む組には値がない。 -/
def d3 (conn : Nat → Nat → Bool) (a b : Cp) : Option Bool :=
  match a.ax, b.ax, a.kd, b.kd with
  | some _, some _, some k1, some k2 => some (k1 != k2 || !(conn k1 k2))
  | _, _, _, _ => none

/-- D1: 値の軸が同じでない（軸を持たない概念は、軸が違うとみなす） -/
def d1 (a b : Cp) : Bool := a.ax != b.ax

-- #113
theorem d3_none_of_nonbearer (conn : Nat → Nat → Bool) (a b : Cp) (h : a.ax = none) :
    d3 conn a b = none := by
  simp [d3, h]

-- #114
theorem consensus_not_truth {α : Type} (ds : List (α → Bool)) (x : α) (h : ∀ d ∈ ds, d x = true) :
    ∃ G : α → Bool, G x = false ∧ ∀ d ∈ ds, d x ≠ G x := by
  refine ⟨fun _ => false, rfl, ?_⟩
  intro d hd
  rw [h d hd]
  show true ≠ false
  decide

-- #115
/-- `V` に出る組の述語 inV。D2 は inV そのもの -/
def d2 (inV : Cp × Cp → Bool) (p : Cp × Cp) : Bool := inV p

theorem d2_misses_d3_pair :
    ∃ (inV : Cp × Cp → Bool) (conn : Nat → Nat → Bool) (a b : Cp),
      d3 conn a b = some true ∧ d2 inV (a, b) = false := by
  exact ⟨fun _ => false, fun _ _ => false, ⟨some 0, some 0⟩, ⟨some 1, some 1⟩, by decide, rfl⟩

-- #116
theorem d3_depends_on_kind_assignment :
    ∃ (conn : Nat → Nat → Bool) (a1 b1 a2 b2 : Cp),
      a1.ax = a2.ax ∧ b1.ax = b2.ax ∧ d3 conn a1 b1 ≠ d3 conn a2 b2 := by
  exact ⟨fun _ _ => true, ⟨some 0, some 0⟩, ⟨some 1, some 0⟩, ⟨some 0, some 1⟩, ⟨some 1, some 0⟩, rfl, rfl, by decide⟩

-- #117
theorem d1_flags_nonunit_pair :
    ∃ (conn : Nat → Nat → Bool) (a b : Cp), d1 a b = true ∧ d3 conn a b = none := by
  exact ⟨fun _ _ => true, ⟨none, none⟩, ⟨some 0, some 0⟩, by decide, by decide⟩

-- #118: 検出の法則が読む鍵
abbrev Node := Nat → Nat
def upd (n : Node) (k v : Nat) : Node := fun j => if j = k then v else n j
def Reads (R : List Nat) (law : Node → Bool) : Prop := ∀ n m : Node, (∀ k ∈ R, n k = m k) → law n = law m

/-- 鍵の番号: 0 = at、1 = cmp -/
theorem law_ignores_cmp_key (law : Node → Bool) (h : Reads [0] law) (n : Node) (v : Nat) :
    law (upd n 1 v) = law n := by
  exact h (upd n 1 v) n (by
    intro k hk
    simp at hk
    subst hk
    simp [upd])

-- #119: 反事実の作り方
/-- 軸 x を除く / 親 p に置き換える。比べる組 (x, y) が検出されなくなるかを、反事実ごとに見る -/
def detect (ax : Nat → Nat) (p q : Nat) : Bool := ax p != ax q

theorem counterexamples_depend_on_counterfactual :
    ∃ (ax : Nat → Nat) (rm up : Nat → Nat) (p q : Nat),
      (detect ax p q = true ∧ detect rm p q = false) ∧ (detect ax p q = true ∧ detect up p q = true) := by
  exact ⟨id, fun _ => 0, id, 0, 1, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

-- #120・#121・#125: 範囲の外
theorem one_stage_not_trend :
    ∃ (r : Nat → Bool) (observed : List Nat) (t : Nat), observed = [0] ∧ t ∉ observed ∧
      ∃ r' : Nat → Bool, (∀ s ∈ observed, r' s = r s) ∧ r' t ≠ r t := by
  refine ⟨fun _ => false, [0], 1, rfl, by simp, fun s => decide (s = 1), ?_, by decide⟩
  intro s hs
  simp at hs
  subst hs
  decide

theorem merge_with_synthetic_not_decided :
    ∃ (m m' : Bool → Nat → Nat), (∀ x, m false x = m' false x) ∧ ∃ x, m true x ≠ m' true x := by
  exact ⟨fun _ x => x, fun b x => bif b then x + 1 else x, fun x => rfl, 0, by decide⟩

theorem posthoc_axis_not_decided :
    ∃ (r r' : Nat → Bool), (∀ x, x < 9 → r x = r' x) ∧ r 9 ≠ r' 9 := by
  refine ⟨fun _ => false, fun x => decide (x = 9), ?_, by decide⟩
  intro x hx
  have : x ≠ 9 := by omega
  simp [this]

-- #122〜#124: 候補の法則
/-- `at` の指定: 軸と、個数の限定か値の軸の指定か -/
structure Spec where
  axis : Nat
  isCount : Bool

/-- strict: 指定する軸は、比べる概念が持つ軸（なし = 持たない）でなければならない -/
def strictOk (bearer : Option Nat) (s : Spec) : Bool := bearer == some s.axis
/-- 個数の限定を除外する形 -/
def exemptOk (bearer : Option Nat) (s : Spec) : Bool := s.isCount || strictOk bearer s

theorem candidate_laws_differ :
    ∃ (bearer : Option Nat) (s : Spec), strictOk bearer s ≠ exemptOk bearer s := by
  exact ⟨none, ⟨0, true⟩, by decide⟩

theorem strict_flags_count_limit :
    ∃ s : Spec, s.isCount = true ∧ strictOk none s = false := by
  exact ⟨⟨0, true⟩, rfl, by decide⟩

theorem exempt_count_limit_accepts (bearer : Option Nat) (s : Spec) (h : s.isCount = true) :
    exemptOk bearer s = true := by
  simp [exemptOk, h]

-- #126: 法則を足すと違反は増えるだけ
def flagged (laws : List (Nat → Bool)) (x : Nat) : Bool := laws.any fun l => l x

theorem added_law_only_violation :
    ∃ (L : List (Nat → Bool)) (l : Nat → Bool) (x : Nat),
      flagged L x = false ∧ flagged (l :: L) x = true ∧ ∀ y, flagged L y = true → flagged (l :: L) y = true := by
  refine ⟨[], fun _ => true, 0, rfl, rfl, ?_⟩
  intro y hy
  simp [flagged] at hy

-- #127: 案の数
/-- 3 つの特徴の真偽表（8 行の真偽の列） -/
def tables : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (tables n).flatMap fun t => [true :: t, false :: t]

theorem proposals_not_exhaustive : (tables 8).length = 256 ∧ 5 < (tables 8).length := by
  constructor <;> decide +kernel

-- #128: 軸の要素の形
inductive Form | axes | node | ind
  deriving DecidableEq

/-- `at` で軸を引く検査は、`axes` 節の軸だけを返す -/
def atLookup : Form → Bool
  | .axes => true
  | _ => false

theorem at_reads_axes_section_only : atLookup .axes = true ∧ atLookup .node = false ∧ atLookup .ind = false := by
  exact ⟨rfl, rfl, rfl⟩

end A40
