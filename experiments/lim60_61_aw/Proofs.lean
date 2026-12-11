/-! 限界の確認 #60・#61（事前登録。命題は sorry）。 -/

/-- 法則が読む関係の族（実験AW の census）。 -/
inductive Fam | structure | entail | chain | axis | kind
  deriving DecidableEq

/-- 候補の法則 8 つ。 -/
inductive Law | one_structure | single | monotone | one_name | specific | at_axis | narrow_from | narrow_to
  deriving DecidableEq

/-- 推移的な読み（実験AW の `census_transitive.json` の `candidates`）。 -/
def reads : Law → List Fam
  | .one_structure => [.structure]
  | .single => []
  | .monotone => [.entail, .chain, .axis]
  | .one_name => [.entail, .chain, .axis]
  | .specific => [.chain, .axis]
  | .at_axis => [.entail, .chain, .axis]
  | .narrow_from => [.kind, .chain]
  | .narrow_to => [.kind, .chain]

def Fam.bit : Fam → Nat | .structure => 0 | .entail => 1 | .chain => 2 | .axis => 3 | .kind => 4

/-- 族の集合 F（5 ビットの数）に、族 f が入るか。 -/
def inF (F : Nat) (f : Fam) : Bool := (F / 2 ^ f.bit) % 2 == 1

/-- 導く規則: 推移的な読みが F に含まれる法則。 -/
def derived (F : Nat) (l : Law) : Bool := (reads l).all (inF F)

def alpha : Law → Bool | .one_structure => true | .single => true | .monotone => true | _ => false
def beta : Law → Bool := fun _ => true

def allLaws : List Law := [.one_structure, .single, .monotone, .one_name, .specific, .at_axis, .narrow_from, .narrow_to]

theorem alpha_not_derived : ∀ F : Fin 32, ∃ l ∈ allLaws, derived F.val l ≠ alpha l := by
  decide

theorem beta_derived : ∃ F : Fin 32, ∀ l ∈ allLaws, derived F.val l = beta l := by
  exact ⟨⟨31, by decide⟩, by decide⟩

theorem derived_monotone : ∀ F F' : Fin 32, (∀ f : Fam, inF F.val f = true → inF F'.val f = true) →
    ∀ l, derived F.val l = true → derived F'.val l = true := by
  intro F F' h l hd
  simp only [derived, List.all_eq_true] at *
  intro f hf
  exact h f (hd f hf)

/-- 再生は保存した結果を読む。再実行は検査器を走らせる。 -/
def replay {World Result : Type} (saved : Result) (_c : World → Result) (_w : World) : Result := saved
def rerun {World Result : Type} (c : World → Result) (w : World) : Result := c w

theorem replay_checker_invariant :
    ∃ (c c' : Unit → Bool) (w : Unit) (saved : Bool),
      c w ≠ c' w ∧ replay saved c w = replay saved c' w ∧ rerun c w ≠ rerun c' w :=
  ⟨fun _ => true, fun _ => false, (), true, by decide, rfl, by decide⟩

/-- 事前登録にない追加: 導く規則が導く集合の数（F の 32 通りで、異なる集合は 12 個）。 -/
theorem derived_sets_count : (((List.range 32).map fun F => allLaws.map (derived F)).eraseDups).length = 12 := by
  decide

#print axioms alpha_not_derived
#print axioms beta_derived
#print axioms derived_monotone
#print axioms replay_checker_invariant
#print axioms derived_sets_count
