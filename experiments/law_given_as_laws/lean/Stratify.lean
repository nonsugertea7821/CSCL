/-! #257: 併合の読みを `same` に導く形が層に分けられないこと、`same` を 2 つの読みに分けると層に分けられることの証明。
抽象と実装の対応: 型検査器の `strata(rules)`（導く関係の層 st は、前提の関係の層 + 否定なら 1 以上）。
関係は 4 つに縮めた: 1=sc_np（構造の類の計算。前提に否定された `same` を持つ）、2=same（名前の一致 or 併合の後）、3=sc_cc4（同じ類の組）、4=same_m。
辺 (頭, 前提, 否定か): 実装の `scl_np_all`（sc_np ← ¬same）、`merge`（same ← sc_cc4）、類の計算の連鎖（sc_cc4 ← sc_np。実装では 6 つの関係を経由する道を、1 本の辺に縮めた）。 -/
namespace Stratify

/-- 関係は自然数 0..3。層の割り当て。 -/
abbrev Rel := Nat

/-- 1 つの辺: (頭, 前提, 否定か)。頭の層 ≥ 前提の層 + (否定なら 1)。 -/
structure Edge where
  head : Rel
  body : Rel
  neg : Bool

def need (st : Rel → Nat) (e : Edge) : Prop := st e.head ≥ st e.body + (if e.neg then 1 else 0)

def Stratified (es : List Edge) : Prop := ∃ st : Rel → Nat, ∀ e ∈ es, need st e

/-- 1=sc_np, 2=same, 3=sc_cc4。手順 1: same を sc_cc4 から導く（merge）。 -/
def step1 : List Edge := [⟨1, 2, true⟩, ⟨2, 3, false⟩, ⟨3, 1, false⟩]

/-- 手順 1 の形は、層に分けられない。 -/
theorem step1_not_stratified : ¬ Stratified step1 := by
  rintro ⟨st, h⟩
  have h1 := h ⟨1, 2, true⟩ (by simp [step1])
  have h2 := h ⟨2, 3, false⟩ (by simp [step1])
  have h3 := h ⟨3, 1, false⟩ (by simp [step1])
  simp [need] at h1 h2 h3
  omega

/-- 手順 1': 類の計算は名前の一致 `same`（2）を読み、併合の後の読みは別の関係 same_m（4）で持つ。 -/
def step1' : List Edge := [⟨1, 2, true⟩, ⟨4, 3, false⟩, ⟨3, 1, false⟩]

/-- 手順 1' の形は、層に分けられる（層: sc_np=0・same=0・sc_cc4=0・same_m=0 では足りない。sc_np=1 とする）。 -/
theorem step1'_stratified : Stratified step1' := by
  refine ⟨fun r => if r = 1 then 1 else if r = 3 then 1 else if r = 4 then 1 else 0, ?_⟩
  intro e he
  simp [step1'] at he
  rcases he with rfl | rfl | rfl <;> simp [need]

/-- 6 本のうち same_m を前提に否定で使う法則（例: sibling の ¬same_m → r_pair）が、same_m より後の層に置かれる形も、層に分けられる。
関係 5=r_pair を足す。辺 (5, 4, 否定)。 -/
def step1'' : List Edge := step1' ++ [⟨5, 4, true⟩]

theorem step1''_stratified : Stratified step1'' := by
  refine ⟨fun r => if r = 1 then 1 else if r = 3 then 1 else if r = 4 then 1 else if r = 5 then 2 else 0, ?_⟩
  intro e he
  simp [step1'', step1'] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp [need]

/-- 循環の原因は、同じ関係 `same` が、類の計算の前提（否定）と、併合の頭の両方に現れること。
別の言い方: 否定の前提の関係 b と頭 h が、頭から前提へ戻る道の上にあるとき、層に分けられない（一般の形）。 -/
theorem neg_cycle_not_stratified (es : List Edge) (a b c : Rel)
    (h1 : (⟨a, b, true⟩ : Edge) ∈ es) (h2 : (⟨b, c, false⟩ : Edge) ∈ es) (h3 : (⟨c, a, false⟩ : Edge) ∈ es) :
    ¬ Stratified es := by
  rintro ⟨st, h⟩
  have e1 := h _ h1
  have e2 := h _ h2
  have e3 := h _ h3
  simp [need] at e1 e2 e3
  omega

end Stratify

#print axioms Stratify.step1_not_stratified
#print axioms Stratify.step1'_stratified
#print axioms Stratify.step1''_stratified
#print axioms Stratify.neg_cycle_not_stratified
