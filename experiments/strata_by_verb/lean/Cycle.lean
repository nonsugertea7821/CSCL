/-! #244: {R, F, L} で、変数の動詞を全動詞に展開した層は割り当てが存在せず、データから求めた範囲に展開した層は存在すること。
抽象と実装の対応: 型検査器の `strata`（頭の層 ≥ 前提の層 + 否定なら 1）。節点 1=(fact_verb, incl)、2=(fact_verb, negp)。
辺 ⟨頭, 前提, 否定か⟩: 法則 incl の前提 ¬fact_verb(sk(negp,..), negp) → ⟨1, 2, 否定⟩。法則 u_incl の頭 fact_verb(sk(?S,..), ?S)、?S を全動詞に展開 → negp を含む → ⟨2, 1, 肯定⟩
（結果: `results/neg_cycle_RFL.json` が、全動詞に展開した層の最短の否定を通る循環）。 -/
namespace Cycle

structure Edge where
  head : Nat
  body : Nat
  neg : Bool

def need (st : Nat → Nat) (e : Edge) : Prop := st e.head ≥ st e.body + (if e.neg then 1 else 0)
def Stratified (es : List Edge) : Prop := ∃ st : Nat → Nat, ∀ e ∈ es, need st e

/-- 全動詞に展開: incl が negp を否定で読み、u_incl が negp を incl から導きうる。 -/
def expandAll : List Edge := [⟨1, 2, true⟩, ⟨2, 1, false⟩]

/-- データから求めた範囲に展開: ?S の値に negp が無いので、⟨2, 1, 肯定⟩ の辺が無い。 -/
def expandData : List Edge := [⟨1, 2, true⟩]

theorem expandAll_not_stratified : ¬ Stratified expandAll := by
  rintro ⟨st, h⟩
  have h1 := h ⟨1, 2, true⟩ (by simp [expandAll])
  have h2 := h ⟨2, 1, false⟩ (by simp [expandAll])
  simp [need] at h1 h2
  omega

theorem expandData_stratified : Stratified expandData := by
  refine ⟨fun r => if r = 1 then 1 else 0, ?_⟩
  intro e he
  simp [expandData] at he
  subst he
  simp [need]

#print axioms Cycle.expandAll_not_stratified
#print axioms Cycle.expandData_stratified

end Cycle
