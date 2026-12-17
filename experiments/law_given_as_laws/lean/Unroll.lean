import General
/-! #259 の 4（README 追加 14 の手順 4）: 時点を引数に持つ形 T が層に分けられない理由と、歩みの番号ごとに関係を分けた形 U が層に分けられること。
節点は関係。形 T: st=0（時点付きの文）、ih=1（pre の文が成り立つ）、pf=2（pre の破れ）、app=3（適用できる）、killed=4（取り消された文）。
辺 (頭, 前提, 否定か) は、`laws_bin.py` の規則から読んだもの:
  ih←st、pf←ih（否定、肯定。pf_pos・pf_neg）、app←¬pf、st←app（post_add）、killed←app、st←st・st←app・st←¬killed（frame）。-/
open General

namespace Unroll

def T : List Edge :=
  [⟨1, 0, false⟩, ⟨2, 1, true⟩, ⟨2, 1, false⟩, ⟨3, 2, true⟩, ⟨0, 3, false⟩, ⟨4, 3, false⟩, ⟨0, 0, false⟩, ⟨0, 3, false⟩, ⟨0, 4, true⟩]

/-- 形 T は層に分けられない: 否定の辺 app←¬pf の前提 pf（2）から、頭 app（3）へ、依存をたどって着く（pf→ih→st→app）。 -/
theorem T_not_stratified : ¬ Stratified T := by
  intro hs
  have h := no_neg_cycle_of_stratified hs ⟨3, 2, true⟩ (by simp [T]) rfl
  apply h
  have d21 : dep T 2 1 := ⟨⟨2, 1, true⟩, by simp [T], rfl, rfl⟩
  have d10 : dep T 1 0 := ⟨⟨1, 0, false⟩, by simp [T], rfl, rfl⟩
  have d03 : dep T 0 3 := ⟨⟨0, 3, false⟩, by simp [T], rfl, rfl⟩
  exact Reach.step d21 (Reach.step d10 (Reach.step d03 (Reach.refl 3)))

/-- 形 U: 歩み t の関係は、st_t=5t、ih_t=5t+1、pf_t=5t+2、app_t=5t+3、killed_t=5t+4（st_{t+1}=5(t+1)）。 -/
def stepEdges (t : Nat) : List Edge :=
  [⟨5*t+1, 5*t, false⟩, ⟨5*t+2, 5*t+1, true⟩, ⟨5*t+2, 5*t+1, false⟩, ⟨5*t+3, 5*t+2, true⟩, ⟨5*(t+1), 5*t+3, false⟩,
   ⟨5*t+4, 5*t+3, false⟩, ⟨5*(t+1), 5*t, false⟩, ⟨5*(t+1), 5*t+4, true⟩]

def U (n : Nat) : List Edge := (List.range n).flatMap stepEdges

/-- 層の割り当て: 歩み t の中で、st・ih が 0、pf が 1、app・killed が 2、歩みごとに 4 ずつ上がる。 -/
def lvl (m : Nat) : Nat := 4 * (m / 5) + (if m % 5 = 2 then 1 else if m % 5 = 3 ∨ m % 5 = 4 then 2 else 0)

theorem step_ok (t : Nat) : ∀ e ∈ stepEdges t, need lvl e := by
  intro e he
  simp only [stepEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [need, lvl, Bool.false_eq_true, ite_true, ite_false]; (repeat' split) <;> omega)

/-- どの歩みの数 n でも、形 U は層に分けられる。 -/
theorem U_stratified (n : Nat) : Stratified (U n) := by
  refine ⟨lvl, ?_⟩
  intro e he
  simp only [U, List.mem_flatMap] at he
  obtain ⟨t, _, ht⟩ := he
  exact step_ok t e ht

end Unroll

#print axioms Unroll.T_not_stratified
#print axioms Unroll.U_stratified
