/- 限界 #222・#225・#226 の構成（証明。命題は事前登録のまま）。`Proofs3.lean` は「今の実装で 0 である」ことの証明。
こちらは、「限界でなく、こう書けば可能」を、構成して証明する（人の指摘: 限界として置くと、重要な突破口を見落とす）。事前登録の追加。理由は commit のメッセージ。 -/

/-! ## #222: 地位を導く評価は、法則の組（正の再帰＋層別否定）として書ける -/
namespace C222
def iter : Nat → (List Nat → List Nat) → List Nat → List Nat
  | 0, _, x => x
  | n+1, f, x => iter n f (f x)
inductive Status | axiom_ | theorem_ | none deriving DecidableEq
/-- 導出の規則 (頭, 前提1, 前提2)。 -/
def rules : List (Nat × Nat × Nat) := [(2, 0, 1), (3, 2, 2)]
/-- 層 0: `prov(l, x) ← in(x), x ≠ l`、`prov(l, x) ← rule(x, p, q), prov(l, p), prov(l, q)`（正の再帰）。l を除いた集合からの導出。 -/
def provSet (Γ : List Nat) (l : Nat) : List Nat :=
  iter 4 (fun S => S ++ Γ.filter (· != l) ++ rules.filterMap (fun r => if S.contains r.2.1 && S.contains r.2.2 then some r.1 else none)) []
/-- 層 1: `axiom(l) ← in(l)`、`theorem(l) ← ¬in(l), prov(l, l)`（層 0 への否定）。 -/
def statusByLaws (Γ : List Nat) (l : Nat) : Status :=
  if Γ.contains l then .axiom_ else if (provSet Γ l).contains l then .theorem_ else .none
/-- 参照: 型検査器の関数に当たる定義（#212 の `status` を、鎖の導出に広げたもの）。 -/
def derivableRef (Γ : List Nat) (l : Nat) : Bool :=
  (l == 2 && Γ.contains 0 && Γ.contains 1) || (l == 3 && (Γ.contains 2 || (Γ.contains 0 && Γ.contains 1)))
def statusRef (Γ : List Nat) (l : Nat) : Status :=
  if Γ.contains l then .axiom_ else if derivableRef Γ l then .theorem_ else .none
def allΓ : List (List Nat) := [[], [0], [1], [2], [3], [0,1], [0,2], [0,3], [1,2], [1,3], [2,3], [0,1,2], [0,1,3], [0,2,3], [1,2,3], [0,1,2,3]]
theorem agree : ∀ Γ ∈ allΓ, ∀ l ∈ [0, 1, 2, 3], statusByLaws Γ l = statusRef Γ l := by decide
theorem multi_step : statusByLaws [0, 1] 3 = Status.theorem_ := by decide
end C222

/-! ## #225: 関係の位置が変数の規則は、定数の関係の規則の集まりに展開でき、同じ事実を導く -/
namespace C225
abbrev Fact := Nat × Nat × Nat
/-- 案 A の規則 `decl(R), R(x, y) ⊢ Q(x, y)`（R は変数）。 -/
def stepVar (W : List Fact) (D : List Nat) (Q : Nat) : List Fact :=
  W.filterMap (fun f => if D.contains f.1 then some (Q, f.2.1, f.2.2) else none)
/-- 展開: 宣言された関係 R ごとに、定数の規則 `R(x, y) ⊢ Q(x, y)`。型検査器が受け付ける形。 -/
def stepGround (W : List Fact) (D : List Nat) (Q : Nat) : List Fact :=
  D.flatMap (fun R => W.filterMap (fun f => if f.1 == R then some (Q, f.2.1, f.2.2) else none))
theorem same_facts (W : List Fact) (D : List Nat) (Q : Nat) (g : Fact) :
    g ∈ stepVar W D Q ↔ g ∈ stepGround W D Q := by
  simp only [stepVar, stepGround, List.mem_filterMap, List.mem_flatMap, List.contains_iff_mem, beq_iff_eq]
  constructor
  · rintro ⟨f, hf, h⟩
    by_cases hd : f.1 ∈ D
    · refine ⟨f.1, hd, f, hf, ?_⟩
      simpa [hd] using h
    · simp [hd] at h
  · rintro ⟨R, hR, f, hf, h⟩
    refine ⟨f, hf, ?_⟩
    by_cases he : f.1 = R
    · subst he
      simpa [hR] using h
    · simp [he] at h
end C225

/-! ## #226: 領域は、配置が同じなら領域も同じときに限り、配置と宣言から導ける -/
namespace C226
open Classical in
theorem derivable_iff (placed g : Nat → Nat) :
    (∃ d : Nat → Nat, ∀ x, g x = d (placed x)) ↔ (∀ x y, placed x = placed y → g x = g y) := by
  constructor
  · rintro ⟨d, hd⟩ x y h
    rw [hd x, hd y, h]
  · intro h
    refine ⟨fun p => if hp : ∃ x, placed x = p then g (Classical.choose hp) else 0, fun x => ?_⟩
    have hx : ∃ y, placed y = placed x := ⟨x, rfl⟩
    show g x = (if hp : ∃ y, placed y = placed x then g (Classical.choose hp) else 0)
    rw [dif_pos hx]
    exact h x _ (Classical.choose_spec hx).symm
end C226
