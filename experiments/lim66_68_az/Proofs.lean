/- 限界の確認 #66・#67・#68 の命題（証明）。 -/
namespace AZ

/-! ## #66 動詞の位置の型 -/
inductive Ty | cont | occ | any
  deriving DecidableEq

/-- 位置の型 p が、個体の型 t を受け入れるか -/
def admits : Ty → Ty → Bool
  | .any, _ => true
  | .cont, .cont => true
  | .occ, .occ => true
  | _, _ => false

structure Verb where
  f : Ty
  t : Ty

/-- 始点の個体の型 ta、終点の個体の型 tk。始点が位置に合えば始点が主語、そうでなければ終点が主語。
    もう一方の個体は、残りの位置を占められなければならない。 -/
def passes (v : Verb) (ta tk : Ty) : Bool :=
  if admits v.f ta then admits v.t tk
  else if admits v.t ta then admits v.f tk
  else false

theorem passes_iff_positions (v : Verb) (ta tk : Ty) :
    passes v ta tk = true ↔
      (admits v.f ta = true ∧ admits v.t tk = true) ∨
      (admits v.f ta = false ∧ admits v.t ta = true ∧ admits v.f tk = true) := by
  unfold passes
  cases h1 : admits v.f ta <;> cases h2 : admits v.t ta <;> cases h3 : admits v.t tk <;>
    cases h4 : admits v.f tk <;> simp [h1, h2, h3, h4]

theorem occurrent_position_fails (v : Verb) (h : v.f = .occ ∨ v.t = .occ) :
    passes v .cont .cont = false := by
  obtain ⟨f, t⟩ := v
  simp only at h
  rcases h with h | h
  · subst h; cases t <;> decide
  · subst h; cases f <;> decide

theorem continuant_verbs_pass (v : Verb) (h1 : v.f = .any ∨ v.f = .cont) (h2 : v.t = .any ∨ v.t = .cont) :
    passes v .cont .cont = true := by
  obtain ⟨f, t⟩ := v
  simp only at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> subst h1 <;> subst h2 <;> decide

theorem passing_count (vs : List Verb) :
    (vs.filter (fun v => passes v .cont .cont)).length
      = (vs.filter (fun v => v.f != .occ && v.t != .occ)).length := by
  congr 1
  apply List.filter_congr
  intro v _
  obtain ⟨f, t⟩ := v
  cases f <;> cases t <;> decide

/-! ## #67 使う側の書き方 -/
inductive Use | axis | val | cmp | at | with
  deriving DecidableEq

/-- 軸の要素の形 -/
inductive Form | axes | node | ind
  deriving DecidableEq

/-- 名前 n の軸の要素が、形 F で置かれているとき、使う側 u が通るか。
    axis・val・cmp・at は `axes` 節から引く。with は、ノードか個体から引く。 -/
def accepts : Use → Form → Bool
  | .with, .axes => false
  | .with, _ => true
  | _, .axes => true
  | _, _ => false

theorem usage_table :
    (∀ u : Use, u ≠ .with → (accepts u .axes = true ∧ accepts u .node = false ∧ accepts u .ind = false)) ∧
    (accepts .with .axes = false ∧ accepts .with .node = true ∧ accepts .with .ind = true) := by
  refine ⟨?_, by decide⟩
  intro u hu
  cases u <;> simp_all [accepts]

/-- 概念: mod の動詞、extends の上位（どちらも通過に入らない）と、使う側の書き方の列 -/
structure Concept where
  modVerb : Nat
  up : Nat
  uses : List Use

def accepted (c : Concept) (F : Form) : Bool := c.uses.all (fun u => accepts u F)

theorem accepted_iff (c : Concept) (F : Form) :
    accepted c F = true ↔ ∀ u ∈ c.uses, accepts u F = true := by
  unfold accepted
  simp [List.all_eq_true]

/-! ## #68 換算の事実 -/
structure CF where
  frm : Nat
  to : Nat
  verb : Nat
  ratio : Nat

/-- 主語（始点）・動詞が同じ事実が2つ以上ある -/
def errC (F : List CF) : Bool :=
  F.any (fun x => 2 ≤ (F.filter (fun y => y.frm == x.frm && y.verb == x.verb)).length)

theorem err_ignores_ratio (F : List CF) (g : CF → Nat) :
    errC (F.map (fun x => { x with ratio := g x })) = errC F := by
  unfold errC
  simp only [List.any_map, List.filter_map, List.length_map]
  rfl

theorem same_ratio_dup_error (a b v r : Nat) (F : List CF) :
    errC (⟨a, b, v, r⟩ :: ⟨a, b, v, r⟩ :: F) = true := by
  unfold errC
  rw [List.any_eq_true]
  refine ⟨⟨a, b, v, r⟩, by simp, ?_⟩
  simp [List.filter_cons]

theorem diff_ratio_error (a b v r1 r2 : Nat) (F : List CF) :
    errC (⟨a, b, v, r1⟩ :: ⟨a, b, v, r2⟩ :: F) = true := by
  unfold errC
  rw [List.any_eq_true]
  refine ⟨⟨a, b, v, r1⟩, by simp, ?_⟩
  simp [List.filter_cons]

theorem contradiction_other_verb_passes :
    ∃ (a b v1 v2 r1 r2 : Nat), v1 ≠ v2 ∧ r1 ≠ r2 ∧ errC [⟨a, b, v1, r1⟩, ⟨a, b, v2, r2⟩] = false := by
  exact ⟨1, 2, 0, 1, 150, 155, by decide, by decide, by decide⟩

end AZ
