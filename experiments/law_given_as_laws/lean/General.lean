/-! #260 の 3: 層に分けられる条件の一般の形。
辺の集合 es（有限）が層に分けられる ⇔ 否定の辺（頭 a が前提 b を否定で読む）のどれについても、b から a へ、依存をたどって着けない。
（依存: 辺 e があれば e.head は e.body に依る。a から b へ依存をたどって着くことを `Reach es a b` と書く。）
抽象と実装の対応: 型検査器の `strata`（頭の層 ≥ 前提の層 + 否定なら 1）。節点は関係（または `(関係, 動詞)`）。
#257 の `same` を `same_m` に分ける形、#244 の動詞ごとの層は、この条件を満たすように節点を細分する構成である。 -/
open Classical

namespace General

structure Edge where
  head : Nat
  body : Nat
  neg : Bool

def need (st : Nat → Nat) (e : Edge) : Prop := st e.head ≥ st e.body + (if e.neg then 1 else 0)
def Stratified (es : List Edge) : Prop := ∃ st : Nat → Nat, ∀ e ∈ es, need st e

/-- 頭 a は、辺があれば前提 b に依る。 -/
def dep (es : List Edge) (a b : Nat) : Prop := ∃ e ∈ es, e.head = a ∧ e.body = b

/-- a から b へ、依存をたどって着く（0 回以上）。 -/
inductive Reach (es : List Edge) : Nat → Nat → Prop
  | refl (a : Nat) : Reach es a a
  | step {a b c : Nat} : dep es a b → Reach es b c → Reach es a c

theorem Reach.trans {es : List Edge} {a b c : Nat} (h1 : Reach es a b) (h2 : Reach es b c) : Reach es a c := by
  induction h1 with
  | refl => exact h2
  | step d _ ih => exact Reach.step d (ih h2)

theorem reach_le {es : List Edge} {st : Nat → Nat} (h : ∀ e ∈ es, need st e) {x y : Nat} (r : Reach es x y) : st x ≥ st y := by
  induction r with
  | refl => exact Nat.le_refl _
  | step hd _ ih =>
    obtain ⟨e, he, rfl, rfl⟩ := hd
    have := h e he
    simp only [need] at this
    split at this <;> omega

/-- 層に分けられるなら、否定の辺の前提から頭へ着かない。 -/
theorem no_neg_cycle_of_stratified {es : List Edge} (hs : Stratified es) :
    ∀ e ∈ es, e.neg = true → ¬ Reach es e.body e.head := by
  obtain ⟨st, h⟩ := hs
  intro e he hn hr
  have h1 := h e he
  have h2 := reach_le h hr
  simp only [need, hn, ite_true] at h1
  omega

theorem countP_mono {α : Type} (l : List α) (P Q : α → Bool) (h : ∀ x ∈ l, P x = true → Q x = true) :
    l.countP P ≤ l.countP Q := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a (List.mem_cons_self ..)
    simp only [List.countP_cons]
    by_cases hp : P a = true
    · simp [hp, ha hp]; omega
    · simp [hp]; split <;> omega

theorem countP_strict {α : Type} (l : List α) (P Q : α → Bool) (h : ∀ x ∈ l, P x = true → Q x = true)
    (x : α) (hx : x ∈ l) (hq : Q x = true) (hp : P x = false) : l.countP P < l.countP Q := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.countP_cons]
    rcases List.mem_cons.mp hx with rfl | hxt
    · have := countP_mono t P Q (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simp [hq, hp]; omega
    · have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) hxt
      have ha := h a (List.mem_cons_self ..)
      by_cases hpa : P a = true
      · simp [hpa, ha hpa]; omega
      · simp [hpa]; split <;> omega

/-- 否定の辺の前提から頭へ着かないなら、層に分けられる。層は、「頭に着ける否定の辺」の数。 -/
theorem stratified_of_no_neg_cycle {es : List Edge} (hc : ∀ e ∈ es, e.neg = true → ¬ Reach es e.body e.head) :
    Stratified es := by
  let negs := es.filter (fun e => e.neg)
  refine ⟨fun r => negs.countP (fun e => decide (Reach es r e.head)), ?_⟩
  intro e he
  unfold need
  have hmono : ∀ x ∈ negs, decide (Reach es e.body x.head) = true → decide (Reach es e.head x.head) = true := by
    intro x _ hx
    simp only [decide_eq_true_eq] at hx ⊢
    exact Reach.step ⟨e, he, rfl, rfl⟩ hx
  by_cases hn : e.neg = true
  · have hen : e ∈ negs := List.mem_filter.mpr ⟨he, by simpa using hn⟩
    have := countP_strict negs _ _ hmono e hen (by simp [Reach.refl]) (by simpa using hc e he hn)
    simp [hn]; omega
  · have := countP_mono negs _ _ hmono
    simp [hn]; omega

/-- 層に分けられる ⇔ 否定の辺の前提から頭へ着かない。 -/
theorem stratified_iff {es : List Edge} :
    Stratified es ↔ ∀ e ∈ es, e.neg = true → ¬ Reach es e.body e.head :=
  ⟨no_neg_cycle_of_stratified, stratified_of_no_neg_cycle⟩

/-- 辺を減らしても、層に分けられる（節点を細分して辺を減らす構成が、層を保つ理由）。 -/
theorem stratified_mono {es es' : List Edge} (h : ∀ e ∈ es', e ∈ es) : Stratified es → Stratified es' := by
  rintro ⟨st, hs⟩
  exact ⟨st, fun e he => hs e (h e he)⟩

#print axioms General.stratified_iff
#print axioms General.stratified_mono

end General
