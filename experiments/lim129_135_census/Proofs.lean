/- 限界の確認 #129〜#135 の命題（証明）。 -/
namespace A41

-- #129: 法則を前提に持つ定理は、法則なしの定理と主張の範囲が違う
def World := Nat × Nat
def lawEq (w : World) : Prop := w.1 = w.2
def P0 (w : World) : Prop := w.1 - w.2 = 0 ∧ w.2 - w.1 = 0

theorem law_premise_changes_theorem :
    (∀ w : World, lawEq w → P0 w) ∧ ¬ (∀ w : World, P0 w) := by
  constructor
  · intro w h
    unfold lawEq at h
    unfold P0
    omega
  · intro h
    have := h (1, 0)
    unfold P0 at this
    simp at this

-- #130: 法則を axiom として置く場合と、前提として持つ場合
axiom lawAx : ∀ n : Nat, n = 0

theorem via_axiom : ∀ n : Nat, n < 1 := by
  intro n
  have := lawAx n
  omega

theorem via_premise (n : Nat) (h : n = 0) : n < 1 := by
  omega

theorem axiom_vs_premise : (∀ n : Nat, n < 1) ∧ ∀ n : Nat, n = 0 → n < 1 := by
  exact ⟨via_axiom, fun n h => via_premise n h⟩

-- #131: 閉世界と、拡張した世界
abbrev Edges := List (Nat × Nat)
/-- 法則「どの要素にも後続がある」を、n 個の要素の世界の中で評価する（閉世界） -/
def closedLaw (n : Nat) (E : Edges) : Bool :=
  (List.range n).all fun x => (List.range n).any fun y => E.contains (x, y)

theorem closed_vs_extension :
    ∃ (n : Nat) (E : Edges) (n' : Nat) (E' : Edges),
      closedLaw n E = false ∧ n ≤ n' ∧ (∀ e ∈ E, e ∈ E') ∧ closedLaw n' E' = true := by
  exact ⟨1, [], 2, [(0, 1), (1, 0)], by decide, by decide, by simp, by decide⟩

-- #132: layered と、足したノード・辺
def layered (E : Edges) : Prop := ∃ f : Nat → Nat, ∀ e ∈ E, f e.1 < f e.2

theorem zz_changes_layered : ∃ E Z : Edges, layered E ∧ ¬ layered (E ++ Z) := by
  refine ⟨[(0, 1)], [(1, 0)], ⟨id, ?_⟩, ?_⟩
  · intro e he
    simp at he
    subst he
    decide
  · rintro ⟨f, hf⟩
    have h1 := hf (0, 1) (by simp)
    have h2 := hf (1, 0) (by simp)
    simp at h1 h2
    omega

theorem violation_persists (E Z : Edges) (h : ¬ layered E) : ¬ layered (E ++ Z) := by
  rintro ⟨f, hf⟩
  exact h ⟨f, fun e he => hf e (List.mem_append_left Z he)⟩

-- #133: 言及の数え方（識別子での検索）
/-- 文章 = （語、その語が指す法則）の列。語・法則は Nat で表す -/
abbrev Text := List (Nat × Option Nat)
def searchCount (id : Nat) (t : Text) : Nat := t.countP fun p => p.1 == id
def trueCount (id : Nat) (t : Text) : Nat := t.countP fun p => p.2 == some id

theorem search_count_misses : ∃ (id : Nat) (t : Text), searchCount id t < trueCount id t := by
  exact ⟨0, [(1, some 0)], by decide⟩

theorem search_count_false_positive : ∃ (id : Nat) (t : Text), trueCount id t < searchCount id t := by
  exact ⟨0, [(0, none)], by decide⟩

-- #134: 読み手
/-- 文 = （語の番号、言及があるか）の組。読み手は、文から「理由の記述か」を返す関数 -/
theorem reader_underdetermined :
    ∃ r1 r2 : Nat × Bool → Bool,
      (∀ s, r1 s = true → s.2 = true) ∧ (∀ s, r2 s = true → s.2 = true) ∧
      ∃ s : Nat × Bool, s.2 = true ∧ r1 s ≠ r2 s := by
  refine ⟨fun s => s.2, fun _ => false, fun s h => h, fun s h => by simp at h, (0, true), rfl, ?_⟩
  decide

theorem no_mention_no_reason (r : Nat × Bool → Bool) (h : ∀ s, r s = true → s.2 = true)
    (s : Nat × Bool) (hs : s.2 = false) : r s = false := by
  cases hr : r s
  · rfl
  · have := h s hr
    rw [hs] at this
    exact absurd this (by decide)

-- #135: display が理由を兼ねる場合
/-- law の display = 語の列。理由の中身は、語の列とは別の `reason` -/
structure Law where
  id : Nat
  display : List Nat
  reason : Nat
def displayCount (l : Law) : Nat := l.display.count l.id

theorem display_count_depends_on_spelling :
    ∃ l1 l2 : Law, l1.reason = l2.reason ∧ l1.id = l2.id ∧ displayCount l1 ≠ displayCount l2 := by
  exact ⟨⟨0, [0, 5], 7⟩, ⟨0, [5], 7⟩, rfl, rfl, by decide⟩

-- #130: `#print axioms` の出力を、メッセージの一致で確かめる
/-- info: 'A41.via_axiom' depends on axioms: [propext, lawAx, Quot.sound] -/
#guard_msgs in
#print axioms via_axiom

/-- info: 'A41.via_premise' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms via_premise

end A41
