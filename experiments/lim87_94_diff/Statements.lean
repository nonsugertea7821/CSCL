/- 限界の確認 #87〜#94 の命題（事前登録）。 -/
namespace Df

/-! ## 世界: 事実の真偽の列。全世界（長さ n） -/
abbrev World := List Bool

def allWorlds : Nat → List World
  | 0 => [[]]
  | n + 1 => (allWorlds n).flatMap fun w => [true :: w, false :: w]

/-- 評価器 A: 真の事実の数 -/
def evalA (w : World) : Nat := w.countP id
/-- 評価器 B: 真の事実の数。ただし 3 で頭打ち -/
def evalB (w : World) : Nat := min (w.countP id) 3

-- #87（標本の一致）と #92（世界の大きさ）
theorem sample_agrees : ∀ w ∈ allWorlds 3, evalA w = evalB w := by
  sorry

theorem sample_not_global : ∃ w, evalA w ≠ evalB w := by
  sorry

theorem agree_up_to_size : ∀ n ≤ 3, ∀ w ∈ allWorlds n, evalA w = evalB w := by
  sorry

theorem differ_at_next_size : ∃ w ∈ allWorlds 4, evalA w ≠ evalB w := by
  sorry

-- #88・#93: 頭の数
structure Rule where
  heads : Nat

/-- Lean の評価器は、すべての頭を導く。Python の evaluate は、最初の頭だけを導く。 -/
def leanHeads (r : Rule) : Nat := r.heads
def pyHeads (r : Rule) : Nat := min r.heads 1

theorem agree_on_single_head : ∀ r : Rule, r.heads ≤ 1 → leanHeads r = pyHeads r := by
  sorry

theorem differ_on_multihead : ∃ r : Rule, leanHeads r ≠ pyHeads r := by
  sorry

theorem mismatch_iff_multihead (r : Rule) : leanHeads r ≠ pyHeads r ↔ 2 ≤ r.heads := by
  sorry

-- #89: 突き合わせの相手
theorem agree_trans {α β : Type} (A B C : α → β) (W : List α)
    (h1 : ∀ x ∈ W, A x = B x) (h2 : ∀ x ∈ W, B x = C x) : ∀ x ∈ W, A x = C x := by
  sorry

theorem partner_alone_not_enough :
    ∃ (A B C : Nat → Nat) (W : List Nat), (∀ x ∈ W, A x = B x) ∧ ∃ x ∈ W, B x ≠ C x := by
  sorry

-- #90: 個体の種類
/-- 規則が求める種類 target に当たる個体の数（種類を見る）/ 個体の数（種類を見ない） -/
def evalK (ks : List Nat) (target : Nat) : Nat := (ks.filter fun k => k == target).length
def evalN (ks : List Nat) (_target : Nat) : Nat := ks.length

theorem single_kind_agree (ks : List Nat) (t : Nat) (h : ∀ k ∈ ks, k = t) :
    evalK ks t = evalN ks t := by
  sorry

theorem multi_kind_differ : ∃ (ks : List Nat) (t : Nat), evalK ks t ≠ evalN ks t := by
  sorry

-- #91: new の束縛先
/-- 束縛先: 既存の個体だけ / 既存の個体と新しい個体 -/
def bindExisting (existing : List Nat) : List Nat := existing
def bindFresh (existing : List Nat) (fresh : Nat) : List Nat := existing ++ [fresh]

theorem new_existing_only (existing : List Nat) : (bindExisting existing).length = existing.length := by
  sorry

theorem fresh_adds_one (existing : List Nat) (fresh : Nat) :
    (bindFresh existing fresh).length = (bindExisting existing).length + 1 := by
  sorry

-- #94: 閉じた世界と、述べていない文
inductive T | tt | ff | un
  deriving DecidableEq

/-- 否定の前提の評価: 閉世界では述べていない文は偽、開世界では未決 -/
def closedNeg : T → Bool
  | .tt => false
  | _ => true
def openNeg : T → Bool
  | .ff => true
  | _ => false

theorem agree_on_stated : ∀ t : T, t ≠ .un → closedNeg t = openNeg t := by
  sorry

theorem differ_on_unstated : closedNeg .un ≠ openNeg .un := by
  sorry

end Df
