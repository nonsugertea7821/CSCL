/- 限界の確認 #71・#72 の命題（事前登録）。 -/
namespace B

inductive Use | axis | val | cmp | at | with
  deriving DecidableEq
inductive Form | axes | node | ind
  deriving DecidableEq
inductive Lookup | axesSection | nodeInd
  deriving DecidableEq

def lookupOf : Use → Lookup
  | .with => .nodeInd
  | _ => .axesSection

def lookupOk : Lookup → Form → Bool
  | .axesSection, .axes => true
  | .nodeInd, .node => true
  | .nodeInd, .ind => true
  | _, _ => false

def accepts (u : Use) (F : Form) : Bool := lookupOk (lookupOf u) F

/-- 世界の通過: すべての軸の要素について、使う側が通る -/
def worldOk (u : Use) (fs : List Form) : Bool := fs.all (accepts u)

-- #71
theorem worldOk_replicate (u : Use) (F : Form) (n : Nat) (h : 1 ≤ n) :
    worldOk u (List.replicate n F) = accepts u F := by
  sorry

/-- 構造一致の順序つきの組の数（同じ定義のノード n 個の場合の、添字の組 i ≠ j の数） -/
def ordPairs (n : Nat) : Nat :=
  ((List.range n).map fun i => ((List.range n).filter fun j => i != j).length).sum

theorem identical_nodes_errors (n : Nat) : ordPairs n = n * (n - 1) := by
  sorry

-- #72
theorem accepts_eq_lookup (u : Use) (F : Form) : accepts u F = lookupOk (lookupOf u) F := by
  sorry

theorem each_lookup_has_use (l : Lookup) : ∃ u : Use, lookupOf u = l := by
  sorry

end B
