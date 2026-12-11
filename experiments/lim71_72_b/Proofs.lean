/- 限界の確認 #71・#72 の命題（証明）。 -/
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
  unfold worldOk
  cases n with
  | zero => omega
  | succ n =>
    rw [List.replicate_succ]
    cases hb : accepts u F <;> simp [List.all_cons, hb, List.all_replicate]

theorem fl (i : Nat) : ∀ n, i < n → ((List.range n).filter fun j => i != j).length = n - 1 := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro h
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases hin : i < n
    · have h1 := ih hin
      have hne : (i != n) = true := by simp; omega
      simp only [List.filter_cons, List.filter_nil, hne, h1]
      simp
      omega
    · have hi : i = n := by omega
      subst hi
      have hall : ((List.range i).filter fun j => i != j).length = i := by
        rw [List.filter_eq_self.mpr]
        · simp
        · intro j hj
          have := List.mem_range.mp hj
          simp; omega
      simp [hall]

theorem sumc (n m : Nat) : ((List.range n).map fun _ => m).sum = n * m := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp [Nat.succ_mul]


/-- 構造一致の順序つきの組の数（同じ定義のノード n 個の場合の、添字の組 i ≠ j の数） -/
def ordPairs (n : Nat) : Nat :=
  ((List.range n).map fun i => ((List.range n).filter fun j => i != j).length).sum

theorem identical_nodes_errors (n : Nat) : ordPairs n = n * (n - 1) := by
  unfold ordPairs
  have : (List.range n).map (fun i => ((List.range n).filter fun j => i != j).length)
      = (List.range n).map (fun _ => n - 1) := by
    apply List.map_congr_left
    intro i hi
    exact fl i n (List.mem_range.mp hi)
  rw [this, sumc]

-- #72
theorem accepts_eq_lookup (u : Use) (F : Form) : accepts u F = lookupOk (lookupOf u) F := rfl

theorem each_lookup_has_use (l : Lookup) : ∃ u : Use, lookupOf u = l := by
  cases l
  · exact ⟨.axis, rfl⟩
  · exact ⟨.with, rfl⟩

end B
