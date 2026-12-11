/- 限界の確認 #73・#74・#75 の命題（証明）。実験F（exp/ax-meaning-match）の世界の写し。 -/
namespace F

/-- 世界: kind の表（軸の要素の番号 → kind）と、換算の表（始点, 終点, 比: 始点 1 = 終点 r） -/
structure W where
  K : List Nat
  E : List (Nat × Nat × Nat)

/-- 軸の要素: yen 0・dollar 1・euro 2・sai 3・cm 4・people 5・days 6・hours 7 -/
def axes : List Nat := List.range 8
/-- kind: money 0・age 1・length 2・persons 3・duration 4 -/
def K0 : List Nat := [0, 0, 0, 1, 2, 3, 4, 4]
def C0 : W := ⟨K0, []⟩
def C1 : W := ⟨K0, [(1, 0, 150), (2, 0, 160), (6, 7, 24)]⟩

def kind (w : W) (a : Nat) : Nat := w.K.getD a 99

/-- 向きを問わずたどった換算の比（分子, 分母）。u から v。つながらなければ none。 -/
def path (E : List (Nat × Nat × Nat)) : Nat → List Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _, _ => none
  | fuel + 1, vis, u, v =>
    if u = v then some (1, 1) else
    E.findSome? fun e =>
      if e.1 = u && !vis.contains e.2.1 then
        (path E fuel (u :: vis) e.2.1 v).map fun p => (e.2.2 * p.1, p.2)
      else if e.2.1 = u && !vis.contains e.1 then
        (path E fuel (u :: vis) e.1 v).map fun p => (p.1, e.2.2 * p.2)
      else none

def ratio (w : W) (u v : Nat) : Option (Nat × Nat) := path w.E 9 [] u v

def ratioEq : Option (Nat × Nat) → Option (Nat × Nat) → Bool
  | none, none => true
  | some (n1, d1), some (n2, d2) => n1 * d2 == n2 * d1
  | _, _ => false

/-- D3 が (u, w) を誤りと言う -/
def d3 (w : W) (u v : Nat) : Bool := kind w u != kind w v || (u != v && (ratio w u v).isNone)

def P1 (w : W) (u v : Nat) : Bool := kind w u == kind w v
def P2 (w : W) (u v : Nat) : Bool := P1 w u v && (ratio w u v).isSome
def P3 (w : W) (u v : Nat) : Bool :=
  P2 w u v && (match ratio w u v with | some (n, d) => n == d | none => false)
def P4 (w : W) (u v : Nat) : Bool :=
  P1 w u v && axes.all fun x => x == u || x == v || ratioEq (ratio w u x) (ratio w v x)
def P5 (w : W) (u v : Nat) : Bool := axes.all fun x => d3 w u x == d3 w v x

/-- 順序のない対（u < v）28 -/
def pairs : List (Nat × Nat) := axes.flatMap fun u => (axes.filter (· > u)).map fun v => (u, v)

def hits (P : W → Nat → Nat → Bool) (w : W) : List (Nat × Nat) := pairs.filter fun p => P w p.1 p.2
def count (P : W → Nat → Nat → Bool) (w : W) : Nat := (hits P w).length

-- #73
theorem counts_C0 :
    [count P1 C0, count P2 C0, count P3 C0, count P4 C0, count P5 C0] = [4, 0, 0, 4, 0] := by
  decide

theorem counts_C1 :
    [count P1 C1, count P2 C1, count P3 C1, count P4 C1, count P5 C1] = [4, 4, 0, 1, 4] := by
  decide

theorem pairs_C1 :
    hits P1 C1 = [(0, 1), (0, 2), (1, 2), (6, 7)] ∧ hits P2 C1 = hits P1 C1 ∧ hits P5 C1 = hits P1 C1 := by
  decide

/-- 5つの特徴（特徴ベクトル） -/
def vec (w : W) (p : Nat × Nat) : List Bool :=
  [P1 w p.1 p.2, P2 w p.1 p.2, P3 w p.1 p.2, P4 w p.1 p.2, P5 w p.1 p.2]

def classes (w : W) : Nat := (pairs.map (vec w)).eraseDups.length

theorem classes_C0 : classes C0 = 2 := by
  decide

theorem classes_C1 : classes C1 = 3 := by
  decide

theorem definable_respects_classes (w : W) (g : List Bool → Bool) (p q : Nat × Nat)
    (h : vec w p = vec w q) : g (vec w p) = g (vec w q) := by
  rw [h]

-- #74
/-- 併合の記録 (A, B, 検出されなくなる組, D3 誤り C0, D3 誤り C1) -/
def merges : List (Nat × Nat × Nat × Nat × Nat) :=
  [(7, 6, 4, 4, 0), (6, 7, 4, 4, 0), (1, 0, 6, 6, 0), (2, 1, 2, 2, 0), (2, 0, 6, 6, 0), (3, 4, 2, 2, 2)]

def concepts : List Nat := [3, 1, 1, 1, 1, 1, 2, 1]

theorem witness_eq_concept_pairs :
    ∀ m ∈ merges, m.2.2.1 = 2 * concepts.getD m.1 0 * concepts.getD m.2.1 0 := by
  decide

theorem d3_record :
    ∀ m ∈ merges,
      m.2.2.2.1 = (if d3 C0 m.1 m.2.1 then m.2.2.1 else 0) ∧
      m.2.2.2.2 = (if d3 C1 m.1 m.2.1 then m.2.2.1 else 0) := by
  decide

theorem candidates_subset_merged :
    ∀ P ∈ [P1, P2, P3, P4, P5], ∀ w ∈ [C0, C1], ∀ p ∈ hits P w,
      ∃ m ∈ merges, (m.1 = p.1 ∧ m.2.1 = p.2) ∨ (m.1 = p.2 ∧ m.2.1 = p.1) := by
  decide

-- #75
theorem P1_ignores_conv (K : List Nat) (E E' : List (Nat × Nat × Nat)) :
    hits P1 ⟨K, E⟩ = hits P1 ⟨K, E'⟩ := by
  rfl

theorem P1_depends_on_kind :
    ∃ K K' : List Nat, count P1 ⟨K, []⟩ ≠ count P1 ⟨K', []⟩ := by
  exact ⟨K0, [0,0,0,1,1,3,4,4], by decide⟩

theorem P3_depends_on_ratio :
    ∃ E E' : List (Nat × Nat × Nat), count P3 ⟨K0, E⟩ ≠ count P3 ⟨K0, E'⟩ := by
  exact ⟨C1.E, [(1, 0, 1)], by decide⟩

theorem P2_ignores_ratio :
    hits P2 ⟨K0, [(1, 0, 1), (2, 0, 1), (6, 7, 1)]⟩ = hits P2 C1 := by
  decide

end F
