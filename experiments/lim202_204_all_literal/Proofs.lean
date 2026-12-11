/- 限界の確認 #202・#203・#204（#192 の限界）の証明（命題は事前登録のまま）。抽象と実装の対応は #42。 -/

/-! ## #202: 被覆を検査した要素の数が 0 であること -/
namespace L202
/-- 要素 3 つ。観察 f は、要素 1・2 を区別しない。要請の領域 E は、組 (0, 1) だけ。 -/
def f : Fin 3 → Nat := fun e => if e = 0 then 0 else 1
def E : Fin 3 → Fin 3 → Bool := fun u v => u == 0 && v == 1
/-- 領域の中で、観察で区別できない異なる組がない（充足）。 -/
def satisfied : Bool := (List.finRange 3).all fun u => (List.finRange 3).all fun v => !E u v || u == v || f u != f v
/-- 観察で区別できない異なる組のすべてが、領域に入っている（被覆）。 -/
def covered : Bool := (List.finRange 3).all fun u => (List.finRange 3).all fun v => u == v || f u != f v || E u v
def checkedForCoverage : List Nat := []

theorem satisfied_true : satisfied = true := by decide
theorem covered_false : covered = false := by decide
theorem count_zero : checkedForCoverage.length = 0 := by decide
end L202

/-! ## #203: 名前のない要素のうち、検査した数が 0 であること -/
namespace L203
/-- 要素: （名前の有無、構造の番号）。 -/
abbrev El := Option Nat × Nat
def elements : List El := [(some 0, 0), (some 1, 1), (none, 2), (none, 2)]
def named : List El := elements.filter fun e => e.1.isSome
def unnamed : List El := elements.filter fun e => e.1.isNone
/-- 同じ構造の番号を持つ異なる要素の組の数。 -/
def twins (es : List El) : Nat := (es.foldl (fun acc e => acc + (es.filter fun e' => e'.2 == e.2).length - 1) 0)
def checkedUnnamed : List El := []

theorem named_no_twins : twins named = 0 := by decide
theorem unnamed_has_twins : twins unnamed = 2 := by decide
theorem count_zero : checkedUnnamed.length = 0 := by decide
end L203

/-! ## #204: 同型の判定が時間切れになった組の数 -/
namespace L204
/-- 時間切れの 13 組（#192 の結果）。 -/
def unresolved : List (String × String) :=
  [("overlap_down", "overlap_up"), ("one_spelling", "one_structure"), ("pair_near", "pair_back"),
   ("mod_differ_left", "mod_differ_right"), ("differ_left", "differ_right"),
   ("defined_by_mod", "defined_by_mod_with"), ("closed_under", "closed_under_back"),
   ("closed_under_mod", "closed_under_mod_back"),
   ("r_written", "sig_class"), ("part_of_verb", "part_from"), ("part_of_verb", "part_to"),
   ("fact_verb", "fact_from"), ("fact_verb", "fact_to")]
theorem unresolved_card : unresolved.length = 13 := by decide

/-- 置換を試す回数に上限（燃料）を付けた同型判定。見つからないまま燃料が尽きたら none。 -/
def perms : List (List (Fin 3)) := [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]
def edges : List (Fin 3 × Fin 3) := [(0, 1), (1, 2), (2, 0)]
def preserves (p : List (Fin 3)) : Bool :=
  edges.all fun e => edges.any fun e' => p.getD e.1.val 0 == e'.1 && p.getD e.2.val 0 == e'.2
/-- a を b に写す置換を、先頭から fuel 個まで試す。 -/
def isoFuel (fuel : Nat) (a b : Fin 3) : Option Bool :=
  let tried := perms.take fuel
  if tried.any (fun p => p.getD a.val 0 == b && preserves p) then some true
  else if fuel ≥ perms.length then some false else none

theorem timeout_small_fuel : isoFuel 1 0 1 = none := by decide
theorem decided_large_fuel : isoFuel 6 0 1 = some true := by decide
end L204

#print axioms L202.covered_false
