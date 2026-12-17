/-! 領域の `uses` の関係（`O["domains"]`、cscl.yaml の library）で、2 つの領域の語を両方参照する法則を置ける領域の数。
領域: 0 signature、1 ontology、2 syntax、3 runtime、4 std、5 ja_basic、6 en_basic。
`uses`（使う領域）: ontology→signature、syntax→ontology、runtime→syntax、std→syntax、ja_basic→syntax・std、en_basic→syntax・std。
d が e を見る（sees）: d = e、または uses をたどって着く。置ける領域: 参照する語の領域をすべて見る領域。 -/

namespace Domains

def usesEdges : List (Nat × Nat) :=
  [(1, 0), (2, 1), (3, 2), (4, 2), (5, 2), (5, 4), (6, 2), (6, 4)]

/-- 見る関係（燃料つきの探索。領域の数 7 より多く辿る必要はない）。 -/
def seesB : Nat → Nat → Nat → Bool
  | 0, a, b => a == b
  | n + 1, a, b => a == b || usesEdges.any (fun e => e.1 == a && seesB n e.2 b)

/-- 参照する語の領域の集合 ds をすべて見る領域。 -/
def hosts (nDom : Nat) (ds : List Nat) : List Nat :=
  (List.range nDom).filter fun d => ds.all fun e => seesB 8 d e

/-- ja_basic（5）と en_basic（6）の両方の語を参照する法則を置ける領域は、現在の 7 つの領域に 0 個。 -/
theorem no_host_ja_en : hosts 7 [5, 6] = [] := by decide

/-- 領域 7（bilingual。5・6 を使う）を足すと、置ける領域がちょうど 1 つ（7）になる。 -/
def usesEdges' : List (Nat × Nat) := usesEdges ++ [(7, 5), (7, 6)]

def seesB' : Nat → Nat → Nat → Bool
  | 0, a, b => a == b
  | n + 1, a, b => a == b || usesEdges'.any (fun e => e.1 == a && seesB' n e.2 b)

def hosts' (nDom : Nat) (ds : List Nat) : List Nat :=
  (List.range nDom).filter fun d => ds.all fun e => seesB' 8 d e

theorem one_host_with_bilingual : hosts' 8 [5, 6] = [7] := by decide

/-- 領域を足しても、既存の組の置ける領域は変わらない。例: signature・ontology の語を参照する法則は、ontology 以上の領域のうち、最下は ontology。 -/
theorem lowest_ontology : (hosts' 8 [0, 1]).head? = some 1 := by decide

end Domains
