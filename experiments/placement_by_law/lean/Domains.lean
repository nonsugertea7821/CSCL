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

/-! 領域の空でない部分集合（ビット列 1〜127。ビット d が領域 d）ごとの、置ける領域と最下の領域。 -/

def hostsOfMask (m : Nat) : List Nat :=
  (List.range 7).filter fun d => (List.range 7).all fun e => !(m.testBit e) || seesB 8 d e

def lowestOfMask (m : Nat) : List Nat :=
  (hostsOfMask m).filter fun d => !((hostsOfMask m).any fun e => e != d && seesB 8 d e)

/-- 置ける領域が 0 の部分集合は 72 個（127 個のうち）。 -/
theorem hostless_count : ((List.range 128).filter fun m => m != 0 && (hostsOfMask m).isEmpty).length = 72 := by decide

/-- 最下の領域がちょうど 1 つの部分集合は 55 個。 -/
theorem unique_lowest_count : ((List.range 128).filter fun m => m != 0 && (lowestOfMask m).length == 1).length = 55 := by decide

/-- 最下の領域が 2 つ以上の部分集合は 0 個（置ける領域があれば、最下は 1 つに決まる）。 -/
theorem no_multiple_lowest : ((List.range 128).filter fun m => m != 0 && decide ((lowestOfMask m).length ≥ 2)).length = 0 := by decide

/-- 置ける領域が 0 の、2 つの領域の組は、(runtime, std)・(runtime, ja_basic)・(runtime, en_basic)・(ja_basic, en_basic) の 4 つ。 -/
theorem hostless_pairs :
    ((List.range 7).flatMap fun a => (List.range 7).filterMap fun b => if a < b && (hostsOfMask (2 ^ a + 2 ^ b)).isEmpty then some (a, b) else none)
      = [(3, 4), (3, 5), (3, 6), (5, 6)] := by decide

/-! 構成: 領域 7（top）が、runtime・ja_basic・en_basic を使う（std・syntax・ontology・signature はこれらを通して見える）。 -/

def usesTop : List (Nat × Nat) := usesEdges ++ [(7, 3), (7, 5), (7, 6)]

def seesT : Nat → Nat → Nat → Bool
  | 0, a, b => a == b
  | n + 1, a, b => a == b || usesTop.any (fun e => e.1 == a && seesT n e.2 b)

def hostsT (m : Nat) : List Nat :=
  (List.range 8).filter fun d => (List.range 7).all fun e => !(m.testBit e) || seesT 8 d e

def lowestT (m : Nat) : List Nat :=
  (hostsT m).filter fun d => !((hostsT m).any fun e => e != d && seesT 8 d e)

/-- top を足すと、元の 7 つの領域の空でない部分集合 127 個すべてで、最下の領域がちょうど 1 つになる。 -/
theorem top_unique_lowest : ((List.range 128).filter fun m => m != 0 && (lowestT m).length != 1).length = 0 := by decide

end Domains
