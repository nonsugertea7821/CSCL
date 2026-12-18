/- #271 の限界（P4 の混在 M1 の層の循環）。`gen_lean.py P4` が出す。 -/
namespace CycleP4
abbrev Edge := Nat × Nat × Bool   -- (前提の関係, 頭の関係, 否定の辺か)
def step (es : List Edge) (S : List Nat) : List Nat := (S ++ (es.filter (fun e => S.contains e.1)).map (fun e => e.2.1)).eraseDups
def reach (es : List Edge) (n a : Nat) : List Nat := (List.range n).foldl (fun S _ => step es S) [a]
/-- 否定の辺 (a, b) で、b から a に戻れるもの。 -/
def negCyc (es : List Edge) (n : Nat) : List (Nat × Nat) := (es.filter (fun e => e.2.2 && (reach es n e.2.1).contains e.1)).map (fun e => (e.1, e.2.1))
/-- edgesAll: 節点 = 0:?r, 1:R0, 2:R1, 3:R2, 4:bridged, 5:bridged1, 6:cc, 7:d_R0_both, 8:d_R0_first, 9:d_R0_id, 10:d_R0_second, 11:eq_R0, 12:eq_R1, 13:eq_R2, 14:fact_from, 15:fact_to, 16:fact_verb, 17:stated -/
def edgesAll : List Edge := [(0, 14, false), (0, 16, false), (1, 11, false), (1, 14, false), (1, 15, false), (1, 16, false), (2, 12, false), (2, 14, false), (2, 15, false), (2, 16, false), (3, 13, false), (3, 14, false), (3, 15, false), (3, 16, false), (4, 1, false), (4, 2, false), (4, 3, false), (4, 6, false), (4, 11, false), (4, 12, false), (4, 13, false), (4, 14, false), (4, 15, false), (4, 16, false), (5, 0, false), (5, 14, false), (5, 16, false), (6, 11, false), (6, 12, false), (6, 13, false), (6, 14, false), (6, 15, false), (6, 16, false), (7, 11, false), (7, 12, false), (7, 13, false), (8, 11, false), (8, 12, false), (8, 13, false), (9, 11, false), (9, 12, false), (9, 13, false), (10, 11, false), (10, 12, false), (10, 13, false), (11, 14, false), (11, 15, false), (11, 16, false), (12, 14, false), (12, 15, false), (12, 16, false), (13, 14, false), (13, 15, false), (13, 16, false), (14, 0, false), (14, 1, false), (14, 2, false), (14, 3, false), (14, 6, false), (14, 11, false), (14, 12, false), (14, 13, false), (15, 1, false), (15, 2, false), (15, 3, false), (15, 6, false), (15, 11, false), (15, 12, false), (15, 13, false), (16, 0, false), (16, 1, false), (16, 2, false), (16, 3, false), (16, 6, false), (16, 11, false), (16, 12, false), (16, 13, false), (16, 17, false)]
def edgesAll_n : Nat := 18
/-- edgesAns: 節点 = 0:?r, 1:R0, 2:R1, 3:R2, 4:bridged, 5:bridged1, 6:cc, 7:d_R0_both, 8:d_R0_first, 9:d_R0_id, 10:d_R0_second, 11:eq_R0, 12:eq_R1, 13:eq_R2, 14:fact_from, 15:fact_to, 16:fact_verb, 17:stated -/
def edgesAns : List Edge := [(0, 14, false), (0, 16, false), (1, 11, false), (2, 12, false), (3, 13, false), (4, 11, false), (4, 12, false), (4, 13, false), (4, 14, false), (4, 15, false), (4, 16, false), (5, 0, false), (5, 14, false), (5, 16, false), (6, 11, false), (6, 12, false), (6, 13, false), (7, 11, false), (7, 12, false), (7, 13, false), (8, 11, false), (8, 12, false), (8, 13, false), (9, 11, false), (9, 12, false), (9, 13, false), (10, 11, false), (10, 12, false), (10, 13, false), (11, 14, false), (11, 15, false), (11, 16, false), (12, 14, false), (12, 15, false), (12, 16, false), (13, 14, false), (13, 15, false), (13, 16, false), (14, 0, false), (14, 11, false), (14, 12, false), (14, 13, false), (15, 11, false), (15, 12, false), (15, 13, false), (16, 0, false), (16, 11, false), (16, 12, false), (16, 13, false), (16, 17, false)]
def edgesAns_n : Nat := 18
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
/-- 橋渡しの範囲がすべての関係のとき、否定を通る循環に入る否定の辺の本数 -/
theorem all_count : (negCyc edgesAll edgesAll_n).length = 0 := by decide +kernel
/-- 橋渡しの範囲が答えの関係だけのとき -/
theorem ans_count : (negCyc edgesAns edgesAns_n).length = 0 := by decide +kernel
#eval (negCyc edgesAll edgesAll_n)
#eval (negCyc edgesAns edgesAns_n)
end CycleP4
