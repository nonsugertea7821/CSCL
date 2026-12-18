/- #271 の限界（P1 の混在 M1 の層の循環）。`gen_lean.py P1` が出す。 -/
namespace CycleP1
abbrev Edge := Nat × Nat × Bool   -- (前提の関係, 頭の関係, 否定の辺か)
def step (es : List Edge) (S : List Nat) : List Nat := (S ++ (es.filter (fun e => S.contains e.1)).map (fun e => e.2.1)).eraseDups
def reach (es : List Edge) (n a : Nat) : List Nat := (List.range n).foldl (fun S _ => step es S) [a]
/-- 否定の辺 (a, b) で、b から a に戻れるもの。 -/
def negCyc (es : List Edge) (n : Nat) : List (Nat × Nat) := (es.filter (fun e => e.2.2 && (reach es n e.2.1).contains e.1)).map (fun e => (e.1, e.2.1))
/-- edgesAll: 節点 = 0:bridged, 1:bridged1, 2:d_placed_by_mod_from, 3:d_placed_by_mod_up_from, 4:fact_from, 5:fact_to, 6:fact_verb, 7:form, 8:mod, 9:neg, 10:of, 11:position, 12:r_ancestor, 13:r_end_from, 14:r_end_new_kind, 15:r_end_to, 16:r_kind_up, 17:r_parent, 18:r_placed, 19:r_root, 20:stated -/
def edgesAll : List Edge := [(0, 4, false), (0, 5, false), (0, 6, false), (0, 7, false), (0, 8, false), (0, 9, false), (0, 10, false), (0, 11, false), (0, 12, false), (0, 13, false), (0, 14, false), (0, 15, false), (0, 16, false), (0, 17, false), (1, 4, false), (1, 6, false), (1, 18, false), (1, 19, false), (2, 18, false), (3, 18, false), (4, 7, false), (4, 8, false), (4, 9, false), (4, 10, false), (4, 11, false), (4, 12, false), (4, 13, false), (4, 14, false), (4, 15, false), (4, 16, false), (4, 17, false), (4, 18, false), (4, 19, false), (5, 7, false), (5, 8, false), (5, 9, false), (5, 10, false), (5, 11, false), (5, 12, false), (5, 13, false), (5, 14, false), (5, 15, false), (5, 16, false), (5, 17, false), (6, 7, false), (6, 8, false), (6, 9, false), (6, 10, false), (6, 11, false), (6, 12, false), (6, 13, false), (6, 14, false), (6, 15, false), (6, 16, false), (6, 17, false), (6, 18, false), (6, 19, false), (6, 20, false), (7, 4, false), (7, 5, false), (7, 6, false), (7, 18, false), (8, 4, false), (8, 5, false), (8, 6, false), (8, 18, false), (9, 4, false), (9, 5, false), (9, 6, false), (9, 18, true), (10, 4, false), (10, 5, false), (10, 6, false), (10, 18, false), (11, 4, false), (11, 5, false), (11, 6, false), (11, 18, false), (12, 4, false), (12, 5, false), (12, 6, false), (12, 18, false), (13, 4, false), (13, 5, false), (13, 6, false), (13, 18, false), (14, 4, false), (14, 5, false), (14, 6, false), (14, 18, false), (15, 4, false), (15, 5, false), (15, 6, false), (15, 18, false), (16, 4, false), (16, 5, false), (16, 6, false), (16, 18, false), (17, 4, false), (17, 5, false), (17, 6, false), (17, 18, true), (18, 4, false), (18, 6, false), (18, 18, false), (19, 4, false), (19, 6, false), (19, 18, true)]
def edgesAll_n : Nat := 21
/-- edgesAns: 節点 = 0:?r, 1:bridged, 2:bridged1, 3:d_placed_by_mod_from, 4:d_placed_by_mod_up_from, 5:fact_from, 6:fact_to, 7:fact_verb, 8:form, 9:mod, 10:neg, 11:of, 12:position, 13:r_ancestor, 14:r_end_from, 15:r_end_new_kind, 16:r_end_to, 17:r_kind_up, 18:r_parent, 19:r_placed, 20:r_root, 21:stated -/
def edgesAns : List Edge := [(0, 5, false), (0, 6, false), (0, 7, false), (1, 0, false), (1, 5, false), (1, 6, false), (1, 7, false), (2, 5, false), (2, 7, false), (2, 19, false), (3, 19, false), (4, 19, false), (5, 0, false), (5, 19, false), (6, 0, false), (7, 0, false), (7, 19, false), (7, 21, false), (8, 19, false), (9, 19, false), (10, 19, true), (11, 19, false), (12, 19, false), (13, 19, false), (14, 19, false), (15, 19, false), (16, 19, false), (17, 19, false), (18, 19, true), (19, 5, false), (19, 7, false), (19, 19, false), (20, 19, true)]
def edgesAns_n : Nat := 22
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
/-- 橋渡しの範囲がすべての関係のとき、否定を通る循環に入る否定の辺の本数 -/
theorem all_count : (negCyc edgesAll edgesAll_n).length = 3 := by decide +kernel
/-- 橋渡しの範囲が答えの関係だけのとき -/
theorem ans_count : (negCyc edgesAns edgesAns_n).length = 0 := by decide +kernel
#eval (negCyc edgesAll edgesAll_n)
#eval (negCyc edgesAns edgesAns_n)
end CycleP1
