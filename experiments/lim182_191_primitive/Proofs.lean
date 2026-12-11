/- 限界の確認 #182〜#186・#190・#191 の証明（命題は事前登録のまま）。抽象と実装の対応は #42。 -/

def sameSet {α : Type} [DecidableEq α] (xs ys : List α) : Bool := xs.all (· ∈ ys) && ys.all (· ∈ xs)

/-! ## #182: 原始リテラルの数が、展開の終点のノード 3・基礎の関係 8・軸 6 の計 17 であること -/
namespace L182
def nodes : Nat := 3
def bases : Nat := 8
def axes : Nat := 6
theorem total_17 : nodes + bases + axes = 17 := by decide
/-- 17 個の原始リテラルを（種別, 番号）の列にする。 -/
def prims : List (Nat × Nat) :=
  (List.range 3).map (fun i => (0, i)) ++ (List.range 8).map (fun i => (1, i)) ++ (List.range 6).map (fun i => (2, i))
theorem prims_card : prims.length = 17 := by decide
end L182

/-! ## #183: 名前を入れ替える対象が、同じ種別の原始リテラルの組であること -/
namespace L183
open L182
def pairsAll : Nat := 17 * 16 / 2
def pairsSameKind : Nat := (3 * 2 / 2) + (8 * 7 / 2) + (6 * 5 / 2)
theorem same_kind_pairs : pairsSameKind = 46 := by decide
theorem all_pairs : pairsAll = 136 := by decide
theorem swapped_scope_smaller : pairsSameKind < pairsAll := by decide
/-- 数えた組は、全体の組のうち、種別が同じ組だけ。数えなかった組の数。 -/
theorem uncounted_pairs : pairsAll - pairsSameKind = 90 := by decide
end L183

/-! ## #184: 展開できるリテラルの構造グラフでの扱いが、無名の頂点（別名）の1通りであること -/
namespace L184
/-- 展開できるリテラル: （名前、展開の番号）。 -/
abbrev Def := Nat × Nat
def d0 : List Def := [(0, 5), (1, 5), (2, 6)]
def rename (a b : Nat) (d : List Def) : List Def := d.map fun x => (if x.1 == a then b else if x.1 == b then a else x.1, x.2)
/-- 無名の読み: 名前を消した展開の列。 -/
def anon (d : List Def) : List Nat := d.map (·.2)
/-- 名前つきの読み: 名前と展開の組の集合。 -/
def named (d : List Def) : List Def := d

theorem anon_invariant : sameSet (anon (rename 0 2 d0)) (anon d0) = true := by decide
theorem named_not_invariant : sameSet (named (rename 0 2 d0)) (named d0) = false := by decide
end L184

/-! ## #185: リストの位置の番号を辺のラベルにした読みの数が 1 であること -/
namespace L185
/-- 位置つきの読み: （位置の番号、要素）。 -/
def posEdges (xs : List Nat) : List (Nat × Nat) := (List.range xs.length).zip xs
def unlabeled (xs : List Nat) : List Nat := xs
theorem positional_differs : sameSet (posEdges [1, 2]) (posEdges [2, 1]) = false := by decide
theorem unlabeled_same : sameSet (unlabeled [1, 2]) (unlabeled [2, 1]) = true := by decide
end L185

/-! ## #186: 「名前だけが違う」の判定方法が、同型判定と名前の入れ替えの完全一致の2つであること -/
namespace L186
abbrev E := Fin 3 × Fin 3
def swapF (a b : Fin 3) (x : Fin 3) : Fin 3 := if x = a then b else if x = b then a else x
def rot : Fin 3 → Fin 3 | 0 => 1 | 1 => 2 | 2 => 0
def apply (π : Fin 3 → Fin 3) (es : List E) : List E := es.map fun e => (π e.1, π e.2)
def cyc : List E := [(0, 1), (1, 2), (2, 0)]
/-- 名前の入れ替えの完全一致（十分条件）。 -/
def exactSwap (a b : Fin 3) (es : List E) : Bool := sameSet (apply (swapF a b) es) es
/-- 同型（ここでは、3 つの要素の置換のうち、a を b に写し、データを保つものがある）。 -/
def iso (a b : Fin 3) (es : List E) : Bool :=
  [swapF 0 1, swapF 0 2, swapF 1 2, rot, rot ∘ rot, id].any fun π => π a == b && sameSet (apply π es) es

theorem exact_implies_iso_here : exactSwap 0 1 [(0, 2), (1, 2)] = true ∧ iso 0 1 [(0, 2), (1, 2)] = true := by decide
theorem iso_not_exact : iso 0 1 cyc = true ∧ exactSwap 0 1 cyc = false := by decide
end L186

/-! ## #190: 構造グラフに入れた資料が、5つであること -/
namespace L190
def sources : List String := ["ノード", "個体", "事実", "宣言", "文法・runtime"]
theorem five_sources : sources.length = 5 := by decide
/-- 辞書のキーとして現れる原始リテラルの資料を、グラフにつなぐかどうか。原始リテラル 0・1 の入れ替え。 -/
def sw (x : Nat) : Nat := if x = 0 then 1 else if x = 1 then 0 else x
def declEntries : List (Nat × Nat) := [(0, 0), (1, 1)]            -- 宣言に現れる（0 と 1 は対称）
def keyEntries : List (Nat × Nat) := [(0, 10), (1, 11)]           -- 辞書のキー 0・1 と、値の別々の定数
def swapped (es : List (Nat × Nat)) : List (Nat × Nat) := es.map fun e => (sw e.1, sw e.2)
theorem decl_only_symmetric : sameSet (swapped declEntries) declEntries = true := by decide
theorem with_keys_not_symmetric : sameSet (swapped (declEntries ++ keyEntries)) (declEntries ++ keyEntries) = false := by decide
end L190

/-! ## #191: 導出で得られる関係を含むモデルでの観察の測定数が 0 であること -/
namespace L191
abbrev R := List (Fin 3 × Fin 3)
/-- 導出規則 R(x, y) ∧ R(y, z) → T(x, z)。T の辺を足す（関係の種別 1）。 -/
def derive (es : List (Fin 3 × Fin 3)) : List (Nat × Fin 3 × Fin 3) :=
  es.map (fun e => (0, e.1, e.2)) ++
  (es.flatMap fun e1 => es.filterMap fun e2 => if e1.2 = e2.1 then some (1, e1.1, e2.2) else none)
def base : R := [(0, 1), (1, 2)]
def measurementsOnDerived : List Nat := []

theorem derived_measurements_zero : measurementsOnDerived.length = 0 := by decide
theorem closure_extends_base : (derive base).length > base.length := by decide
/-- 導出規則は、置換で保たれる（この例: 置換 rot で、基のデータが同じなら、導出したデータも同じ）。 -/
theorem derive_respects_perm : sameSet (derive (base.map fun e => (L186.rot e.1, L186.rot e.2))) ((derive base).map fun x => (x.1, L186.rot x.2.1, L186.rot x.2.2)) = true := by decide
end L191

#print axioms L186.iso_not_exact
