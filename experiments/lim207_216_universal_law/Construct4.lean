/- 限界 #207・#208・#215・#218・#220・#221 の構成（人の指摘: 限界として置くと突破口を見落とす）。#207〜#221 を見直して、構成が見つかったものを書く。命題と証明を同時に置く（事前登録でない）。 -/

/-! ## #207: 否定の前提の型を 3 つ目の型として足すと、否定の前提を持つ法則が表せる -/
namespace C207
abbrev World := Fin 3 → Fin 2 → Fin 2 → Bool
/-- 型 3: `S(x,y) ← R(x,y) ∧ ¬Q(x,y)`（R・Q は基礎の関係、S の層は R・Q より上）。 -/
def stepNeg (r q s : Fin 3) (W : World) : World :=
  fun t x y => W t x y || (t == s && W r x y && !W q x y)
def negLaw (W : World) : World := fun r x y => W r x y || (r == 2 && W 0 x y && !W 1 x y)
theorem expresses (W : World) : stepNeg 0 1 2 W = negLaw W := by
  funext t x y
  simp [stepNeg, negLaw]
/-- 層別: 否定の対象 Q（1）は、導く関係 S（2）と別の層。S の導出は Q の値を変えない。 -/
theorem lower_unchanged (W : World) (x y : Fin 2) : stepNeg 0 1 2 W 1 x y = W 1 x y := by
  simp [stepNeg]
end C207

/-! ## #208: 評価の選び方は、完全モデル（全規則を満たす閉じた集合）で決まる。層の順の評価は完全モデル、層を無視した評価は違う -/
namespace C208
structure St where (a b c : Bool) deriving DecidableEq
def r1 (s : St) : St := if s.a && !s.c then { s with b := true } else s
def r2 (s : St) : St := if s.a then { s with c := true } else s
def stratified (s : St) : St := r1 (r2 s)
def unstratified (s : St) : St := r2 (r1 s)
def start : St := ⟨true, false, false⟩
/-- モデル: 全規則（b ← a ∧ ¬c、c ← a）の頭が成り立つ。b が成り立つのは、a ∧ ¬c の根拠があるときだけ（完全モデル）。 -/
def perfect (s : St) : Bool := (s.b == (s.a && !s.c)) && (!s.a || s.c)
theorem stratified_perfect : perfect (stratified start) = true := by decide
theorem unstratified_not_perfect : perfect (unstratified start) = false := by decide
end C208

/-! ## #215: 項の深さに上限 d を置く規則は、閉じた集合が有限（深さ d 以下の項だけ） -/
namespace C215
/-- 項 sk^n(base) を深さ n で表す。導く側 `sk(t)` を、t の深さが d 未満のときだけ導く。 -/
def stepCap (d : Nat) (S : List Nat) : List Nat := S ++ (S.filter (· < d)).map (· + 1)
def iterCap (d : Nat) : Nat → List Nat
  | 0 => [0]
  | n+1 => stepCap d (iterCap d n)
theorem bounded (d : Nat) : ∀ n, ∀ t ∈ iterCap d n, t ≤ d
  | 0 => by intro t h; simp [iterCap] at h; omega
  | n+1 => by
    intro t h
    simp only [iterCap, stepCap, List.mem_append, List.mem_map, List.mem_filter] at h
    rcases h with h | ⟨u, ⟨hu, hlt⟩, rfl⟩
    · exact bounded d n t h
    · simp at hlt; omega
/-- 深さ上限 3 では、3 段で閉じる（次の段で、新しい深さが増えない）。 -/
theorem closes_at_3 : ∀ t ∈ iterCap 3 5, t ∈ iterCap 3 3 := by decide
end C215

/-! ## #218: 小さい世界（要素 3、関係 1）の全 512 世界で、型 `非対称`（関係を変数にした 1 本）と元の法則（関係を定数にした 1 本）の違反の集合が一致する -/
namespace C218
abbrev W := Fin 3 → Fin 3 → Bool
def allWorlds : List W := (List.range 512).map fun n => fun x y => (n / 2 ^ (x.val * 3 + y.val)) % 2 == 1
def pairs : List (Fin 3 × Fin 3) := (List.finRange 3).flatMap fun x => (List.finRange 3).map fun y => (x, y)
/-- 元: `R(x,y) → ¬R(y,x)` の違反の集合。関係は定数。 -/
def violOrig (w : W) : List (Fin 3 × Fin 3) := pairs.filter fun p => w p.1 p.2 && w p.2 p.1
/-- 案 A: 関係を変数にして、宣言された関係の集合 D（0 番だけ）で当てはめる。 -/
def violA (D : List (Fin 1)) (w : Fin 1 → W) : List (Fin 3 × Fin 3) :=
  pairs.filter fun p => D.any fun r => w r p.1 p.2 && w r p.2 p.1
set_option maxRecDepth 100000 in
theorem all512 : allWorlds.all (fun w => violOrig w == violA [0] (fun _ => w)) = true := by decide
end C218

/-! ## #220: 導出の数は、導く事実を個体にした層（案 B）で数えられる。規則 1 本の集合と 2 本の集合で、閉じた事実は同じ、導出の数は 1 と 2 -/
namespace C220
/-- 導出を個体にした事実 (規則の番号, 事実の引数 a, b)。 -/
def derivations (rules : List Nat) : List (Nat × Nat × Nat) := rules.map fun r => (r, 0, 1)
theorem same_closed : ((derivations [0]).map (fun d => (d.2.1, d.2.2))).eraseDups = ((derivations [0, 1]).map (fun d => (d.2.1, d.2.2))).eraseDups := by decide
theorem counted : (derivations [0]).length = 1 ∧ (derivations [0, 1]).length = 2 := by decide
end C220

/-! ## #221: 法則の上の法則を、自分自身に当てはめられる。否定の対象を、その法則が導かない構造の事実にすると、割り当てが決まる -/
namespace C221
/-- 法則 0: 否定の前提を持つ（構造の事実）。法則 1: 肯定の前提だけ。法則 2: 上の法則 M 自身（`ok(l) ← law(l) ∧ ¬has_neg(l)`、`has_neg` は構造の事実）。 -/
def hasNeg : Nat → Bool | 0 => true | 1 => false | 2 => true | _ => false
def laws : List Nat := [0, 1, 2]
/-- M: `ok(l) ← law(l) ∧ ¬has_neg(l)`。M は、法則の集合 laws の全要素（M 自身を含む）に当てはまる。 -/
def okByM : List Nat := laws.filter fun l => !hasNeg l
theorem M_in_domain : 2 ∈ laws := by decide
theorem M_self_defined : (okByM.contains 2) = false := by decide
theorem consistent : okByM = [1] := by decide
end C221

/-! ## #217: 型に当てはまらない制約 40 本のうち、位置・端を変数にすると同じ形になる組（`run_open.py fam217`）は 5 組、11 本。40 本は 34 本になる -/
namespace C217
def families : List Nat := [2, 2, 2, 2, 3]
theorem reduced : 40 - families.foldl (· + ·) 0 + families.length = 34 := by decide
end C217

/-! ## #219: 規模を実行して測った前例の数が 4（P1・P2・P4・P5）。P4 は `run_open.py p4`（事前登録の命題は 3） -/
namespace C219
inductive Prec | P1 | P2 | P3 | P4 | P5 deriving DecidableEq
def measuredByRun : List Prec := [Prec.P1, Prec.P2, Prec.P4, Prec.P5]
theorem count : measuredByRun.length = 4 := by decide
theorem P3_not : Prec.P3 ∉ measuredByRun := by decide
end C219

/-! ## #209: 書き方の空間 18 通り（`universal_law_forms12`）。型検査器が受け付けるのは、導く側の個体が前提の個体で、宣言を事実（動詞の位置が事実）以外で書く 4 つ -/
namespace C209
inductive Pos | premise | head deriving DecidableEq
inductive Ind | variable | fresh | reuse deriving DecidableEq
inductive Decl | fact | law | factOfRelationIndividuals deriving DecidableEq
def space : List (Pos × Ind × Decl) :=
  [Pos.premise, Pos.head].flatMap fun p => [Ind.variable, Ind.fresh, Ind.reuse].flatMap fun i =>
    [Decl.fact, Decl.law, Decl.factOfRelationIndividuals].map fun d => (p, i, d)
/-- 型検査器の観測した受け付け（`results/forms12.json`）。 -/
def accepts (c : Pos × Ind × Decl) : Bool := c.2.1 == Ind.reuse && c.2.2 != Decl.fact
theorem space_card : space.length = 18 := by decide
theorem accepted_card : (space.filter accepts).length = 4 := by decide
theorem D2_accepted : accepts (Pos.head, Ind.reuse, Decl.law) = true := by decide
theorem A_rejected : accepts (Pos.premise, Ind.variable, Decl.fact) = false := by decide
end C209

/-! ## #213: 案 C を実行した前例の数が 2（P2・P5）。P2 は `run_open.py c2`（事前登録の命題は 1） -/
namespace C213
inductive Prec | P1 | P2 | P3 | P4 | P5 deriving DecidableEq
def executedUnderC : List Prec := [Prec.P2, Prec.P5]
theorem count : executedUnderC.length = 2 := by decide
theorem P1_not : Prec.P1 ∉ executedUnderC := by decide
end C213
