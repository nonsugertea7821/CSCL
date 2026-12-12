/- 限界の確認 #207・#208・#209・#210・#215 と、#216 の新しい限界（証明）。抽象と実装の対応は #42。 -/

/-! ## #207: 全称法則に書き直した法則の型の数が 2 であること（単調性）-/
namespace L207
abbrev World := Fin 3 → Fin 2 → Fin 2 → Bool
def le (W W' : World) : Prop := ∀ r x y, W r x y = true → W' r x y = true
def stepInc (inc : Fin 3 → Fin 3 → Bool) (W : World) : World :=
  fun s x y => W s x y || (List.finRange 3).any fun r => inc r s && W r x y
def stepComp (cmp : Fin 3 → Fin 3 → Fin 3 → Bool) (W : World) : World :=
  fun t x y => W t x y || (List.finRange 3).any fun r => (List.finRange 3).any fun s =>
    cmp r s t && (List.finRange 2).any fun z => W r x z && W s z y
def step (inc : Fin 3 → Fin 3 → Bool) (cmp : Fin 3 → Fin 3 → Fin 3 → Bool) (W : World) : World := stepComp cmp (stepInc inc W)
def iter (f : World → World) : Nat → World → World
  | 0, W => W
  | n+1, W => iter f n (f W)
def cl (inc : Fin 3 → Fin 3 → Bool) (cmp : Fin 3 → Fin 3 → Fin 3 → Bool) (k : Nat) (W : World) : World := iter (step inc cmp) k W

theorem stepInc_mono (inc) (W W' : World) (h : le W W') : le (stepInc inc W) (stepInc inc W') := by
  intro r x y hr
  simp only [stepInc, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at hr ⊢
  rcases hr with hr | ⟨a, ha, hinc, hW⟩
  · exact Or.inl (h _ _ _ hr)
  · exact Or.inr ⟨a, ha, hinc, h _ _ _ hW⟩

theorem stepComp_mono (cmp) (W W' : World) (h : le W W') : le (stepComp cmp W) (stepComp cmp W') := by
  intro r x y hr
  simp only [stepComp, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at hr ⊢
  rcases hr with hr | ⟨a, ha, b, hb, hc, z, hz, hW1, hW2⟩
  · exact Or.inl (h _ _ _ hr)
  · exact Or.inr ⟨a, ha, b, hb, hc, z, hz, h _ _ _ hW1, h _ _ _ hW2⟩

theorem step_mono (inc cmp) (W W' : World) (h : le W W') : le (step inc cmp W) (step inc cmp W') :=
  stepComp_mono cmp _ _ (stepInc_mono inc _ _ h)

theorem iter_mono (inc cmp) : ∀ (k : Nat) (W W' : World), le W W' → le (iter (step inc cmp) k W) (iter (step inc cmp) k W')
  | 0, W, W', h => h
  | k+1, W, W', h => iter_mono inc cmp k _ _ (step_mono inc cmp _ _ h)

theorem cl_mono (inc cmp k) (W W' : World) (h : le W W') : le (cl inc cmp k W) (cl inc cmp k W') := iter_mono inc cmp k W W' h

def negLaw (W : World) : World := fun r x y => W r x y || (r == 2 && W 0 x y && !W 1 x y)
def W0 : World := fun r x y => r == 0 && x == 0 && y == 1
def W1 : World := fun r x y => (r == 0 || r == 1) && x == 0 && y == 1
theorem negLaw_not_mono : le W0 W1 ∧ negLaw W0 2 0 1 = true ∧ negLaw W1 2 0 1 = false := by
  refine ⟨?_, by decide, by decide⟩
  intro r x y h
  revert h r x y
  decide
theorem no_schema_expresses_negLaw (inc cmp k) : ¬ (cl inc cmp k W0 2 0 1 = negLaw W0 2 0 1 ∧ cl inc cmp k W1 2 0 1 = negLaw W1 2 0 1) := by
  intro ⟨h0, h1⟩
  obtain ⟨hle, hn0, hn1⟩ := negLaw_not_mono
  have := cl_mono inc cmp k W0 W1 hle 2 0 1 (by rw [h0]; exact hn0)
  rw [h1] at this
  rw [hn1] at this
  cases this
end L207

/-! ## #208: 全称法則を当てはめた評価として比べた評価の数が 1 であること
否定の前提を持つ規則では、層の順に当てはめる評価と、層を無視して1回当てはめる評価で、閉じた集合が違う。1 つの評価で一致しても、ほかの評価で一致するとは限らない。 -/
namespace L208
structure St where (a b c : Bool) deriving DecidableEq
def r1 (s : St) : St := if s.a && !s.c then { s with b := true } else s   -- b ← a ∧ ¬c
def r2 (s : St) : St := if s.a then { s with c := true } else s            -- c ← a
def stratified (s : St) : St := r1 (r2 s)
def unstratified (s : St) : St := r2 (r1 s)
def start : St := ⟨true, false, false⟩
theorem differ : stratified start ≠ unstratified start := by decide
end L208

/-! ## #209: 全称法則を現在の言語で書いて型検査器に通した書き方の数が 6 であること
書き方の空間（関係の位置 × 個体の置き方 × 宣言の置き場所）の大きさが、試した数 6 より大きい。 -/
namespace L209
inductive Pos | premise | head deriving DecidableEq
inductive Ind | variable | fresh | reuse deriving DecidableEq
inductive Decl | fact | law deriving DecidableEq
def space : List (Pos × Ind × Decl) :=
  [Pos.premise, Pos.head].flatMap fun p => [Ind.variable, Ind.fresh, Ind.reuse].flatMap fun i => [Decl.fact, Decl.law].map fun d => (p, i, d)
def tried : Nat := 6
theorem space_card : space.length = 12 := by decide
theorem tried_lt_space : tried < space.length := by decide
end L209

/-! ## #210: 全称法則の宣言の関係として基礎の関係に足した数が 0 であること
基礎の関係（R）が同じ世界で、宣言の関係（include）が違うと、閉じた集合が違う。宣言の関係は、基礎の関係から決まらない。 -/
namespace L210
abbrev World := Fin 2 → Fin 2 → Bool
def base : World := fun x y => x == 0 && y == 1                 -- 基礎の関係 R
def closeIncl (inc : Bool) : World := fun x y => base x y || (inc && base x y)   -- inc のとき、S にも入れる（S の閉包は別の関係）
def derivedS (inc : Bool) : World := fun x y => inc && base x y
theorem independent : derivedS true ≠ derivedS false := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp [derivedS, base] at this
end L210

/-! ## #215: 案 B の合成の形を型検査器で実行した数が 0 であること
導く側に内容で決める個体を置く形は、個体の項が入れ子になりうる。項が増え続け、閉じた集合が有限でない規則がある。 -/
namespace L215
inductive Term | base : Term | sk : Term → Term deriving DecidableEq
def depth : Term → Nat | .base => 0 | .sk t => depth t + 1
def stepSet (S : List Term) : List Term := S ++ S.map Term.sk
def iter : Nat → List Term | 0 => [Term.base] | n+1 => stepSet (iter n)
theorem len_iter : ∀ n, (iter n).length = 2 ^ n
  | 0 => by simp [iter]
  | n+1 => by simp [iter, stepSet, len_iter n, Nat.pow_succ]; omega
theorem grows (n : Nat) : (iter n).length < (iter (n+1)).length := by
  rw [len_iter, len_iter, Nat.pow_succ]
  have := Nat.two_pow_pos n
  omega
end L215

/-! ## #213: 案 C を実行した前例の数が 1 であること -/
namespace L213
inductive Prec | P1 | P2 | P3 | P4 | P5 deriving DecidableEq
def executedUnderC : List Prec := [Prec.P5]
theorem count : executedUnderC.length = 1 := by decide
theorem P1_not : Prec.P1 ∉ executedUnderC := by decide
end L213

/-! ## #212: 地位の規則を法則で書いた本数が 0 であること
同じ法則が、法則の集合によって、公理にも定理にもなる。地位は、法則と集合の関係で、法則の性質でない。 -/
namespace L212
inductive Status | axiom_ | theorem_ | none deriving DecidableEq
/-- 法則を番号で表す。導出の規則: 0 と 1 から 2。 -/
def derivable (Γ : List Nat) (l : Nat) : Bool := l == 2 && Γ.contains 0 && Γ.contains 1
def status (Γ : List Nat) (l : Nat) : Status := if Γ.contains l then .axiom_ else if derivable (Γ.filter (· != l)) l then .theorem_ else .none
def writtenAsLaw : List Nat := []
theorem axiom_in_one : status [2] 2 = Status.axiom_ := by decide
theorem theorem_in_other : status [0, 1] 2 = Status.theorem_ := by decide
theorem count_zero : writtenAsLaw.length = 0 := by decide
end L212

/-! ## #217: 案 A の型に書き直した制約の数が 14 であること（#216 の P2）
54 本の制約を型に分けた本数。型の合計が 14、型に当てはまらないものが 40。 -/
namespace L217
def typeCounts : List Nat := [3, 2, 1, 3, 3, 1, 1]   -- 反対称・非対称・反射の否定・関数従属・包含の要請・単射・推移の要請
theorem matched : typeCounts.foldl (· + ·) 0 = 14 := by decide
theorem unmatched : 54 - typeCounts.foldl (· + ·) 0 = 40 := by decide
end L217

/-! ## #218: 規模を比べた世界の数が 201 であること（#216 の P2: 実データ 1 と摂動 200）
小さい世界（要素 3、関係 1）は、全世界（2^9 = 512）を数え上げられる。実測の世界の数は、全世界より少ない。 -/
namespace L218
abbrev W := Fin 3 → Fin 3 → Bool
def allWorlds : List W := (List.range 512).map fun n => fun x y => (n / 2 ^ (x.val * 3 + y.val)) % 2 == 1
def measured : Nat := 201
theorem all_card : allWorlds.length = 512 := by simp [allWorlds]
theorem measured_lt : measured < allWorlds.length := by rw [all_card]; decide
end L218

/-! ## #219: 規模を実行して測った前例の数が 3 であること（#216: P1・P2・P5）-/
namespace L219
inductive Prec | P1 | P2 | P3 | P4 | P5 deriving DecidableEq
def measuredByRun : List Prec := [Prec.P1, Prec.P2, Prec.P5]
theorem count : measuredByRun.length = 3 := by decide
theorem P3_not : Prec.P3 ∉ measuredByRun := by decide
end L219
