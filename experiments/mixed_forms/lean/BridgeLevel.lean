/- #271 の限界（型検査器の層）の突破口: 橋渡しの範囲を、層が同じ関係だけにすると、否定を通る循環は入らない。
   モデル: 関係を節点、前提の関係 → 頭の関係を辺（否定の前提なら否定の辺）とする依存グラフ E。層 lv は、
   辺 (a, b, n) について lv a + (否定なら 1、そうでなければ 0) ≤ lv b を満たす（strata の割り当てが満たす条件）。
   橋渡しは、範囲 B の関係 r と事実の個体の関係 f（fv・ff・ft・st）の間に、肯定の辺を両向きに足す。 -/
namespace BridgeLevel

abbrev Graph := Nat → Nat → Bool → Prop

def w (n : Bool) : Nat := if n then 1 else 0

def Valid (E : Graph) (lv : Nat → Nat) : Prop := ∀ a b n, E a b n → lv a + w n ≤ lv b

/-- 辺をたどる道。k は、道の上の否定の辺の本数。 -/
inductive Path (E : Graph) : Nat → Nat → Nat → Prop
  | refl : Path E a a 0
  | step : E a b n → Path E b c k → Path E a c (w n + k)

theorem path_level {E lv} (hv : Valid E lv) : Path E a c k → lv a + k ≤ lv c := by
  intro h
  induction h with
  | refl => simp
  | step he _ ih => have := hv _ _ _ he; omega

/-- 層が割り当てられた依存グラフに、否定を通る循環はない。 -/
theorem no_neg_cycle {E lv} (hv : Valid E lv) (a b : Nat) (k : Nat) :
    E a b true → Path E b a k → False := by
  intro he hp
  have h1 := hv _ _ _ he
  have h2 := path_level hv hp
  simp [w] at h1; omega

/-- 橋渡しの辺を足したグラフ。範囲 B の関係 r と、事実の個体の関係の集合 Fs の間に、肯定の辺を両向きに足す。 -/
def Bridged (E : Graph) (B Fs : Nat → Prop) : Graph :=
  fun a b n => E a b n ∨ (n = false ∧ ((B a ∧ Fs b) ∨ (Fs a ∧ B b)))

/-- 事実の個体の関係の層を k とし、範囲 B の関係の層がすべて k なら、橋渡しのあとも層の割り当てが成り立つ。 -/
theorem bridged_valid {E lv} (hv : Valid E lv) (B Fs : Nat → Prop) (k : Nat)
    (hB : ∀ r, B r → lv r = k) (hF : ∀ f, Fs f → lv f = k) : Valid (Bridged E B Fs) lv := by
  intro a b n h
  rcases h with h | ⟨rfl, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
  · exact hv _ _ _ h
  · simp [w, hB a ha, hF b hb]
  · simp [w, hF a ha, hB b hb]

/-- 範囲が同じ層の関係だけなら、橋渡しのあとの依存グラフに、否定を通る循環はない。 -/
theorem bridged_no_neg_cycle {E lv} (hv : Valid E lv) (B Fs : Nat → Prop) (k : Nat)
    (hB : ∀ r, B r → lv r = k) (hF : ∀ f, Fs f → lv f = k) (a b : Nat) (j : Nat) :
    Bridged E B Fs a b true → Path (Bridged E B Fs) b a j → False :=
  no_neg_cycle (bridged_valid hv B Fs k hB hF) a b j

/-- 層の違う関係 2 つを範囲に入れると、層の割り当てが成り立たない例（否定を通る循環がある）。
    節点 0 -否定→ 1、橋渡しで 0 と 1 が事実の個体の関係 2 を通ってつながる。 -/
def E0 : Graph := fun a b n => a = 0 ∧ b = 1 ∧ n = true
def Bad : Graph := Bridged E0 (fun r => r = 0 ∨ r = 1) (fun f => f = 2)

theorem bad_has_cycle : ∃ k, Bad 0 1 true ∧ Path Bad 1 0 k := by
  refine ⟨0 + 0, Or.inl ⟨rfl, rfl, rfl⟩, ?_⟩
  have e12 : Bad 1 2 false := Or.inr ⟨rfl, Or.inl ⟨Or.inr rfl, rfl⟩⟩
  have e20 : Bad 2 0 false := Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl rfl⟩⟩
  have p : Path Bad 1 0 (w false + (w false + 0)) :=
    .step e12 (.step e20 .refl)
  simpa [w] using p


/-- 層ごとに事実の個体の関係を分ける橋渡し: 関係 r と事実の個体の関係 f の対の集合 P について、
    対ごとに肯定の辺を両向きに足す。 -/
def BridgedBy (E : Graph) (P : Nat → Nat → Prop) : Graph :=
  fun a b n => E a b n ∨ (n = false ∧ (P a b ∨ P b a))

/-- 橋渡しの対 (r, f) がすべて同じ層なら、範囲に入る関係の層が違っていても、層の割り当てが成り立つ。 -/
theorem bridgedBy_valid {E lv} (hv : Valid E lv) (P : Nat → Nat → Prop)
    (hP : ∀ r f, P r f → lv r = lv f) : Valid (BridgedBy E P) lv := by
  intro a b n h
  rcases h with h | ⟨rfl, h | h⟩
  · exact hv _ _ _ h
  · simp [w, hP _ _ h]
  · simp [w, hP _ _ h]

theorem bridgedBy_no_neg_cycle {E lv} (hv : Valid E lv) (P : Nat → Nat → Prop)
    (hP : ∀ r f, P r f → lv r = lv f) (a b : Nat) (j : Nat) :
    BridgedBy E P a b true → Path (BridgedBy E P) b a j → False :=
  no_neg_cycle (bridgedBy_valid hv P hP) a b j

/-- 層 0 の関係 0、層 1 の関係 1（0 -否定→ 1）。層ごとに事実の個体の関係（0 の側は 2、1 の側は 3）を分けると、
    層の割り当て lv（0, 2 は 0、1, 3 は 1）が成り立つ。 -/
def lv01 : Nat → Nat := fun x => if x = 0 ∨ x = 2 then 0 else 1
def Pair01 : Nat → Nat → Prop := fun r f => (r = 0 ∧ f = 2) ∨ (r = 1 ∧ f = 3)
theorem split_example : Valid (BridgedBy E0 Pair01) lv01 := by
  apply bridgedBy_valid
  · intro a b n h; obtain ⟨rfl, rfl, rfl⟩ := h; simp [w, lv01]
  · intro r f h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [lv01]

#print axioms bridgedBy_no_neg_cycle
#print axioms split_example

#print axioms bridged_no_neg_cycle
#print axioms bad_has_cycle
end BridgeLevel
