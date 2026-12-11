/- 限界の確認 #147・#148・#149 の証明（命題は事前登録のまま）。
   抽象と実装の対応は #42。 -/

/-! ## #147: 分化させた区別する公理の形が LD・LD2 の2通りであること -/
namespace L147

/-- 分化の形を、（親の概念が mod を持つか、子の概念が mod を持つか）に抽象する。 -/
structure Form where
  parentMod : Bool
  childMod : Bool
  deriving DecidableEq, Repr

def allForms : List Form := [⟨false, false⟩, ⟨false, true⟩, ⟨true, false⟩, ⟨true, true⟩]
/-- LD: 親は mod を持たない。子が mod を持つ。 -/
def LD : Form := ⟨false, true⟩
/-- LD2: 親も子も mod を持つ。 -/
def LD2 : Form := ⟨true, true⟩
def explored : List Form := [LD, LD2]

theorem explored_card : explored.length = 2 := by decide
theorem space_card : allForms.length = 4 := by decide
theorem explored_sub : ∀ f ∈ explored, f ∈ allForms := by decide
theorem explored_childMod : ∀ f ∈ explored, f.childMod = true := by decide
theorem unexplored_exists : ∃ f ∈ allForms, f ∉ explored := by decide
theorem unexplored_noChildMod : ∃ f ∈ allForms, f ∉ explored ∧ f.childMod = false := by decide

end L147

/-! ## #148: 世界が W0〜W4 の5つで、換算の比の同じさが個体の同一性で決まること -/
namespace L148

/-- 軸の要素: 次元の個体の番号、換算の比の個体の番号（換算の事実がなければ none）。 -/
structure Ax where
  kind : Nat
  ratio : Option Nat
  deriving DecidableEq, Repr

/-- 比の個体の値（番号 0 と 9 は、値が同じ 1 の別の個体）。 -/
def val : Nat → Nat
  | 0 => 1 | 9 => 1 | 1 => 150 | _ => 0

/-- 検査器の読み: 同じ次元で、同じ個体の比を持つ（個体の同一性）。 -/
def sameById (a b : Ax) : Bool := a.kind == b.kind && a.ratio.isSome && a.ratio == b.ratio
/-- 別の読み: 同じ次元で、比の値が同じ。 -/
def sameByVal (a b : Ax) : Bool := a.kind == b.kind && a.ratio.isSome && b.ratio.isSome && a.ratio.map val == b.ratio.map val

def yen : Ax := ⟨0, some 0⟩
def yen2W1 : Ax := ⟨0, some 0⟩   -- W1: 円と同じ個体の比
def yen2W2 : Ax := ⟨0, none⟩     -- W2: 換算の事実なし
def yen2W3 : Ax := ⟨0, some 9⟩   -- W3: 値が同じ別の個体
def yen2W4 : Ax := ⟨1, some 0⟩   -- W4: 別の次元の個体

theorem w1 : sameById yen yen2W1 = true ∧ sameByVal yen yen2W1 = true := by decide
theorem w2 : sameById yen yen2W2 = false ∧ sameByVal yen yen2W2 = false := by decide
theorem w3 : sameById yen yen2W3 = false ∧ sameByVal yen yen2W3 = true := by decide
theorem w4 : sameById yen yen2W4 = false ∧ sameByVal yen yen2W4 = false := by decide

/-- 円2 の状態: 換算の事実（なし・同じ個体・値が同じ別の個体・値が違う別の個体）× 次元の個体（同じ・別）。 -/
def states : List (Nat × Nat) := (List.range 4).flatMap fun r => (List.range 2).map fun k => (r, k)
/-- W1〜W4 が当てた状態（W0 は円2 を足さない）。 -/
def exploredStates : List (Nat × Nat) := [(1, 0), (0, 0), (2, 0), (1, 1)]

theorem states_card : states.length = 8 := by decide
theorem explored_sub : ∀ s ∈ exploredStates, s ∈ states := by decide
theorem explored_card : exploredStates.length = 4 := by decide
theorem unexplored_exists : ∃ s ∈ states, s ∉ exploredStates := by decide

end L148

/-! ## #149: 意味一致の候補が P1〜P4 で、D3 を使う P5 の外にあること -/
namespace L149

/-- 世界の観察できる内容: 軸の要素の次元と、基準への比。 -/
structure World where
  kind : Fin 3 → Nat
  ratio : Fin 3 → Option Nat

/-- P1: 同じ次元。 -/
def P1 (w : World) (u v : Fin 3) : Prop := w.kind u = w.kind v
/-- P3 の骨子: 同じ次元で、基準への比が同じ（どちらも換算あり）。 -/
def P3 (w : World) (u v : Fin 3) : Prop := w.kind u = w.kind v ∧ (w.ratio u).isSome ∧ w.ratio u = w.ratio v
/-- P5: D3（誤りと言う関係）が、u と v を区別しない。D3 は、世界のほかに、検査器の定義 d3 を引数に取る。 -/
def P5 (d3 : Fin 3 → Fin 3 → Bool) (u v : Fin 3) : Prop := ∀ x, d3 u x = d3 v x

/-- P1・P3 は、世界の観察できる内容だけで決まる（世界が同じなら同じ）。 -/
theorem p1_of_world (w w' : World) (hk : w.kind = w'.kind) (u v : Fin 3) : P1 w u v ↔ P1 w' u v := by
  unfold P1; rw [hk]
theorem p3_of_world (w w' : World) (hk : w.kind = w'.kind) (hr : w.ratio = w'.ratio) (u v : Fin 3) : P3 w u v ↔ P3 w' u v := by
  unfold P3; rw [hk, hr]
/-- P5 は、世界が同じでも、d3（検査器の定義）が変われば、変わる。 -/
theorem p5_depends_on_d3 : ∃ d3 d3' : Fin 3 → Fin 3 → Bool, ∃ u v, P5 d3 u v ∧ ¬ P5 d3' u v := by
  refine ⟨fun _ _ => true, fun u _ => decide (u = 0), 0, 1, ?_, ?_⟩
  · intro x; rfl
  · intro h; have := h 0; simp at this

end L149

#print axioms L147.unexplored_noChildMod
#print axioms L148.w3
#print axioms L148.unexplored_exists
#print axioms L149.p1_of_world
#print axioms L149.p3_of_world
#print axioms L149.p5_depends_on_d3
