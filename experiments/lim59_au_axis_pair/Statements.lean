/-! 限界の確認 #59（事前登録。命題は sorry）。`Sys`・`IsBisim`・`Twin` は実験AF・AU と同じ。 -/
structure Sys where
  lit : Nat → Nat
  refs : Nat → List Nat

def IsBisim (S : Sys) (R : Nat → Nat → Prop) : Prop :=
  ∀ x y, R x y → S.lit x = S.lit y ∧ (S.refs x).length = (S.refs y).length ∧
    ∀ (i a b : Nat), (S.refs x)[i]? = some a → (S.refs y)[i]? = some b → R a b

def Twin (S : Sys) (x y : Nat) : Prop := ∃ R, IsBisim S R ∧ R x y

/-- 軸のノード e を指す参照を、全ノードの参照の列から取り除く（実験AU の `remove_axis` の抽象）。 -/
def removeAxis (S : Sys) (e : Nat) : Sys := { lit := S.lit, refs := fun n => (S.refs n).filter (· != e) }

/-- 軸のノード a・b の識別（リテラル）を同じにする（b のリテラルを a のリテラルにする）。 -/
def identify (S : Sys) (a b : Nat) : Sys := { lit := fun n => if n = b then S.lit a else S.lit n, refs := S.refs }

/-- 軸ごとの測定（A を1つだけ除く）は、軸の識別2つの違いだけで区別される組を数えない。 -/
theorem single_removal_misses_pair :
    ∃ (S : Sys) (x y a b : Nat), a ≠ b ∧
      ¬ Twin S x y ∧
      (∀ e, ¬ Twin (removeAxis S e) x y) ∧
      Twin (identify S a b) x y := by
  sorry

/-- 上の3つの集合（a だけを除く、b だけを除く、a・b の識別を同じにする）は、互いに含まれない。 -/
theorem pair_measure_not_covered :
    ∃ (S : Sys) (x y a b : Nat),
      ¬ Twin S x y ∧ ¬ Twin (removeAxis S a) x y ∧ ¬ Twin (removeAxis S b) x y ∧ Twin (identify S a b) x y := by
  sorry
