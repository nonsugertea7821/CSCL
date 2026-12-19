import Norm
set_option autoImplicit false
namespace CSCL
variable {V : Type}

/-- x が y を参照する。 -/
def Edge (G : Graph V) (x y : V) : Prop := y ∈ G.children x

/-- 参照の推移閉包（1 歩以上）。 -/
inductive Reaches (G : Graph V) : V → V → Prop
  | one {x y} : Edge G x y → Reaches G x y
  | step {x y z} : Edge G x y → Reaches G y z → Reaches G x z

/-- 辺が階数 rk を真に下げる（非巡回）なら、階数 ≤ n の x から推移閉包で届く先は、n 歩以内の先に入る。 -/
theorem mem_reach_of_reaches (G : Graph V) (rk : V → Nat) (hrk : ∀ x y, Edge G x y → rk y < rk x) :
    ∀ n x y, Reaches G x y → rk x ≤ n → y ∈ reach G n x := by
  intro n
  induction n with
  | zero =>
    intro x y h hx
    cases h with
    | one e => have := hrk x _ e; omega
    | step e _ => have := hrk x _ e; omega
  | succ n ih =>
    intro x y h hx
    cases h with
    | one e => simp only [reach]; exact List.mem_append_left _ e
    | step e r =>
      simp only [reach]
      apply List.mem_append_right
      rw [List.mem_flatMap]
      refine ⟨_, e, ih _ y r ?_⟩
      have := hrk x _ e; omega

/-- N1 ⇒ N2: 扇出 ≤ b、階数 ≤ d の非巡回な参照グラフで、x から届く先（の重複を含む列）の長さは S b d 以下。 -/
theorem N1_implies_N2 (G : Graph V) (b d : Nat) (rk : V → Nat) (hb : ∀ x, (G.children x).length ≤ b)
    (hrk : ∀ x y, Edge G x y → rk y < rk x) (x : V) (hx : rk x ≤ d) :
    (∀ y, Reaches G x y → y ∈ reach G d x) ∧ (reach G d x).length ≤ S b d :=
  ⟨fun y h => mem_reach_of_reaches G rk hrk d x y h hx, reach_length_le G b hb d x⟩

end CSCL
