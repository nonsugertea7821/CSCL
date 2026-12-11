/-! 実験AU: 軸を足す操作と区別の終点（事前登録。証明は後の commit）
    定義 `Sys`・`IsBisim`・`Twin`・`Dist` は実験AF（exp/af-distinction-regress-lean）と同じ。 -/

structure Sys where
  lit : Nat → Nat
  refs : Nat → List Nat

def IsBisim (S : Sys) (R : Nat → Nat → Prop) : Prop :=
  ∀ x y, R x y → S.lit x = S.lit y ∧ (S.refs x).length = (S.refs y).length ∧
    ∀ (i a b : Nat), (S.refs x)[i]? = some a → (S.refs y)[i]? = some b → R a b

def Twin (S : Sys) (x y : Nat) : Prop := ∃ R, IsBisim S R ∧ R x y

/-- x から参照をたどって z に着く。 -/
inductive Reach (S : Sys) : Nat → Nat → Prop
  | refl (x : Nat) : Reach S x x
  | step {x a z : Nat} : a ∈ S.refs x → Reach S a z → Reach S x z

/-- 体系 S と S' が、x と y から参照でたどれるノードのすべてで同じ（リテラルと参照が同じ）。 -/
def SameBelow (S S' : Sys) (x y : Nat) : Prop :=
  ∀ z, (Reach S x z ∨ Reach S y z) → S'.lit z = S.lit z ∧ S'.refs z = S.refs z

-- 1. 足した部分が、x と y からたどれなければ、Twin は変わらない。
theorem same_below_twin (S S' : Sys) (x y : Nat) (h : SameBelow S S' x y) :
    Twin S x y ↔ Twin S' x y := by sorry

-- 2. 1 の対偶: 軸を足す前に Twin だった2つが、足したあとで Twin でなくなるなら、
--    x か y からたどれるノードのどれかで、リテラルか参照が変わっている。
theorem refine_reaches_changed (S S' : Sys) (x y : Nat)
    (h0 : Twin S x y) (h1 : ¬ Twin S' x y) :
    ∃ z, (Reach S x z ∨ Reach S y z) ∧ (S'.lit z ≠ S.lit z ∨ S'.refs z ≠ S.refs z) := by sorry

-- 3. 終点の違いがない軸の要素は、使う側で見分けられない（個体案 I0、節点案 N0）。
--    c' は c の参照の e を e' に置き換えたもの。e と e' は、リテラルが同じで、参照を持たない。
theorem same_atom_ref_twin (S : Sys) (c c' e e' : Nat)
    (hl : S.lit e = S.lit e') (hr : S.refs e = []) (hr' : S.refs e' = [])
    (hc : S.lit c = S.lit c')
    (hrefs : S.refs c' = (S.refs c).map (fun a => if a = e then e' else a)) :
    Twin S c c' := by sorry

-- 4. 終点の違い（リテラル）がある軸の要素は、使う側で見分けられる（軸名のリテラル S、節点案 N1）。
theorem diff_atom_ref_not_twin (S : Sys) (c c' e e' : Nat)
    (hl : S.lit e ≠ S.lit e')
    (hc : S.refs c = [e]) (hc' : S.refs c' = [e']) :
    ¬ Twin S c c' := by sorry
