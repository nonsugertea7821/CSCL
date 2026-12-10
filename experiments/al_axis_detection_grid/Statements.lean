/-! 実験AL: 区別の差の符号・大きさと、後退の停止点（事前登録。証明は後の commit） -/

structure Sys2 where
  lits : Nat → List Nat
  refs : Nat → List Nat

def IsBisim2 (S : Sys2) (R : Nat → Nat → Prop) : Prop :=
  ∀ x y, R x y → S.lits x = S.lits y ∧ (S.refs x).length = (S.refs y).length ∧
    ∀ (i a b : Nat), (S.refs x)[i]? = some a → (S.refs y)[i]? = some b → R a b

def Twin2 (S : Sys2) (x y : Nat) : Prop := ∃ R, IsBisim2 S R ∧ R x y

-- 1. Twin は対称（向きを入れ替えても同じ）。
theorem twin2_symm (S : Sys2) (x y : Nat) : Twin2 S x y → Twin2 S y x := by sorry

-- 2. リテラルの数が違えば（符号・大きさに依らず）区別できる。
theorem lit_count_ne (S : Sys2) (x y : Nat) :
    (S.lits x).length ≠ (S.lits y).length → ¬ Twin2 S x y := by sorry

-- 3. リテラルの値が違えば区別できる。
theorem lit_value_ne (S : Sys2) (x y : Nat) : S.lits x ≠ S.lits y → ¬ Twin2 S x y := by sorry

-- 4. 参照の数が違えば（符号・大きさに依らず）区別できる。
theorem ref_count_ne (S : Sys2) (x y : Nat) :
    (S.refs x).length ≠ (S.refs y).length → ¬ Twin2 S x y := by sorry

-- 5. 参照の置き換えは、宛先どうしが Twin かどうかに帰着する（後退）。
theorem retarget_regress (S : Sys2) (x y : Nat)
    (hl : S.lits x = S.lits y) (hn : (S.refs x).length = (S.refs y).length) :
    ¬ Twin2 S x y ↔ ∃ (i a b : Nat), (S.refs x)[i]? = some a ∧ (S.refs y)[i]? = some b ∧ ¬ Twin2 S a b := by sorry

-- 6. 宛先が Twin なら、置き換えても区別されない。
theorem retarget_to_twin (S : Sys2) (x y : Nat)
    (hl : S.lits x = S.lits y) (hn : (S.refs x).length = (S.refs y).length)
    (h : ∀ (i a b : Nat), (S.refs x)[i]? = some a → (S.refs y)[i]? = some b → Twin2 S a b) :
    Twin2 S x y := by sorry

-- 7. 極限（自分だけを指す参照）では、区別できない。
theorem loop_twin (S : Sys2) (x y : Nat)
    (hl : S.lits x = S.lits y) (hx : S.refs x = [x]) (hy : S.refs y = [y]) : Twin2 S x y := by sorry
