
/- ===== ここから実験R の命題（事前登録。証明は sorry）===== -/

/-! ### P7: 法則の種類の判定 -/

/-- 原子（pos・neg）だけを前提とするかの判定（真偽値）。 -/
def Lit.isAtomic {ι : Type} : Lit ι → Bool
  | .pos .. => true
  | .neg .. => true
  | .neq .. => false
  | .cntLe .. => false

def Rule.atomicB {ι : Type} (ρ : Rule ι) : Bool := ρ.body.all Lit.isAtomic

/-- P7a: 判定が真なら、`Rule.atomic`（Q の定義）が成り立つ。 -/
theorem P7_sound {ι : Type} (ρ : Rule ι) : ρ.atomicB = true → ρ.atomic := by sorry

/-- P7b: `Rule.atomic` が成り立てば、判定は真。 -/
theorem P7_complete {ι : Type} (ρ : Rule ι) : ρ.atomic → ρ.atomicB = true := by sorry

/-- P7c: 判定が真の規則は、置換可能な世界で、併合の前後で成り立ちが変わらない（S2 の言い換え）。 -/
theorem P7_merge_safe {α : Type u} {ι : Type} (s : Setoid α) (M : Model α ι)
    (hsub : ∀ r, Subst s (M r)) (ρ : Rule ι) (h : ρ.atomicB = true) :
    ρ.holds M ↔ ρ.holds (quotModel s M) := by sorry

/-! ### P4: 構造の類は、名前の付け替えで変わらない -/

/-- 式の言語（辞書、リスト、リテラル、ノードへの参照）。辞書の鍵とリテラルは自然数で表す。 -/
inductive Expr (N : Type) where
  | lit (k : Nat)
  | ref (n : N)
  | dict (kvs : List (Nat × Expr N))
  | lst (es : List (Expr N))

/- 式の中の参照を付け替える。 -/
mutual
def Expr.map {N M : Type} (f : N → M) : Expr N → Expr M
  | .lit k => .lit k
  | .ref n => .ref (f n)
  | .dict kvs => .dict (Expr.mapD f kvs)
  | .lst es => .lst (Expr.mapL f es)
def Expr.mapD {N M : Type} (f : N → M) : List (Nat × Expr N) → List (Nat × Expr M)
  | [] => []
  | (k, e) :: t => (k, Expr.map f e) :: Expr.mapD f t
def Expr.mapL {N M : Type} (f : N → M) : List (Expr N) → List (Expr M)
  | [] => []
  | e :: t => Expr.map f e :: Expr.mapL f t
end

/- 式の同値。参照どうしは r で比べる。リストと辞書は、順序を問わず（並べ替えて）要素ごとに比べる。 -/
mutual
inductive Eqv {N : Type} (r : N → N → Prop) : Expr N → Expr N → Prop
  | lit (k : Nat) : Eqv r (.lit k) (.lit k)
  | ref {a b : N} : r a b → Eqv r (.ref a) (.ref b)
  | dict {xs ys : List (Nat × Expr N)} : EqvD r xs ys → Eqv r (.dict xs) (.dict ys)
  | lst {xs ys : List (Expr N)} : EqvL r xs ys → Eqv r (.lst xs) (.lst ys)
inductive EqvL {N : Type} (r : N → N → Prop) : List (Expr N) → List (Expr N) → Prop
  | nil : EqvL r [] []
  | pick {x y : Expr N} {xs ys1 ys2 : List (Expr N)} :
      Eqv r x y → EqvL r xs (ys1 ++ ys2) → EqvL r (x :: xs) (ys1 ++ y :: ys2)
inductive EqvD {N : Type} (r : N → N → Prop) : List (Nat × Expr N) → List (Nat × Expr N) → Prop
  | nil : EqvD r [] []
  | pick {k : Nat} {x y : Expr N} {xs ys1 ys2 : List (Nat × Expr N)} :
      Eqv r x y → EqvD r xs (ys1 ++ ys2) → EqvD r ((k, x) :: xs) (ys1 ++ (k, y) :: ys2)
end

/-- 構造の類の細分（分割の細分）。k 回目の同値: 前の同値で同じで、かつ、式が前の同値の下で同値。 -/
def refine {N : Type} (df : N → Expr N) : Nat → N → N → Prop
  | 0 => fun _ _ => True
  | k + 1 => fun a b => refine df k a b ∧ Eqv (refine df k) (df a) (df b)

/-- P4: ノードの名前を一対一に付け替えても（σ と τ が互いに逆。式の中の参照も付け替える）、k 回目の同値は変わらない。 -/
theorem P4_rename {N N' : Type} (σ : N → N') (τ : N' → N) (hστ : ∀ n, τ (σ n) = n) (hτσ : ∀ n, σ (τ n) = n)
    (df : N → Expr N) (df' : N' → Expr N')
    (h : ∀ n, df' (σ n) = (df n).map σ) (k : Nat) (a b : N) :
    refine df' k (σ a) (σ b) ↔ refine df k a b := by sorry

/-- P4b: 各 k で、`refine` は同値関係（反射・対称・推移）である。 -/
theorem P4_equiv {N : Type} (df : N → Expr N) (k : Nat) : Equivalence (refine df k) := by sorry
