/- 限界の確認 #107 の命題（事前登録）。Sys・IsBisim・Twin・Dist は実験AF（exp/af-distinction-regress-lean）と同じ。 -/
namespace A39s

structure Sys where
  lit : Nat → Nat
  refs : Nat → List Nat

def IsBisim (S : Sys) (R : Nat → Nat → Prop) : Prop :=
  ∀ x y, R x y → S.lit x = S.lit y ∧ (S.refs x).length = (S.refs y).length ∧
    ∀ (i a b : Nat), (S.refs x)[i]? = some a → (S.refs y)[i]? = some b → R a b

def Twin (S : Sys) (x y : Nat) : Prop := ∃ R, IsBisim S R ∧ R x y

def Dist (S : Sys) : Nat → Nat → Nat → Prop
  | 0, x, y => S.lit x ≠ S.lit y ∨ (S.refs x).length ≠ (S.refs y).length
  | k + 1, x, y => Dist S k x y ∨
      ∃ (i a b : Nat), (S.refs x)[i]? = some a ∧ (S.refs y)[i]? = some b ∧ Dist S k a b

/-- 分割の細分の第 k 段の同値（参照の並びは順序つき）。第 0 段は全部同じ類。 -/
def E (S : Sys) : Nat → Nat → Nat → Prop
  | 0, _, _ => True
  | k + 1, x, y => E S k x y ∧ S.lit x = S.lit y ∧ (S.refs x).length = (S.refs y).length ∧
      ∀ (i a b : Nat), (S.refs x)[i]? = some a → (S.refs y)[i]? = some b → E S k a b

theorem twin_iff_no_witness (S : Sys) (x y : Nat) :
    Twin S x y ↔ ∀ k, ¬ Dist S k x y := by
  sorry

theorem E_succ_iff_dist (S : Sys) (k x y : Nat) : E S (k + 1) x y ↔ ¬ Dist S k x y := by
  sorry

theorem stable_on_nodes_is_twin (S : Sys) (n : Nat) (hc : ∀ x, x < n → ∀ a ∈ S.refs x, a < n) (k : Nat)
    (h : ∀ x y, x < n → y < n → (E S (k + 1) x y ↔ E S k x y)) :
    ∀ x y, x < n → y < n → (E S k x y ↔ Twin S x y) := by
  sorry

theorem refinement_terminates (S : Sys) (n : Nat) (hc : ∀ x, x < n → ∀ a ∈ S.refs x, a < n) :
    ∃ k, k ≤ n * n ∧ ∀ x y, x < n → y < n → (E S (k + 1) x y ↔ E S k x y) := by
  sorry

/-- 挿入ソート（昇順）。`sig_classes` の `sorted(canon(v))` に当たる -/
def ins (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: t => if a ≤ b then a :: b :: t else b :: ins a t

def isort : List Nat → List Nat
  | [] => []
  | a :: t => ins a (isort t)

/-- 類の番号 c のもとで、ノード z の鍵 = （今の類、リテラル、参照先の類の昇順の列） -/
def uKey (S : Sys) (c : Nat → Nat) (z : Nat) : Nat × Nat × List Nat :=
  (c z, S.lit z, isort ((S.refs z).map c))

/-- 鍵が同じノードのうち、最初のノードの位置を、新しい類の番号にする（番号の付け直し） -/
def uStep (S : Sys) (ns : List Nat) (c : Nat → Nat) : Nat → Nat :=
  fun x => ((ns.find? fun z => uKey S c z == uKey S c x).getD 0)

def uCls (S : Sys) (ns : List Nat) : Nat → Nat → Nat
  | 0 => fun _ => 0
  | k + 1 => uStep S ns (uCls S ns k)

theorem unordered_differs_from_twin :
    ∃ (S : Sys) (ns : List Nat) (x y : Nat),
      (∀ z ∈ ns, uCls S ns 4 z = uCls S ns 3 z) ∧ uCls S ns 3 x = uCls S ns 3 y ∧ ¬ Twin S x y := by
  sorry

end A39s
