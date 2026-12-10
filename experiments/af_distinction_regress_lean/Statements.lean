/-! 実験AF: 構造による区別は後退するか（事前登録。証明は後の commit） -/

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

-- 1.
theorem twin_iff_no_witness (S : Sys) (x y : Nat) :
    Twin S x y ↔ ∀ k, ¬ Dist S k x y := by sorry

-- 2.
theorem dist_base (S : Sys) (k x y : Nat) :
    Dist S k x y → ∃ a b, S.lit a ≠ S.lit b ∨ (S.refs a).length ≠ (S.refs b).length := by sorry

-- 3.
theorem uniform_all_twin (S : Sys)
    (h : ∀ a b, S.lit a = S.lit b ∧ (S.refs a).length = (S.refs b).length) (x y : Nat) :
    Twin S x y := by sorry

-- 4.
theorem automorphism_twin (S : Sys) (σ : Nat → Nat)
    (hl : ∀ x, S.lit (σ x) = S.lit x) (hr : ∀ x, S.refs (σ x) = (S.refs x).map σ) (x : Nat) :
    Twin S x (σ x) := by sorry

-- 5.
theorem twin_unfold (S : Sys) (x y : Nat) :
    Twin S x y ↔ S.lit x = S.lit y ∧ (S.refs x).length = (S.refs y).length ∧
      ∀ (i a b : Nat), (S.refs x)[i]? = some a → (S.refs y)[i]? = some b → Twin S a b := by sorry

-- 6. 発行国の例。ノード: 0 円、1 ドル、2 日本、3 米国。
def issuerRefs : Nat → List Nat
  | 0 => [2]
  | 1 => [3]
  | _ => []

def symIssuer : Sys := ⟨fun _ => 0, issuerRefs⟩
def asymIssuer : Sys := ⟨fun n => if n = 2 then 1 else 0, issuerRefs⟩

theorem symmetric_issuer : Twin symIssuer 0 1 ∧ Twin symIssuer 2 3 := by sorry

theorem asymmetric_issuer : ¬ Twin asymIssuer 0 1 := by sorry
