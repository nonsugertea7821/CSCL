/-! 実験AW: 別名か本物の区別かは、世界の構造から決まるか（事前登録。証明は後の commit）

  体系 `Sys` は実験AF と同じ（リテラル `lit`、順序つきの参照 `refs`）。
  「構造だけの法則」は、体系の同型で真偽が変わらない述語。
  「外の意味づけ」`kindOf` は、リテラルの値に、体系の外から付いた種類。 -/

structure Sys where
  lit : Nat → Nat
  refs : Nat → List Nat

/-- 同型: ノードの全単射 σ と、リテラルの単射な付け替え f で、リテラルと参照が移り合う。 -/
def Iso (S S' : Sys) : Prop :=
  ∃ (σ : Nat → Nat) (σ' : Nat → Nat) (f : Nat → Nat),
    (∀ x, σ' (σ x) = x) ∧ (∀ x, σ (σ' x) = x) ∧ (∀ a b, f a = f b → a = b) ∧
    ∀ x, S'.lit (σ x) = f (S.lit x) ∧ S'.refs (σ x) = (S.refs x).map σ

/-- 構造だけの法則: 同型な体系で、真偽が同じ。 -/
def StructLaw (L : Sys → Prop) : Prop := ∀ S S', Iso S S' → (L S ↔ L S')

/-- 別名の疑い: リテラルが違う2つのノードの、外から付いた種類が同じ。 -/
def AliasTruth (kindOf : Nat → Nat) (S : Sys) : Prop :=
  ∃ e e', S.lit e ≠ S.lit e' ∧ kindOf (S.lit e) = kindOf (S.lit e')

-- 1. 外の意味づけがリテラルの値だけに付くとき、構造だけの法則では判定できない。
--    具体: kindOf n = n / 2。体系 S01 は、ノード 0 のリテラルが 0、ほかが 1（別名の疑いあり）、S02 は、ノード 0 が 0、ほかが 2（なし）。S と S' は同型。
def kind2 (n : Nat) : Nat := n / 2
def S01 : Sys := ⟨fun n => if n = 0 then 0 else 1, fun _ => []⟩
def S02 : Sys := ⟨fun n => if n = 0 then 0 else 2, fun _ => []⟩

theorem iso_S01_S02 : Iso S01 S02 := by sorry
theorem alias_differs : AliasTruth kind2 S01 ∧ ¬ AliasTruth kind2 S02 := by sorry
theorem no_struct_law_decides_alias (L : Sys → Prop) (hL : StructLaw L)
    (hdec : ∀ S, L S ↔ AliasTruth kind2 S) : False := by sorry

-- 2. 体系に種類 kind を持たせ、同型が kind を保つとする。別名の疑いは、同型で変わらない。
structure SysK where
  s : Sys
  kind : Nat → Nat

def IsoK (A B : SysK) : Prop :=
  ∃ (σ : Nat → Nat) (σ' : Nat → Nat) (f : Nat → Nat),
    (∀ x, σ' (σ x) = x) ∧ (∀ x, σ (σ' x) = x) ∧ (∀ a b, f a = f b → a = b) ∧
    ∀ x, B.s.lit (σ x) = f (A.s.lit x) ∧ B.s.refs (σ x) = (A.s.refs x).map σ ∧ B.kind (σ x) = A.kind x

def AliasK (A : SysK) : Prop := ∃ e e', A.s.lit e ≠ A.s.lit e' ∧ A.kind e = A.kind e'

theorem aliasK_invariant (A B : SysK) (h : IsoK A B) : AliasK A ↔ AliasK B := by sorry

-- 3. 種類を読まない法則は、種類の置き方に依らない。したがって、別名の疑いを判定できない
--    （種類の表は、構造の法則から導けない）。
theorem kind_not_derivable (L : SysK → Prop) (hL : ∀ (S : Sys) (k k' : Nat → Nat), L ⟨S, k⟩ ↔ L ⟨S, k'⟩)
    (hdec : ∀ A, L A ↔ AliasK A) : False := by sorry
