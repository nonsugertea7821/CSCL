/- 実験: 区別する公理 D(A, Σ)（事前登録）。結果を見たあとで命題の文を変えるときは、理由を commit のメッセージに書き、元の文は消さない。 -/
namespace DAx

/-- ラベル付きの系: リテラルと、ラベルごとの参照の列 -/
structure LSys where
  lit : Nat → Nat
  rel : Nat → Nat → List Nat

/-- 根拠 Σ（ラベルの列）の双模倣 -/
def IsBisimS (S : LSys) (Σ' : List Nat) (R : Nat → Nat → Prop) : Prop :=
  ∀ x y, R x y → S.lit x = S.lit y ∧ ∀ r ∈ Σ', (S.rel r x).length = (S.rel r y).length ∧
    ∀ (i a b : Nat), (S.rel r x)[i]? = some a → (S.rel r y)[i]? = some b → R a b

def TwinS (S : LSys) (Σ' : List Nat) (x y : Nat) : Prop := ∃ R, IsBisimS S Σ' R ∧ R x y

/-- 区別する公理 D(A, Σ) -/
def DAx (S : LSys) (A : Nat → Prop) (Σ' : List Nat) : Prop :=
  ∀ u v, A u → A v → u ≠ v → ¬ TwinS S Σ' u v

theorem twinS_mono (S : LSys) (Σ1 Σ2 : List Nat) (h : ∀ r ∈ Σ1, r ∈ Σ2) (x y : Nat) :
    TwinS S Σ2 x y → TwinS S Σ1 x y := by
  sorry

theorem dax_mono_basis (S : LSys) (A : Nat → Prop) (Σ1 Σ2 : List Nat) (h : ∀ r ∈ Σ1, r ∈ Σ2) :
    DAx S A Σ1 → DAx S A Σ2 := by
  sorry

theorem dax_mono_domain (S : LSys) (A B : Nat → Prop) (Σ' : List Nat) (h : ∀ x, B x → A x) :
    DAx S A Σ' → DAx S B Σ' := by
  sorry

-- 実験AF の Sys（ラベル 0 = 参照の列）との対応
structure Sys where
  lit : Nat → Nat
  refs : Nat → List Nat

def IsBisim (S : Sys) (R : Nat → Nat → Prop) : Prop :=
  ∀ x y, R x y → S.lit x = S.lit y ∧ (S.refs x).length = (S.refs y).length ∧
    ∀ (i a b : Nat), (S.refs x)[i]? = some a → (S.refs y)[i]? = some b → R a b

def Twin (S : Sys) (x y : Nat) : Prop := ∃ R, IsBisim S R ∧ R x y

def toL (S : Sys) : LSys := ⟨S.lit, fun _ => S.refs⟩

theorem twinS_refs_iff_twin (S : Sys) (x y : Nat) : TwinS (toL S) [0] x y ↔ Twin S x y := by
  sorry

/-- `one_structure`: 構造が同じ2つは、同じノード -/
def OneStructure (S : Sys) : Prop := ∀ u v, Twin S u v → u = v

theorem one_structure_is_dax (S : Sys) : OneStructure S ↔ DAx (toL S) (fun _ => True) [0] := by
  sorry

-- 次元と換算の入れ子
/-- 観察する関数 f（組の値）で、領域 A の名前が違う2つが区別できる -/
def KeyDax {α : Type} (A : Nat → Prop) (f : Nat → α) : Prop :=
  ∀ u v, A u → A v → u ≠ v → f u ≠ f v

theorem nested_iff_joint (A : Nat → Prop) (kd sc : Nat → Nat) :
    KeyDax A (fun u => (kd u, sc u)) ↔ ∀ u v, A u → A v → u ≠ v → kd u = kd v → sc u ≠ sc v := by
  sorry

-- 具体例。軸 0 円、1 ドル、2 ユーロ、3 円2、4 ポンド、5 日、6 時間。次元 0 = お金、1 = 期間。
-- 基準（お金は円、期間は時間）への換算の比。円2 は円の別名（比 1）
def kd : Nat → Nat := fun u => if u = 5 ∨ u = 6 then 1 else 0
def scAll : Nat → Nat := fun u =>
  if u = 0 then 1 else if u = 1 then 150 else if u = 2 then 160 else if u = 3 then 1
  else if u = 4 then 190 else if u = 5 then 24 else 1

def withAlias : Nat → Prop := fun u => u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 5 ∨ u = 6
def withoutAlias : Nat → Prop := fun u => u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 4 ∨ u = 5 ∨ u = 6

theorem alias_caught : ¬ KeyDax withAlias (fun u => (kd u, scAll u)) := by
  sorry

theorem pound_passes : KeyDax withoutAlias (fun u => (kd u, scAll u)) := by
  sorry

theorem days_hours_distinct : kd 5 = kd 6 ∧ scAll 5 ≠ scAll 6 := by
  sorry

/-- 換算を書かない円2（換算なし = none）は、根拠が欠けているので通る -/
def scOpt : Nat → Option Nat := fun u =>
  if u = 3 then none else some (scAll u)

theorem undeclared_alias_passes : KeyDax withAlias (fun u => (kd u, scOpt u)) := by
  sorry

end DAx
