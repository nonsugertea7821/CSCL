/- 実験: 区別する公理 D(A, Σ)（証明）。結果を見たあとで命題の文を変えるときは、理由を commit のメッセージに書き、元の文は消さない。 -/
namespace DAx

/-- ラベル付きの系: リテラルと、ラベルごとの参照の列 -/
structure LSys where
  lit : Nat → Nat
  rel : Nat → Nat → List Nat

/-- 根拠 Σ（ラベルの列）の双模倣 -/
def IsBisimS (S : LSys) (Bs : List Nat) (R : Nat → Nat → Prop) : Prop :=
  ∀ x y, R x y → S.lit x = S.lit y ∧ ∀ r ∈ Bs, (S.rel r x).length = (S.rel r y).length ∧
    ∀ (i a b : Nat), (S.rel r x)[i]? = some a → (S.rel r y)[i]? = some b → R a b

def TwinS (S : LSys) (Bs : List Nat) (x y : Nat) : Prop := ∃ R, IsBisimS S Bs R ∧ R x y

/-- 区別する公理 D(A, Σ) -/
def DAx (S : LSys) (A : Nat → Prop) (Bs : List Nat) : Prop :=
  ∀ u v, A u → A v → u ≠ v → ¬ TwinS S Bs u v

theorem twinS_mono (S : LSys) (B1 B2 : List Nat) (h : ∀ r ∈ B1, r ∈ B2) (x y : Nat) :
    TwinS S B2 x y → TwinS S B1 x y := by
  rintro ⟨R, hb, hR⟩
  exact ⟨R, fun x y hxy => ⟨(hb x y hxy).1, fun r hr => (hb x y hxy).2 r (h r hr)⟩, hR⟩

theorem dax_mono_basis (S : LSys) (A : Nat → Prop) (B1 B2 : List Nat) (h : ∀ r ∈ B1, r ∈ B2) :
    DAx S A B1 → DAx S A B2 := by
  intro hD u v hu hv hne ht
  exact hD u v hu hv hne (twinS_mono S B1 B2 h u v ht)

theorem dax_mono_domain (S : LSys) (A B : Nat → Prop) (Bs : List Nat) (h : ∀ x, B x → A x) :
    DAx S A Bs → DAx S B Bs := by
  intro hD u v hu hv hne
  exact hD u v (h u hu) (h v hv) hne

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
  constructor
  · rintro ⟨R, hb, hR⟩
    refine ⟨R, fun a b hab => ?_, hR⟩
    obtain ⟨hl, hr⟩ := hb a b hab
    exact ⟨hl, (hr 0 (by simp)).1, (hr 0 (by simp)).2⟩
  · rintro ⟨R, hb, hR⟩
    refine ⟨R, fun a b hab => ?_, hR⟩
    obtain ⟨hl, hn, hi⟩ := hb a b hab
    refine ⟨hl, fun r _ => ⟨hn, hi⟩⟩

/-- `one_structure`: 構造が同じ2つは、同じノード -/
def OneStructure (S : Sys) : Prop := ∀ u v, Twin S u v → u = v

theorem one_structure_is_dax (S : Sys) : OneStructure S ↔ DAx (toL S) (fun _ => True) [0] := by
  constructor
  · intro h u v _ _ hne ht
    exact hne (h u v ((twinS_refs_iff_twin S u v).1 ht))
  · intro h u v ht
    exact Classical.byContradiction fun hne => h u v trivial trivial hne ((twinS_refs_iff_twin S u v).2 ht)

-- 次元と換算の入れ子
/-- 観察する関数 f（組の値）で、領域 A の名前が違う2つが区別できる -/
def KeyDax {α : Type} (A : Nat → Prop) (f : Nat → α) : Prop :=
  ∀ u v, A u → A v → u ≠ v → f u ≠ f v

theorem nested_iff_joint (A : Nat → Prop) (kd sc : Nat → Nat) :
    KeyDax A (fun u => (kd u, sc u)) ↔ ∀ u v, A u → A v → u ≠ v → kd u = kd v → sc u ≠ sc v := by
  constructor
  · intro h u v hu hv hne hk heq
    exact h u v hu hv hne (by show (kd u, sc u) = (kd v, sc v); rw [hk, heq])
  · intro h u v hu hv hne heq
    have h1 : kd u = kd v := congrArg Prod.fst heq
    have h2 : sc u = sc v := congrArg Prod.snd heq
    exact h u v hu hv hne h1 h2

-- 具体例。軸 0 円、1 ドル、2 ユーロ、3 円2、4 ポンド、5 日、6 時間。次元 0 = お金、1 = 期間。
-- 基準（お金は円、期間は時間）への換算の比。円2 は円の別名（比 1）
def kd : Nat → Nat := fun u => if u = 5 ∨ u = 6 then 1 else 0
def scAll : Nat → Nat := fun u =>
  if u = 0 then 1 else if u = 1 then 150 else if u = 2 then 160 else if u = 3 then 1
  else if u = 4 then 190 else if u = 5 then 24 else 1

def withAlias : Nat → Prop := fun u => u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 5 ∨ u = 6
def withoutAlias : Nat → Prop := fun u => u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 4 ∨ u = 5 ∨ u = 6

theorem alias_caught : ¬ KeyDax withAlias (fun u => (kd u, scAll u)) := by
  intro h
  exact h 0 3 (by simp [withAlias]) (by simp [withAlias]) (by decide) (by decide)

theorem pound_passes : KeyDax withoutAlias (fun u => (kd u, scAll u)) := by
  intro u v hu hv hne heq
  unfold withoutAlias at hu hv
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact hne rfl | (revert heq; decide)

theorem days_hours_distinct : kd 5 = kd 6 ∧ scAll 5 ≠ scAll 6 := by
  decide

/-- 換算を書かない円2（換算なし = none）は、根拠が欠けているので通る -/
def scOpt : Nat → Option Nat := fun u =>
  if u = 3 then none else some (scAll u)

theorem undeclared_alias_passes : KeyDax withAlias (fun u => (kd u, scOpt u)) := by
  intro u v hu hv hne heq
  unfold withAlias at hu hv
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact hne rfl | (revert heq; decide)

end DAx

#print axioms DAx.twinS_mono
#print axioms DAx.dax_mono_basis
#print axioms DAx.dax_mono_domain
#print axioms DAx.twinS_refs_iff_twin
#print axioms DAx.one_structure_is_dax
#print axioms DAx.nested_iff_joint
#print axioms DAx.alias_caught
#print axioms DAx.pound_passes
#print axioms DAx.days_hours_distinct
#print axioms DAx.undeclared_alias_passes
