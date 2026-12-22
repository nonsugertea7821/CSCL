set_option autoImplicit false
/-!
# 変更される場所の定理（2、第 1 段）

関係名を定数に持つ法則（設計 C）と、関係名を変数にした法則と宣言の文（設計 V、ADR 0013 の案 {R}）を、小さな規則の言語で書く。
- T1: 同じ閉包を導く。
- T2: 関係（の組）を 1 つ足す変更で、V は法則を変えず宣言の文を 1 つ足し、C は法則を 1 本足す。
- T3: 頭に関係名の変数を持たない法則の集合が、関係 n の文を導くには、頭に n を名指す法則が要る。
モデルは私が置いた（README の定義）。Mathlib なし。
-/
namespace Footprint

/-- 関係名の項: 定数か変数。 -/
inductive NT (N : Type) | c : N → NT N | v : Nat → NT N

/-- 原子。`decl id ts` は、宣言の文（法則の型 id の、関係名の組 ts）。 -/
inductive Atom (N : Type)
  | same : Nat → Nat → Atom N
  | holds : NT N → Nat → Nat → Atom N
  | decl : Nat → List (NT N) → Atom N

structure Rule (N : Type) where
  prem : List (Atom N)
  head : Atom N

inductive Fact (N E : Type)
  | same : E → E → Fact N E
  | holds : N → E → E → Fact N E
  | decl : Nat → List N → Fact N E

variable {N E : Type}

def NT.inst (μ : Nat → N) : NT N → N
  | .c n => n
  | .v i => μ i

def Atom.inst (ν : Nat → E) (μ : Nat → N) : Atom N → Fact N E
  | .same i j => .same (ν i) (ν j)
  | .holds t i j => .holds (t.inst μ) (ν i) (ν j)
  | .decl d ts => .decl d (ts.map (NT.inst μ))

/-- 法則の集合 L と、基の事実 F から導かれる文（正の規則の最小不動点）。 -/
inductive Der (L : Rule N → Prop) (F : Fact N E → Prop) : Fact N E → Prop
  | base {f : Fact N E} : F f → Der L F f
  | step (r : Rule N) (hr : L r) (ν : Nat → E) (μ : Nat → N)
      (hp : ∀ a, a ∈ r.prem → Der L F (a.inst ν μ)) : Der L F (r.head.inst ν μ)

/-! ## 型（テンプレート）と、2 つの設計 -/

/-- 名前の変数 `v i`（i < k）を持つ法則の型。`id` は宣言の文の種類。 -/
structure Tpl (N : Type) where
  id : Nat
  k : Nat
  rule : Rule N

def NT.subst (us : Nat → NT N) : NT N → NT N
  | .c n => .c n
  | .v i => us i

def Atom.subst (us : Nat → NT N) : Atom N → Atom N
  | .same i j => .same i j
  | .holds t i j => .holds (t.subst us) i j
  | .decl d ts => .decl d (ts.map (NT.subst us))

def Rule.subst (us : Nat → NT N) (r : Rule N) : Rule N :=
  { prem := r.prem.map (Atom.subst us), head := r.head.subst us }

/-- 設計 C: 型の名前の変数を、組 ts の定数にした法則。 -/
def Tpl.cRule (τ : Tpl N) (ts : Nat → N) : Rule N := τ.rule.subst (fun i => .c (ts i))

/-- 設計 V: 型の法則に、宣言の文 `decl id (v 0, …, v (k-1))` を前提に足した、固定の 1 本。 -/
def Tpl.vRule (τ : Tpl N) : Rule N :=
  { prem := .decl τ.id ((List.range τ.k).map (fun i => NT.v i)) :: τ.rule.prem, head := τ.rule.head }

/-- 組の集合 T（長さ k の関係名の組。先頭の k 個だけが効く）。 -/
def Local (k : Nat) (T : (Nat → N) → Prop) : Prop :=
  ∀ ts ts', T ts → (∀ i, i < k → ts i = ts' i) → T ts'

def CL (τ : Tpl N) (T : (Nat → N) → Prop) : Rule N → Prop := fun r => ∃ ts, T ts ∧ r = τ.cRule ts
def VL (τ : Tpl N) : Rule N → Prop := fun r => r = τ.vRule

/-- 宣言の文の集合。 -/
def DF (τ : Tpl N) (T : (Nat → N) → Prop) : Fact N E → Prop :=
  fun f => ∃ ts, T ts ∧ f = Fact.decl τ.id ((List.range τ.k).map ts)

/-! ### T1 の補題 -/

theorem nt_subst_inst (ts : Nat → N) (μ : Nat → N) (t : NT N) :
    (t.subst (fun i => .c (ts i))).inst μ = t.inst ts := by
  cases t <;> rfl

theorem atom_subst_inst (ts : Nat → N) (ν : Nat → E) (μ : Nat → N) (a : Atom N) :
    (a.subst (fun i => .c (ts i))).inst ν μ = a.inst ν ts := by
  cases a with
  | same i j => rfl
  | holds t i j => simp [Atom.subst, Atom.inst, nt_subst_inst]
  | decl d us =>
    simp only [Atom.subst, Atom.inst, List.map_map]
    congr 1
    apply List.map_congr_left
    intro t _
    exact nt_subst_inst ts μ t

/-- 合わせる: 規則の頭は `decl` でない。 -/
def NoDeclHead (τ : Tpl N) : Prop := ∀ d us, τ.rule.head ≠ .decl d us

/-- 基の事実に宣言の文がない。 -/
def NoDecl (F : Fact N E → Prop) : Prop := ∀ d ns, ¬ F (.decl d ns)

theorem der_no_decl_head {L : Rule N → Prop} {F : Fact N E → Prop}
    (hL : ∀ r, L r → ∀ d us, r.head ≠ .decl d us) (hF : NoDecl F) :
    ∀ {f : Fact N E}, Der L F f → ∀ d ns, f = .decl d ns → False := by
  intro f h
  induction h with
  | base hf => intro d ns e; subst e; exact hF d ns hf
  | step r hr ν μ hp _ =>
    intro d ns e
    cases hh : r.head with
    | same i j => rw [hh] at e; simp [Atom.inst] at e
    | holds t i j => rw [hh] at e; simp [Atom.inst] at e
    | decl d' us => exact hL r hr d' us hh


/-- 型の本体の前提に、宣言の原子がない。 -/
def NoDeclBody (τ : Tpl N) : Prop := ∀ a, a ∈ τ.rule.prem → ∀ d us, a ≠ .decl d us

theorem vrule_head_not_decl (τ : Tpl N) (h : NoDeclHead τ) :
    ∀ r, VL τ r → ∀ d us, r.head ≠ .decl d us := by
  intro r hr d us
  subst hr
  exact h d us

theorem der_decl_is_DF (τ : Tpl N) (T : (Nat → N) → Prop) (F : Fact N E → Prop)
    (hF : NoDecl F) (h : NoDeclHead τ) {f : Fact N E}
    (hd : Der (VL τ) (fun f => F f ∨ DF τ T f) f) :
    ∀ d ns, f = .decl d ns → DF τ T f := by
  induction hd with
  | base hf =>
    intro d ns e
    rcases hf with hf | hf
    · subst e; exact absurd hf (hF d ns)
    · exact hf
  | step r hr ν μ hp _ =>
    intro d ns e
    exfalso
    cases hh : r.head with
    | same i j => rw [hh] at e; simp [Atom.inst] at e
    | holds t i j => rw [hh] at e; simp [Atom.inst] at e
    | decl d' us => exact vrule_head_not_decl τ h r hr d' us hh

theorem inst_not_decl (a : Atom N) (h : ∀ d us, a ≠ .decl d us) (ν : Nat → E) (μ : Nat → N) :
    ∀ d ns, a.inst ν μ ≠ Fact.decl d ns := by
  intro d ns
  cases a with
  | same i j => simp [Atom.inst]
  | holds t i j => simp [Atom.inst]
  | decl d' us => exact absurd rfl (h d' us)

/-- **T1（同じ閉包）**: 設計 C（組ごとの定数の法則）と設計 V（固定の 1 本と宣言の文）は、宣言の文でない文について、同じ文を導く。 -/
theorem T1 (τ : Tpl N) (T : (Nat → N) → Prop) (F : Fact N E → Prop)
    (hloc : Local τ.k T) (hnd : NoDeclHead τ) (hbody : NoDeclBody τ) (hF : NoDecl F)
    (f : Fact N E) (hf : ∀ d ns, f ≠ .decl d ns) :
    Der (CL τ T) F f ↔ Der (VL τ) (fun g => F g ∨ DF τ T g) f := by
  constructor
  · intro h
    induction h with
    | base hb => exact Der.base (Or.inl hb)
    | step r hr ν μ hp ih =>
      obtain ⟨ts, hT, rfl⟩ := hr
      have hhead : ((τ.cRule ts).head).inst ν μ = τ.rule.head.inst ν ts := by
        exact atom_subst_inst ts ν μ τ.rule.head
      rw [hhead]
      refine Der.step (L := VL τ) τ.vRule rfl ν ts ?_
      intro a ha
      simp only [Tpl.vRule, List.mem_cons] at ha
      rcases ha with rfl | ha
      · apply Der.base
        right
        refine ⟨ts, hT, ?_⟩
        simp [Atom.inst, List.map_map, Function.comp_def, NT.inst]
      · have hmem : a.subst (fun i => .c (ts i)) ∈ (τ.cRule ts).prem :=
          List.mem_map.mpr ⟨a, ha, rfl⟩
        have := ih _ hmem
        rw [atom_subst_inst] at this
        exact this (inst_not_decl a (hbody a ha) ν ts)
  · intro h
    induction h with
    | base hb =>
      rcases hb with hb | hb
      · exact Der.base hb
      · obtain ⟨ts, _, e⟩ := hb
        exact absurd e (hf _ _)
    | step r hr ν μ hp ih =>
      have hr' : r = τ.vRule := hr
      subst hr'
      -- 宣言の前提（先頭）から、組 μ が T に属する
      have hdecl : Der (VL τ) (fun g => F g ∨ DF τ T g)
          (Atom.inst ν μ (.decl τ.id ((List.range τ.k).map (fun i => NT.v i)))) :=
        hp _ (List.mem_cons_self ..)
      have hDF := der_decl_is_DF τ T F hF hnd hdecl _ _ rfl
      obtain ⟨ts, hT, he⟩ := hDF
      have hag : ∀ i, i < τ.k → ts i = μ i := by
        simp [Atom.inst, List.map_map, Function.comp_def, NT.inst] at he
        intro i hi
        exact (he i hi).symm
      have hTμ : T μ := hloc ts μ hT hag
      have hhead : (τ.cRule μ).head.inst ν μ = τ.vRule.head.inst ν μ :=
        atom_subst_inst μ ν μ τ.rule.head
      rw [← hhead]
      refine Der.step (L := CL τ T) (τ.cRule μ) ⟨μ, hTμ, rfl⟩ ν μ ?_
      intro a ha
      obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
      rw [atom_subst_inst]
      exact ih a0 (List.mem_cons_of_mem _ ha0) (inst_not_decl a0 (hbody a0 ha0) ν μ)

/-! ## T2: 組を 1 つ足す変更で、変わる場所 -/

/-- 組の集合に、組 t を 1 つ足す。 -/
def ins (T : (Nat → N) → Prop) (t : Nat → N) : (Nat → N) → Prop := fun ts => T ts ∨ ts = t

/-- **T2（C）**: 設計 C で組を 1 つ足すと、法則の集合に、その組の 1 本が増える（ほかは変わらない）。 -/
theorem T2_C (τ : Tpl N) (T : (Nat → N) → Prop) (t : Nat → N) :
    CL τ (ins T t) = fun r => CL τ T r ∨ r = τ.cRule t := by
  funext r
  apply propext
  constructor
  · rintro ⟨ts, hT | rfl, rfl⟩
    · exact Or.inl ⟨ts, hT, rfl⟩
    · exact Or.inr rfl
  · rintro (⟨ts, hT, rfl⟩ | rfl)
    · exact ⟨ts, Or.inl hT, rfl⟩
    · exact ⟨t, Or.inr rfl, rfl⟩

/-- 足した 1 本が、それまでの法則の集合に属さない（既存の組のどれとも同じ法則でない）とき、法則の集合が実際に増える。 -/
theorem T2_C_new (τ : Tpl N) (T : (Nat → N) → Prop) (t : Nat → N)
    (hnew : ∀ ts, T ts → τ.cRule ts ≠ τ.cRule t) :
    ¬ CL τ T (τ.cRule t) ∧ CL τ (ins T t) (τ.cRule t) := by
  constructor
  · rintro ⟨ts, hT, he⟩
    exact hnew ts hT he.symm
  · exact ⟨t, Or.inr rfl, rfl⟩

/-- **T2（V）**: 設計 V で組を 1 つ足すと、法則の集合 `VL τ` は同じで、宣言の文が 1 つ増える。 -/
theorem T2_V (τ : Tpl N) (T : (Nat → N) → Prop) (t : Nat → N) :
    VL τ = VL τ ∧ (DF τ (ins T t) : Fact N E → Prop) =
      fun f => DF τ T f ∨ f = Fact.decl τ.id ((List.range τ.k).map t) := by
  refine ⟨rfl, ?_⟩
  funext f
  apply propext
  constructor
  · rintro ⟨ts, hT | rfl, rfl⟩
    · exact Or.inl ⟨ts, hT, rfl⟩
    · exact Or.inr rfl
  · rintro (⟨ts, hT, rfl⟩ | rfl)
    · exact ⟨ts, Or.inl hT, rfl⟩
    · exact ⟨t, Or.inr rfl, rfl⟩

/-! ## 具体の型: 同値の下の合同（P4。関係 1 つ、位置 2 つ）と、包含（P5。関係の組） -/

/-- 同値の下の合同（第 1 引数）: `same(x,y) ∧ R(x,z) → R(y,z)`。 -/
def cong1 : Tpl N :=
  { id := 0, k := 1, rule := { prem := [.same 0 1, .holds (.v 0) 0 2], head := .holds (.v 0) 1 2 } }
/-- 同値の下の合同（第 2 引数）: `same(x,y) ∧ R(z,x) → R(z,y)`。 -/
def cong2 : Tpl N :=
  { id := 1, k := 1, rule := { prem := [.same 0 1, .holds (.v 0) 2 0], head := .holds (.v 0) 2 1 } }
/-- 包含: `R(x,y) → S(x,y)`。 -/
def incl : Tpl N :=
  { id := 2, k := 2, rule := { prem := [.holds (.v 0) 0 1], head := .holds (.v 1) 0 1 } }

theorem cong1_ok : NoDeclHead (cong1 : Tpl N) ∧ NoDeclBody (cong1 : Tpl N) := by
  constructor
  · intro d us h; simp [cong1] at h
  · intro a ha d us; simp [cong1] at ha; rcases ha with rfl | rfl <;> simp
theorem cong2_ok : NoDeclHead (cong2 : Tpl N) ∧ NoDeclBody (cong2 : Tpl N) := by
  constructor
  · intro d us h; simp [cong2] at h
  · intro a ha d us; simp [cong2] at ha; rcases ha with rfl | rfl <;> simp
theorem incl_ok : NoDeclHead (incl : Tpl N) ∧ NoDeclBody (incl : Tpl N) := by
  constructor
  · intro d us h; simp [incl] at h
  · intro a ha d us; simp [incl] at ha; rcases ha with rfl <;> simp

/-- 基礎の関係の名前の一覧 rels に対する、設計 C の法則（関係ごとに 2 本）。 -/
def cLaws (rels : List N) : List (Rule N) :=
  rels.flatMap (fun n => [cong1.cRule (fun _ => n), cong2.cRule (fun _ => n)])
/-- 設計 V の法則（関係の数によらない固定の 2 本）。 -/
def vLaws : List (Rule N) := [cong1.vRule, cong2.vRule]

theorem cLaws_length (rels : List N) : (cLaws rels).length = 2 * rels.length := by
  induction rels with
  | nil => rfl
  | cons n rs ih => simp [cLaws] at ih ⊢; omega

theorem vLaws_length : (vLaws : List (Rule N)).length = 2 := rfl

/-- **K1（基礎の関係 n を 1 つ足す）の変更される場所**: C は法則が 2 本増え、V は法則の列が同じ（`vLaws` は関係の一覧を引数に持たない）。 -/
theorem K1_C (n : N) (rels : List N) :
    cLaws (n :: rels) = [cong1.cRule (fun _ => n), cong2.cRule (fun _ => n)] ++ cLaws rels := by
  simp [cLaws]

/-! ## T3: 頭に関係名の変数を持たない法則は、名指さない関係の文を導かない -/

/-- 法則 r の頭が、関係 n の文を導きうる形（頭が `holds n …` か、頭の関係名が変数）。 -/
def Rule.derivesName (n : N) (r : Rule N) : Prop :=
  (∃ i j, r.head = .holds (.c n) i j) ∨ (∃ k i j, r.head = .holds (.v k) i j)

theorem name_derived (L : Rule N → Prop) (F : Fact N E → Prop) (n : N) {f : Fact N E}
    (h : Der L F f) : (∀ a b, f = .holds n a b → ¬ F f → ∃ r, L r ∧ r.derivesName n) := by
  induction h with
  | base hb => intro a b _ hnb; exact absurd hb hnb
  | step r hr ν μ hp _ =>
    intro a b e _
    refine ⟨r, hr, ?_⟩
    cases hh : r.head with
    | same i j => rw [hh] at e; simp [Atom.inst] at e
    | decl d us => rw [hh] at e; simp [Atom.inst] at e
    | holds t i j =>
      cases t with
      | c m =>
        rw [hh] at e
        simp [Atom.inst, NT.inst] at e
        left; exact ⟨i, j, by rw [hh, e.1]⟩
      | v k => right; exact ⟨k, i, j, hh⟩

/-- **T3（限界の形）**: `same(0,1)` と `holds n 0 2` から `holds n 1 2`（関係 n の合同）を導く法則の集合は、
頭が `holds n …` の法則か、頭の関係名が変数の法則を持つ。したがって、頭の関係名が定数だけの集合は、関係ごとに、その関係を名指す法則を要する。 -/
theorem T3 (L : Rule N → Prop) (n : N)
    (h : Der L (fun f => f = (Fact.same 0 1 : Fact N Nat) ∨ f = Fact.holds n 0 2) (Fact.holds n 1 2)) :
    ∃ r, L r ∧ r.derivesName n := by
  refine name_derived L _ n h 1 2 rfl ?_
  rintro (e | e) <;> simp at e

/-! ## 空でないことの確認: 設計 V は、宣言された関係 n の合同を導く -/

/-- 宣言の文 `decl 0 [n]` と基の事実から、V の法則 `cong1.vRule` が `holds n 1 2` を導く。 -/
theorem V_derives_cong (n : N) :
    Der (VL (cong1 : Tpl N))
      (fun f => f = (Fact.same 0 1 : Fact N Nat) ∨ f = Fact.holds n 0 2 ∨ f = Fact.decl 0 [n])
      (Fact.holds n 1 2) := by
  have := Der.step (L := VL (cong1 : Tpl N))
    (F := fun f => f = (Fact.same 0 1 : Fact N Nat) ∨ f = Fact.holds n 0 2 ∨ f = Fact.decl 0 [n])
    cong1.vRule rfl (fun i => i) (fun _ => n) (by
      intro a ha
      simp [Tpl.vRule, cong1] at ha
      rcases ha with rfl | rfl | rfl
      · exact Der.base (by simp [Atom.inst, NT.inst])
      · exact Der.base (by simp [Atom.inst])
      · exact Der.base (by simp [Atom.inst, NT.inst]))
  simpa [Tpl.vRule, cong1, Atom.inst, NT.inst] using this

/-- 設計 C でも、関係 n の定数の法則 `cong1.cRule (fun _ => n)` が `holds n 1 2` を導く（その法則は n を名指す）。 -/
theorem C_derives_cong (n : N) :
    Der (fun r => r = (cong1 : Tpl N).cRule (fun _ => n))
      (fun f => f = (Fact.same 0 1 : Fact N Nat) ∨ f = Fact.holds n 0 2) (Fact.holds n 1 2) := by
  have := Der.step (L := fun r => r = (cong1 : Tpl N).cRule (fun _ => n))
    (F := fun f => f = (Fact.same 0 1 : Fact N Nat) ∨ f = Fact.holds n 0 2)
    ((cong1 : Tpl N).cRule (fun _ => n)) rfl (fun i => i) (fun _ => n) (by
      intro a ha
      simp [Tpl.cRule, Rule.subst, cong1, Atom.subst, NT.subst] at ha
      rcases ha with rfl | rfl
      · exact Der.base (by simp [Atom.subst, Atom.inst])
      · exact Der.base (by simp [Atom.subst, Atom.inst, NT.subst, NT.inst]))
  simpa [Tpl.cRule, Rule.subst, cong1, Atom.subst, NT.subst, Atom.inst, NT.inst] using this

#print axioms T1
#print axioms T2_C
#print axioms T2_V
#print axioms T3
#print axioms V_derives_cong
#print axioms C_derives_cong
#print axioms cLaws_length

end Footprint
