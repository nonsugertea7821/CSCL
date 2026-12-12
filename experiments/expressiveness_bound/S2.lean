/- #246 S2（入れ子の深さ）。定義は Statements.lean と同じ（コピー）。-/
/- #246 の命題（事前登録: 命題だけ。証明は `sorry`）。抽象と実装の対応は #42。-/
namespace Expr

inductive Ind : Type
  | el : Nat → Ind
  | sk : Nat → List Ind → Ind

structure Fact where
  rel : Nat
  args : List Ind

inductive RelSym : Type
  | const : Nat → RelSym
  | var : Nat → RelSym              -- c_R

inductive Term : Type
  | var : Nat → Term
  | const : Nat → Term
  | sk : RelSym → List Nat → Term      -- c_H: 内容で決める項 sk t [v₁, …]（タグ t は関係の記号。変数なら c_R も使う）

structure Atom where
  rel : RelSym
  args : List Term

inductive Prem : Type
  | atom : Atom → Prem
  | sent : Nat → Nat → Prem         -- c_S: 全文を動く

structure Rule where
  prem : List Prem
  head : List Atom

def RelSym.eval (ρ : Nat → Nat) : RelSym → Nat
  | .const r => r
  | .var v => ρ v

def Term.eval (σ : Nat → Ind) (ρ : Nat → Nat) : Term → Ind
  | .var v => σ v
  | .const k => Ind.el k
  | .sk t vs => Ind.sk (t.eval ρ) (vs.map σ)

def Atom.inst (σ : Nat → Ind) (ρ : Nat → Nat) (a : Atom) : Fact :=
  ⟨a.rel.eval ρ, a.args.map (Term.eval σ ρ)⟩

def Prem.matches (σ : Nat → Ind) (ρ : Nat → Nat) : Prem → Fact → Prop
  | .atom a, g => g = a.inst σ ρ
  | .sent f r, g => σ f = Ind.sk g.rel g.args ∧ ρ r = g.rel

inductive Der (Γ : List Rule) (W : Fact → Prop) : Fact → Prop
  | base {f : Fact} : W f → Der Γ W f
  | step (r : Rule) (hr : r ∈ Γ) (σ : Nat → Ind) (ρ : Nat → Nat) (g : Prem → Fact)
      (hm : ∀ p ∈ r.prem, p.matches σ ρ (g p)) (hd : ∀ p ∈ r.prem, Der Γ W (g p))
      (a : Atom) (ha : a ∈ r.head) : Der Γ W (a.inst σ ρ)

def Term.vars : Term → List Nat
  | .var v => [v]
  | .const _ => []
  | .sk _ vs => vs

def Prem.vars : Prem → List Nat
  | .atom a => a.args.flatMap Term.vars
  | .sent f _ => [f]

/-- 安全: 導く原子の変数は、前提に現れる。 -/
def Rule.Safe (r : Rule) : Prop :=
  ∀ a ∈ r.head, ∀ t ∈ a.args, ∀ v ∈ t.vars, ∃ p ∈ r.prem, v ∈ p.vars

/-- 文の前提（c_S）を持たない。 -/
def NoSent (Γ : List Rule) : Prop := ∀ r ∈ Γ, ∀ p ∈ r.prem, ∃ a, p = Prem.atom a

/-- 文 f を言う文。 -/
def S : Nat := 1000
def stated (f : Fact) : Fact := ⟨S, [Ind.sk f.rel f.args]⟩

/-- S1: 世界のどの文についても stated が導かれる。 -/
def ExpressesStated (Γ : List Rule) : Prop :=
  ∀ (W : Fact → Prop) (f : Fact), W f → Der Γ W (stated f)


/-! ## S2: 入れ子の文 -/
def SAYS : Nat := 2000
def SUP : Nat := 2001
def sentOf (g : Fact) : Ind := Ind.sk g.rel g.args
/-- 話者 a が文 g を言う文（3 つ目は付き物の印。引数の数を 3 にして、2 つの引数の基の文と区別する）。 -/
def says (a : Nat) (g : Fact) : Fact := ⟨SAYS, [Ind.el a, sentOf g, Ind.el 0]⟩
def nest : List Nat → Fact → Fact
  | [], g => g
  | a :: as, g => says a (nest as g)
def sup (g : Fact) : Fact := ⟨SUP, [sentOf g]⟩

/-- S2 の完全性: 最も内側の文 r(x, y) が導かれ、入れ子の各段の says の文が世界にあるなら、全体の文が supported。深さによらない。 -/
def SupComplete (Γ : List Rule) : Prop :=
  ∀ (W : Fact → Prop) (as : List Nat) (r : Nat) (x y : Ind),
    (∀ bs, bs <:+ as → bs ≠ [] → W (nest bs ⟨r, [x, y]⟩)) →
    Der Γ W ⟨r, [x, y]⟩ → Der Γ W (sup (nest as ⟨r, [x, y]⟩))

/-- 規則 2 本（c_R・c_H を使う。c_S は使わない）。 -/
def rBase : Rule :=
  ⟨[Prem.atom ⟨RelSym.var 0, [Term.var 0, Term.var 1]⟩],
   [⟨RelSym.const SUP, [Term.sk (RelSym.var 0) [0, 1]]⟩]⟩
def rStep : Rule :=
  ⟨[Prem.atom ⟨RelSym.const SAYS, [Term.var 0, Term.var 1, Term.var 2]⟩,
    Prem.atom ⟨RelSym.const SUP, [Term.var 1]⟩],
   [⟨RelSym.const SUP, [Term.sk (RelSym.const SAYS) [0, 1, 2]]⟩]⟩
def Γ2 : List Rule := [rBase, rStep]

theorem Γ2_safe : ∀ r ∈ Γ2, r.Safe := by
  intro r hr a ha t ht v hv
  simp [Γ2] at hr
  rcases hr with rfl | rfl
  · simp [rBase] at ha; subst ha; simp at ht; subst ht
    simp [Term.vars] at hv
    refine ⟨Prem.atom ⟨RelSym.var 0, [Term.var 0, Term.var 1]⟩, by simp [rBase], ?_⟩
    rcases hv with rfl | rfl <;> simp [Prem.vars, Term.vars]
  · simp [rStep] at ha; subst ha; simp at ht; subst ht
    simp [Term.vars] at hv
    refine ⟨Prem.atom ⟨RelSym.const SAYS, [Term.var 0, Term.var 1, Term.var 2]⟩, by simp [rStep], ?_⟩
    rcases hv with rfl | rfl | rfl <;> simp [Prem.vars, Term.vars]

theorem Γ2_noSent : NoSent Γ2 := by
  intro r hr p hp
  simp [Γ2] at hr
  rcases hr with rfl | rfl
  · simp [rBase] at hp; exact ⟨_, hp⟩
  · simp [rStep] at hp; rcases hp with rfl | rfl <;> exact ⟨_, rfl⟩

theorem Γ2_complete : SupComplete Γ2 := by
  intro W as r x y hW hD
  induction as with
  | nil =>
    -- 基の規則
    let σ : Nat → Ind := fun v => if v = 0 then x else y
    let ρ : Nat → Nat := fun _ => r
    have h := Der.step (Γ := Γ2) (W := W) rBase (by simp [Γ2]) σ ρ
      (fun p => match p with | .atom a => a.inst σ ρ | .sent _ _ => ⟨0, []⟩)
      (by intro p hp; simp [rBase] at hp; subst hp; simp [Prem.matches])
      (by intro p hp; simp [rBase] at hp; subst hp; simpa [Atom.inst, RelSym.eval, Term.eval, σ, ρ] using hD)
      ⟨RelSym.const SUP, [Term.sk (RelSym.var 0) [0, 1]]⟩ (by simp [rBase])
    simpa [Atom.inst, RelSym.eval, Term.eval, sup, sentOf, nest, σ, ρ] using h
  | cons a as ih =>
    have hsuf : ∀ bs, bs <:+ as → bs ≠ [] → W (nest bs ⟨r, [x, y]⟩) := by
      intro bs hb hne
      exact hW bs (hb.trans (List.suffix_cons a as)) hne
    have hI := ih hsuf
    have hS := hW (a :: as) (List.suffix_refl _) (by simp)
    let g := nest as ⟨r, [x, y]⟩
    let σ : Nat → Ind := fun v => if v = 0 then Ind.el a else if v = 1 then sentOf g else Ind.el 0
    let ρ : Nat → Nat := fun _ => 0
    have h := Der.step (Γ := Γ2) (W := W) rStep (by simp [Γ2]) σ ρ
      (fun p => match p with | .atom a' => a'.inst σ ρ | .sent _ _ => ⟨0, []⟩)
      (by intro p hp; simp [rStep] at hp; rcases hp with rfl | rfl <;> simp [Prem.matches])
      (by
        intro p hp; simp [rStep] at hp
        rcases hp with rfl | rfl
        · exact Der.base (by simpa [Atom.inst, RelSym.eval, Term.eval, says, σ, ρ, nest] using hS)
        · simpa [Atom.inst, RelSym.eval, Term.eval, sup, σ, ρ] using hI)
      ⟨RelSym.const SUP, [Term.sk (RelSym.const SAYS) [0, 1, 2]]⟩ (by simp [rStep])
    simpa [Atom.inst, RelSym.eval, Term.eval, sup, sentOf, says, nest, σ, ρ] using h

/-- S2 の健全性: 世界に supported の文が無いとき、入れ子の文が supported なら、最も内側の文が導かれる。 -/
def SupSound (Γ : List Rule) : Prop :=
  ∀ (W : Fact → Prop), (∀ f, W f → f.rel ≠ SUP) →
    ∀ (as : List Nat) (r : Nat) (x y : Ind),
      Der Γ W (sup (nest as ⟨r, [x, y]⟩)) → Der Γ W ⟨r, [x, y]⟩

theorem Γ2_sound : SupSound Γ2 := by
  intro W hW as r x y hD
  have key : ∀ f, Der Γ2 W f → ∀ as, f = sup (nest as ⟨r, [x, y]⟩) → Der Γ2 W ⟨r, [x, y]⟩ := by
    intro f hf
    induction hf with
    | base h =>
      intro as' he
      exact absurd (by rw [he]; rfl) (hW _ h)
    | step r' hr σ ρ g' hm hd a ha ih =>
      intro as' he
      simp [Γ2] at hr
      rcases hr with rfl | rfl
      · -- 基の規則: 関係 ρ 0 の文 (σ 0, σ 1) から
        simp [rBase] at ha; subst ha
        have hp : Prem.atom ⟨RelSym.var 0, [Term.var 0, Term.var 1]⟩ ∈ rBase.prem := by simp [rBase]
        have hmp := hm _ hp
        simp [Prem.matches] at hmp
        have hdp := hd _ hp
        rw [hmp] at hdp
        simp [Atom.inst, RelSym.eval, Term.eval, sup, sentOf] at he
        cases as' with
        | nil =>
          simp [nest] at he
          obtain ⟨h1, h2, h3⟩ := he
          simpa [Atom.inst, RelSym.eval, Term.eval, ← h1, ← h2, ← h3] using hdp
        | cons b bs =>
          simp [nest, says] at he
      · -- 次の規則: says(σ 0, σ 1, σ 2) と sup(σ 1) から
        simp [rStep] at ha; subst ha
        have hp1 : Prem.atom ⟨RelSym.const SAYS, [Term.var 0, Term.var 1, Term.var 2]⟩ ∈ rStep.prem := by simp [rStep]
        have hp2 : Prem.atom ⟨RelSym.const SUP, [Term.var 1]⟩ ∈ rStep.prem := by simp [rStep]
        have hm2 := hm _ hp2
        simp [Prem.matches] at hm2
        have ih2 := ih _ hp2
        cases as' with
        | nil => simp [Atom.inst, RelSym.eval, Term.eval, nest, sup, sentOf] at he
        | cons b bs =>
          simp [Atom.inst, RelSym.eval, Term.eval, nest, sup, sentOf, says] at he
          obtain ⟨h0, h1, h2⟩ := he
          exact ih2 bs (by rw [hm2]; simp [Atom.inst, RelSym.eval, Term.eval, sup, sentOf, h1])
  exact key _ hD as rfl

/-- S2a: 導く側の項（c_H）も文の前提（c_S）も持たない安全な規則の集まりは、深さ 1 の入れ子でも、完全性を満たさない。 -/
def NoSkHead (Γ : List Rule) : Prop :=
  ∀ r ∈ Γ, ∀ a ∈ r.head, ∀ t ∈ a.args, ∀ v vs, t ≠ Term.sk v vs

def g0 : Fact := ⟨0, [Ind.el 0, Ind.el 0]⟩
def W0 : Fact → Prop := fun f => f = g0 ∨ f = says 0 g0
def Allowed (x : Ind) : Prop := (∃ k, x = Ind.el k) ∨ x = sentOf g0

theorem allowed_of_der (Γ : List Rule) (hs : ∀ r ∈ Γ, r.Safe) (hn : NoSent Γ) (hh : NoSkHead Γ)
    (f : Fact) (hf : Der Γ W0 f) : ∀ x ∈ f.args, Allowed x := by
  induction hf with
  | base h =>
    intro x hx
    rcases h with rfl | rfl
    · simp [g0] at hx; subst hx; exact Or.inl ⟨0, rfl⟩
    · simp [says, g0, sentOf] at hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inr (by simp [sentOf, g0])
      · exact Or.inl ⟨0, rfl⟩
  | step r hr σ ρ g' hm hd a ha ih =>
    -- 前提に現れる変数の値は、許された個体
    have hvar : ∀ v, (∃ p ∈ r.prem, v ∈ p.vars) → Allowed (σ v) := by
      intro v ⟨p, hp, hv⟩
      obtain ⟨a', hpa⟩ := hn r hr p hp
      subst hpa
      have hmp := hm _ hp
      simp [Prem.matches] at hmp
      simp [Prem.vars] at hv
      obtain ⟨t, ht, hvt⟩ := hv
      have hG : Allowed (t.eval σ ρ) := by
        apply ih _ hp
        rw [hmp]
        simp [Atom.inst]
        exact ⟨t, ht, rfl⟩
      cases t with
      | var w =>
        simp [Term.vars] at hvt; subst hvt
        simpa [Term.eval] using hG
      | const k => simp [Term.vars] at hvt
      | sk tg vs =>
        simp [Term.vars] at hvt
        rcases hG with ⟨k, hk⟩ | hA
        · simp [Term.eval] at hk
        · simp [Term.eval, sentOf, g0] at hA
          obtain ⟨_, hl⟩ := hA
          have : σ v ∈ [Ind.el 0, Ind.el 0] := by
            rw [← hl]; exact List.mem_map.2 ⟨v, hvt, rfl⟩
          simp at this
          rw [this]; exact Or.inl ⟨0, rfl⟩
    intro x hx
    simp [Atom.inst] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    cases t with
    | var w =>
      simp [Term.eval]
      exact hvar w (hs r hr a ha (Term.var w) ht w (by simp [Term.vars]))
    | const k => simp [Term.eval]; exact Or.inl ⟨k, rfl⟩
    | sk tg vs => exact absurd rfl (hh r hr a ha _ ht tg vs)

theorem noSkSent_not_complete (Γ : List Rule) (hs : ∀ r ∈ Γ, r.Safe) (hn : NoSent Γ) (hh : NoSkHead Γ) :
    ¬ SupComplete Γ := by
  intro hC
  have hD : Der Γ W0 (sup (nest [0] ⟨0, [Ind.el 0, Ind.el 0]⟩)) := by
    apply hC W0 [0] 0 (Ind.el 0) (Ind.el 0)
    · intro bs hb hne
      have : bs = [0] := by
        rcases List.suffix_cons_iff.1 hb with h | h
        · exact h
        · exact absurd (List.suffix_nil.1 h) hne
      subst this
      exact Or.inr rfl
    · exact Der.base (Or.inl rfl)
  have h1 := allowed_of_der Γ hs hn hh _ hD (sentOf (nest [0] ⟨0, [Ind.el 0, Ind.el 0]⟩)) (by simp [sup])
  rcases h1 with ⟨k, hk⟩ | hA
  · simp [sentOf, nest, says] at hk
  · simp [sentOf, nest, says, g0, SAYS] at hA

end Expr
