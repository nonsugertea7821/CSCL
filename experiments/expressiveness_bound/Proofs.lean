/- #246 の S1 の証明（`sorry` なし）。定義は Statements.lean と同じ。-/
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

/-- 個体のすべての要素が K を満たす。 -/
inductive Good (K : Nat → Prop) : Ind → Prop
  | el {k : Nat} : K k → Good K (Ind.el k)
  | sk {t : Nat} {xs : List Ind} : (∀ x ∈ xs, Good K x) → Good K (Ind.sk t xs)

theorem Good.inv_sk {K : Nat → Prop} {t : Nat} {xs : List Ind} (h : Good K (Ind.sk t xs)) :
    ∀ x ∈ xs, Good K x := by
  cases h with
  | sk h => exact h

def GoodF (K : Nat → Prop) (g : Fact) : Prop := ∀ x ∈ g.args, Good K x

def Term.consts : Term → List Nat
  | .var _ => []
  | .const k => [k]
  | .sk _ _ => []

def Prem.premLen : Prem → Nat
  | .atom a => a.args.length
  | .sent _ _ => 0

theorem exists_bound {α : Type} (l : List α) (f : α → Nat) : ∃ n, ∀ x ∈ l, f x ≤ n := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a t ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨max n (f a), ?_⟩
    intro x hx
    cases hx with
    | head => exact Nat.le_max_right _ _
    | tail _ h => exact Nat.le_trans (hn x h) (Nat.le_max_left _ _)

/-- 規則の集まりの、すべての前提の引数の数の上限と、すべての定数より大きい番号。 -/
theorem exists_params (Γ : List Rule) :
    ∃ n N : Nat, (∀ r ∈ Γ, ∀ p ∈ r.prem, p.premLen ≤ n) ∧
      (∀ r ∈ Γ, ∀ p ∈ r.prem, ∀ a, p = Prem.atom a → ∀ t ∈ a.args, ∀ k ∈ t.consts, k < N) ∧
      (∀ r ∈ Γ, ∀ a ∈ r.head, ∀ t ∈ a.args, ∀ k ∈ t.consts, k < N) := by
  obtain ⟨n, hn⟩ := exists_bound (Γ.flatMap (·.prem)) Prem.premLen
  let allT : List Term := Γ.flatMap (fun r => (r.prem.flatMap (fun p => match p with
      | .atom a => a.args
      | .sent _ _ => [])) ++ r.head.flatMap (·.args))
  obtain ⟨m, hm⟩ := exists_bound (allT.flatMap Term.consts) (fun k => k)
  refine ⟨n, m + 1, ?_, ?_, ?_⟩
  · intro r hr p hp
    exact hn p (List.mem_flatMap.2 ⟨r, hr, hp⟩)
  · intro r hr p hp a hpa t ht k hk
    subst hpa
    have : k ∈ allT.flatMap Term.consts := by
      refine List.mem_flatMap.2 ⟨t, ?_, hk⟩
      refine List.mem_flatMap.2 ⟨r, hr, ?_⟩
      refine List.mem_append.2 (Or.inl ?_)
      refine List.mem_flatMap.2 ⟨Prem.atom a, hp, ?_⟩
      simpa using ht
    exact Nat.lt_succ_of_le (hm k this)
  · intro r hr a ha t ht k hk
    have : k ∈ allT.flatMap Term.consts := by
      refine List.mem_flatMap.2 ⟨t, ?_, hk⟩
      refine List.mem_flatMap.2 ⟨r, hr, ?_⟩
      refine List.mem_append.2 (Or.inr ?_)
      exact List.mem_flatMap.2 ⟨a, ha, ht⟩
    exact Nat.lt_succ_of_le (hm k this)

/-- S1b -/
theorem sent_expresses : ∃ Γ : List Rule, (∀ r ∈ Γ, r.Safe) ∧ Γ.length = 1 ∧ ExpressesStated Γ := by
  let r : Rule := ⟨[Prem.sent 0 1], [⟨RelSym.const S, [Term.var 0]⟩]⟩
  refine ⟨[r], ?_, rfl, ?_⟩
  · intro r' hr' a ha t ht v hv
    simp at hr'
    subst hr'
    simp [r] at ha
    subst ha
    simp at ht
    subst ht
    simp [Term.vars] at hv
    subst hv
    exact ⟨Prem.sent 0 1, by simp [r], by simp [Prem.vars]⟩
  · intro W f hf
    let σ : Nat → Ind := fun _ => Ind.sk f.rel f.args
    let ρ : Nat → Nat := fun _ => f.rel
    have h := Der.step (Γ := [r]) (W := W) r (by simp) σ ρ (fun _ => f)
      (by intro p hp; simp [r] at hp; subst hp; simp [Prem.matches, σ, ρ])
      (by intro p hp; exact Der.base hf) ⟨RelSym.const S, [Term.var 0]⟩ (by simp [r])
    simpa [Atom.inst, RelSym.eval, Term.eval, stated, σ] using h

/-- 導出した文は、f でなければ、K の個体だけを含む。 -/
theorem good_of_der (Γ : List Rule) (hs : ∀ r ∈ Γ, r.Safe) (hn : NoSent Γ)
    (n N : Nat)
    (hlen : ∀ r ∈ Γ, ∀ p ∈ r.prem, p.premLen ≤ n)
    (hcp : ∀ r ∈ Γ, ∀ p ∈ r.prem, ∀ a, p = Prem.atom a → ∀ t ∈ a.args, ∀ k ∈ t.consts, k < N)
    (hch : ∀ r ∈ Γ, ∀ a ∈ r.head, ∀ t ∈ a.args, ∀ k ∈ t.consts, k < N)
    (f : Fact) (hf : f.args.length = n + 2) (g : Fact)
    (hg : Der Γ (fun x => x = f) g) : g = f ∨ GoodF (fun k => k < N) g := by
  induction hg with
  | base h => exact Or.inl h
  | step r hr σ ρ g' hm hd a ha ih =>
    right
    -- 前提の文は、f でない（引数の数が違う）ので、K の個体だけを含む
    have hgood : ∀ p ∈ r.prem, ∀ a', p = Prem.atom a' → GoodF (fun k => k < N) (g' p) := by
      intro p hp a' hpa
      rcases ih p hp with h | h
      · exfalso
        have hmp := hm p hp
        subst hpa
        simp [Prem.matches] at hmp
        have hl := hlen r hr (Prem.atom a') hp
        simp [Prem.premLen] at hl
        rw [h] at hmp
        have := congrArg (fun x => x.args.length) hmp
        simp [Atom.inst, hf] at this
        omega
      · exact h
    -- 前提に現れる変数は、K の個体
    have hvar : ∀ v, (∃ p ∈ r.prem, v ∈ p.vars) → Good (fun k => k < N) (σ v) := by
      intro v ⟨p, hp, hv⟩
      obtain ⟨a', hpa⟩ := hn r hr p hp
      subst hpa
      have hG := hgood _ hp a' rfl
      have hmp := hm _ hp
      simp [Prem.matches] at hmp
      simp [Prem.vars] at hv
      obtain ⟨t, ht, hvt⟩ := hv
      have hGt : Good (fun k => k < N) (t.eval σ ρ) := by
        apply hG
        rw [hmp]
        simp [Atom.inst]
        exact ⟨t, ht, rfl⟩
      cases t with
      | var w =>
        simp [Term.vars] at hvt
        subst hvt
        simpa [Term.eval] using hGt
      | const k => simp [Term.vars] at hvt
      | sk tg vs =>
        simp [Term.vars] at hvt
        simp [Term.eval] at hGt
        have := hGt.inv_sk
        exact this _ (List.mem_map.2 ⟨v, hvt, rfl⟩)
    intro x hx
    simp [Atom.inst] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    cases t with
    | var w =>
      simp [Term.eval]
      exact hvar w (hs r hr a ha (Term.var w) ht w (by simp [Term.vars]))
    | const k =>
      simp [Term.eval]
      exact Good.el (hch r hr a ha (Term.const k) ht k (by simp [Term.consts]))
    | sk tg vs =>
      simp [Term.eval]
      refine Good.sk ?_
      intro y hy
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hy
      exact hvar v (hs r hr a ha (Term.sk tg vs) ht v hv)

/-- S1a -/
theorem noSent_not_expresses (Γ : List Rule) (hs : ∀ r ∈ Γ, r.Safe) (hn : NoSent Γ) :
    ¬ ExpressesStated Γ := by
  intro hE
  obtain ⟨n, N, hlen, hcp, hch⟩ := exists_params Γ
  let f : Fact := ⟨0, List.replicate (n + 2) (Ind.el N)⟩
  have hf : f.args.length = n + 2 := by simp [f]
  have hD : Der Γ (fun x => x = f) (stated f) := hE _ f rfl
  rcases good_of_der Γ hs hn n N hlen hcp hch f hf _ hD with h | h
  · have := congrArg (fun x => x.args.length) h
    simp [stated, hf] at this
  · have h1 := h (Ind.sk f.rel f.args) (by simp [stated])
    have h2 := h1.inv_sk (Ind.el N) (by simp [f])
    cases h2 with
    | el h => exact Nat.lt_irrefl _ h

end Expr
