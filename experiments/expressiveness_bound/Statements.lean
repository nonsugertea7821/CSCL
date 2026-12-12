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

/-- S1a: 文の前提を持たない安全な規則の集まりは、S1 を言えない。 -/
theorem noSent_not_expresses (Γ : List Rule) (hs : ∀ r ∈ Γ, r.Safe) (hn : NoSent Γ) :
    ¬ ExpressesStated Γ := by sorry

/-- S1b: 文の前提 1 つの規則 1 本で、S1 を言える。 -/
theorem sent_expresses : ∃ Γ : List Rule, (∀ r ∈ Γ, r.Safe) ∧ Γ.length = 1 ∧ ExpressesStated Γ := by sorry

end Expr
