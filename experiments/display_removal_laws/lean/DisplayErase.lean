/-! 表示語の関係 d を読まない法則の集まりでは、d の文があってもなくても、d 以外の導出結果と違反が同じ（#16 の P8）。
  世界 = 文の述語 Fact → Prop。法則 = 前提（肯定・否定の原子）、頭、求める文。評価 = 前提を満たす束縛で頭を足す。 -/
namespace DisplayErase

structure Fact where
  rel : Nat
  args : List Nat

inductive Term | var (i : Nat) | const (c : Nat)

structure Atom where
  rel : Nat
  args : List Term

structure Lit where
  pos : Bool
  atom : Atom

structure Rule where
  body : List Lit
  head : List Atom      -- derive
  req : List Atom       -- require

abbrev World := Fact → Prop
abbrev Env := Nat → Nat

def Term.eval (σ : Env) : Term → Nat
  | .var i => σ i
  | .const c => c

def Atom.inst (σ : Env) (a : Atom) : Fact := ⟨a.rel, a.args.map (Term.eval σ)⟩

def Lit.holds (W : World) (σ : Env) (l : Lit) : Prop :=
  if l.pos then W (l.atom.inst σ) else ¬ W (l.atom.inst σ)

def Rule.matches (W : World) (σ : Env) (r : Rule) : Prop := ∀ l ∈ r.body, l.holds W σ

/-- 1 回の導出: 前提を満たす束縛の頭を足す。 -/
def step (R : List Rule) (W : World) : World :=
  fun f => W f ∨ ∃ r ∈ R, ∃ σ, r.matches W σ ∧ ∃ a ∈ r.head, a.inst σ = f

/-- 違反: 前提を満たす束縛で、求める文のどれかが成り立たない。 -/
def Violates (R : List Rule) (W : World) (r : Rule) (σ : Env) : Prop :=
  r ∈ R ∧ r.matches W σ ∧ ∃ a ∈ r.req, ¬ W (a.inst σ)

def Rule.mentions (d : Nat) (r : Rule) : Prop :=
  (∃ l ∈ r.body, l.atom.rel = d) ∨ (∃ a ∈ r.head, a.rel = d) ∨ (∃ a ∈ r.req, a.rel = d)

/-- 2 つの世界は、d 以外の関係の文で同じ。 -/
def AgreeOff (d : Nat) (W₁ W₂ : World) : Prop := ∀ f : Fact, f.rel ≠ d → (W₁ f ↔ W₂ f)

theorem inst_rel (σ : Env) (a : Atom) : (a.inst σ).rel = a.rel := rfl

theorem lit_holds_iff {d : Nat} {W₁ W₂ : World} (h : AgreeOff d W₁ W₂) (σ : Env) (l : Lit)
    (hl : l.atom.rel ≠ d) : l.holds W₁ σ ↔ l.holds W₂ σ := by
  have := h (l.atom.inst σ) hl
  unfold Lit.holds
  by_cases hp : l.pos <;> simp [hp, this]

/-- d を読まない規則では、前提の満たし方が、d 以外で一致する世界で同じ。 -/
theorem matches_iff {d : Nat} {W₁ W₂ : World} (h : AgreeOff d W₁ W₂) (σ : Env) (r : Rule)
    (hr : ¬ r.mentions d) : r.matches W₁ σ ↔ r.matches W₂ σ := by
  constructor
  · intro hm l hl
    have hne : l.atom.rel ≠ d := fun e => hr (Or.inl ⟨l, hl, e⟩)
    exact (lit_holds_iff h σ l hne).1 (hm l hl)
  · intro hm l hl
    have hne : l.atom.rel ≠ d := fun e => hr (Or.inl ⟨l, hl, e⟩)
    exact (lit_holds_iff h σ l hne).2 (hm l hl)

/-- (1) 1 回の導出は、d 以外の関係の文の一致を保つ。 -/
theorem step_agree {d : Nat} (R : List Rule) (hR : ∀ r ∈ R, ¬ r.mentions d) {W₁ W₂ : World}
    (h : AgreeOff d W₁ W₂) : AgreeOff d (step R W₁) (step R W₂) := by
  intro f hf
  constructor
  · rintro (h1 | ⟨r, hr, σ, hm, a, ha, rfl⟩)
    · exact Or.inl ((h f hf).1 h1)
    · exact Or.inr ⟨r, hr, σ, (matches_iff h σ r (hR r hr)).1 hm, a, ha, rfl⟩
  · rintro (h2 | ⟨r, hr, σ, hm, a, ha, rfl⟩)
    · exact Or.inl ((h f hf).2 h2)
    · exact Or.inr ⟨r, hr, σ, (matches_iff h σ r (hR r hr)).2 hm, a, ha, rfl⟩

/-- n 回の導出。 -/
def iter (R : List Rule) : Nat → World → World
  | 0, W => W
  | n + 1, W => iter R n (step R W)

/-- (2) n 回の導出でも、d 以外の関係の文は一致する。 -/
theorem iter_agree {d : Nat} (R : List Rule) (hR : ∀ r ∈ R, ¬ r.mentions d) {W₁ W₂ : World}
    (h : AgreeOff d W₁ W₂) : ∀ n : Nat, AgreeOff d (iter R n W₁) (iter R n W₂) := by
  intro n
  induction n generalizing W₁ W₂ with
  | zero => exact h
  | succ n ih => exact ih (step_agree R hR h)

/-- (3) 違反の集まりも同じ。 -/
theorem violates_iff {d : Nat} (R : List Rule) (hR : ∀ r ∈ R, ¬ r.mentions d) {W₁ W₂ : World}
    (h : AgreeOff d W₁ W₂) (r : Rule) (σ : Env) :
    Violates R W₁ r σ ↔ Violates R W₂ r σ := by
  constructor
  · rintro ⟨hrR, hm, a, ha, hn⟩
    have hrd := hR r hrR
    have hne : a.rel ≠ d := fun e => hrd (Or.inr (Or.inr ⟨a, ha, e⟩))
    exact ⟨hrR, (matches_iff h σ r hrd).1 hm, a, ha, fun h2 => hn ((h _ hne).2 h2)⟩
  · rintro ⟨hrR, hm, a, ha, hn⟩
    have hrd := hR r hrR
    have hne : a.rel ≠ d := fun e => hrd (Or.inr (Or.inr ⟨a, ha, e⟩))
    exact ⟨hrR, (matches_iff h σ r hrd).2 hm, a, ha, fun h1 => hn ((h _ hne).1 h1)⟩

/-- d の文を除いた世界は、元の世界と d 以外で一致する。 -/
theorem erase_agree (d : Nat) (W : World) : AgreeOff d W (fun f => W f ∧ f.rel ≠ d) := by
  intro f hf; constructor
  · intro h; exact ⟨h, hf⟩
  · intro h; exact h.1

/-- 一般化: d を読む規則は、頭が空（求める文だけ）なら、導出に影響しない。ライブラリで d を読む法則 unique_in_domain は、頭を持たない。 -/
theorem step_agree_headless {d : Nat} (R : List Rule) (hR : ∀ r ∈ R, ¬ r.mentions d ∨ r.head = []) {W₁ W₂ : World}
    (h : AgreeOff d W₁ W₂) : AgreeOff d (step R W₁) (step R W₂) := by
  intro f hf
  constructor
  · rintro (h1 | ⟨r, hr, σ, hm, a, ha, rfl⟩)
    · exact Or.inl ((h f hf).1 h1)
    · rcases hR r hr with hn | he
      · exact Or.inr ⟨r, hr, σ, (matches_iff h σ r hn).1 hm, a, ha, rfl⟩
      · simp [he] at ha
  · rintro (h2 | ⟨r, hr, σ, hm, a, ha, rfl⟩)
    · exact Or.inl ((h f hf).2 h2)
    · rcases hR r hr with hn | he
      · exact Or.inr ⟨r, hr, σ, (matches_iff h σ r hn).2 hm, a, ha, rfl⟩
      · simp [he] at ha

/-- 仮定の必要性: d を読む規則があると、導出の結果は d 以外でも変わる（反例）。 -/
theorem reading_rule_differs :
    ∃ (R : List Rule) (W₁ W₂ : World), AgreeOff 0 W₁ W₂ ∧ ¬ AgreeOff 0 (step R W₁) (step R W₂) := by
  let r : Rule := ⟨[⟨true, ⟨0, [Term.const 5]⟩⟩], [⟨1, [Term.const 5]⟩], []⟩
  refine ⟨[r], fun f => f.rel = 0 ∧ f.args = [5], fun _ => False, ?_, ?_⟩
  · intro f hf
    constructor
    · rintro ⟨h0, _⟩; exact absurd h0 hf
    · intro h; exact h.elim
  · intro hag
    have h1 : (step [r] (fun f => f.rel = 0 ∧ f.args = [5])) ⟨1, [5]⟩ := by
      refine Or.inr ⟨r, by simp, fun _ => 0, ?_, ⟨1, [Term.const 5]⟩, by simp [r], rfl⟩
      intro l hl
      simp [r] at hl
      subst hl
      simp [Lit.holds, Atom.inst, Term.eval]
    have h2 := (hag ⟨1, [5]⟩ (by decide)).1 h1
    rcases h2 with h2 | ⟨r', hr', σ, hm, a, ha, he⟩
    · exact h2
    · exfalso
      simp at hr'; subst hr'
      have := hm ⟨true, ⟨0, [Term.const 5]⟩⟩ (by simp [r])
      simp [Lit.holds, Atom.inst, Term.eval] at this

#print axioms step_agree
#print axioms step_agree_headless
#print axioms iter_agree
#print axioms violates_iff
#print axioms erase_agree

end DisplayErase
