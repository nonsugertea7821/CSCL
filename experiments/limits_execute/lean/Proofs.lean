/- #230・#231 の実行の証明（`Statements.lean` の命題に証明を付けた。`sorry` なし）。
   包含・合成・層を付けた否定を、1 つの閉包 `ClS` に入れる。
   層 `lvl : Nat → Nat` は、関係の番号に付ける数。各規則は、前提の関係の層が、導く文の関係の層以下（否定の前提は、真に小さい）のときだけ働く。
   `ClS L`: 否定の前提を、世界 L で判定する閉包（L は引数なので、帰納的な定義は正の位置だけに ClS を持つ）。
   完全モデル `W`: `W f ↔ ClS W f`（否定の前提を、W 自身で判定したときに、W が閉じている）。 -/
namespace Mix

inductive Obj
  | ind (n : Nat) | rel (n : Nat) | pos (n : Nat) | law (n : Nat)
  | fact (r : Nat) (x y : Obj)
  deriving DecidableEq

abbrev World := Obj → Prop

def preRel : Nat := 0
def headRel : Nat := 1
def inclRel : Nat := 2
def compRel : Nat := 3

/-- 事実の関係の層。事実でない個体は 0。 -/
def lvlF (lvl : Nat → Nat) : Obj → Nat
  | .fact r _ _ => lvl r
  | _ => 0

/-- `P r s`: 否定の規則 `s(x,y) ← ¬r(x,y)` が宣言された組。`bs`: 基礎の事実。 -/
inductive ClS (lvl : Nat → Nat) (P : Nat → Nat → Prop) (base : World) (L : World) : World
  | base f : base f → ClS lvl P base L f
  | decl n r s : lvl preRel ≤ lvl inclRel → lvl headRel ≤ lvl inclRel →
      ClS lvl P base L (.fact preRel (.law n) (.rel r)) → ClS lvl P base L (.fact headRel (.law n) (.rel s)) →
      ClS lvl P base L (.fact inclRel (.rel r) (.rel s))
  | incl r s x y : lvl inclRel ≤ lvl s → lvl r ≤ lvl s →
      ClS lvl P base L (.fact inclRel (.rel r) (.rel s)) → ClS lvl P base L (.fact r x y) →
      ClS lvl P base L (.fact s x y)
  | comp r s t x z y : lvl compRel ≤ lvl t → lvl r ≤ lvl t → lvl s ≤ lvl t →
      ClS lvl P base L (.fact compRel (.rel r) (.fact compRel (.rel s) (.rel t))) →
      ClS lvl P base L (.fact r x z) → ClS lvl P base L (.fact s z y) →
      ClS lvl P base L (.fact t x y)
  | neg r s x y : lvl r < lvl s → P r s → ¬ L (.fact r x y) → ClS lvl P base L (.fact s x y)

/-- 完全モデル。 -/
def Model (lvl : Nat → Nat) (P : Nat → Nat → Prop) (base : World) (W : World) : Prop :=
  ∀ f, W f ↔ ClS lvl P base W f


inductive Clo2 (base : World) : World
  | base f : base f → Clo2 base f
  | decl n r s : Clo2 base (.fact preRel (.law n) (.rel r)) → Clo2 base (.fact headRel (.law n) (.rel s)) → Clo2 base (.fact inclRel (.rel r) (.rel s))
  | incl r s x y : Clo2 base (.fact inclRel (.rel r) (.rel s)) → Clo2 base (.fact r x y) → Clo2 base (.fact s x y)
  | comp r s t x z y : Clo2 base (.fact compRel (.rel r) (.fact compRel (.rel s) (.rel t))) → Clo2 base (.fact r x z) → Clo2 base (.fact s z y) → Clo2 base (.fact t x y)

def Closed (lvl : Nat → Nat) (P : Nat → Nat → Prop) (base W L : World) : Prop :=
  (∀ f, base f → W f) ∧
  (∀ n r s, lvl preRel ≤ lvl inclRel → lvl headRel ≤ lvl inclRel → W (.fact preRel (.law n) (.rel r)) → W (.fact headRel (.law n) (.rel s)) → W (.fact inclRel (.rel r) (.rel s))) ∧
  (∀ r s x y, lvl inclRel ≤ lvl s → lvl r ≤ lvl s → W (.fact inclRel (.rel r) (.rel s)) → W (.fact r x y) → W (.fact s x y)) ∧
  (∀ r s t x z y, lvl compRel ≤ lvl t → lvl r ≤ lvl t → lvl s ≤ lvl t → W (.fact compRel (.rel r) (.fact compRel (.rel s) (.rel t))) → W (.fact r x z) → W (.fact s z y) → W (.fact t x y)) ∧
  (∀ r s x y, lvl r < lvl s → P r s → ¬ L (.fact r x y) → W (.fact s x y))


/-- 補題: 否定の前提を判定する世界を、層が n 未満の文で同じ世界に替えても、層が n 以下の文の導出は保たれる。 -/
theorem congr (lvl : Nat → Nat) (P : Nat → Nat → Prop) (base : World) (n : Nat) (L L' : World)
    (hL : ∀ g, lvlF lvl g < n → (L g ↔ L' g)) :
    ∀ f, ClS lvl P base L f → lvlF lvl f ≤ n → ClS lvl P base L' f := by
  intro f h
  induction h with
  | base f hf => intro _; exact ClS.base f hf
  | decl m r s h1 h2 d1 d2 ih1 ih2 =>
    intro hn
    simp only [lvlF] at hn ih1 ih2
    exact ClS.decl m r s h1 h2 (ih1 (by omega)) (ih2 (by omega))
  | incl r s x y h1 h2 d1 d2 ih1 ih2 =>
    intro hn
    simp only [lvlF] at hn ih1 ih2
    exact ClS.incl r s x y h1 h2 (ih1 (by omega)) (ih2 (by omega))
  | comp r s t x z y h1 h2 h3 d1 d2 d3 ih1 ih2 ih3 =>
    intro hn
    simp only [lvlF] at hn ih1 ih2 ih3
    exact ClS.comp r s t x z y h1 h2 h3 (ih1 (by omega)) (ih2 (by omega)) (ih3 (by omega))
  | neg r s x y hlt hP hnot =>
    intro hn
    simp only [lvlF] at hn
    refine ClS.neg r s x y hlt hP ?_
    intro hL'
    exact hnot ((hL (.fact r x y) (by simp only [lvlF]; omega)).2 hL')

theorem model_unique (lvl : Nat → Nat) (P : Nat → Nat → Prop) (base : World) (W W' : World)
    (h : Model lvl P base W) (h' : Model lvl P base W') : ∀ f, W f ↔ W' f := by
  have key : ∀ n, ∀ f, lvlF lvl f ≤ n → (W f ↔ W' f) := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro f hf
      have hL : ∀ g, lvlF lvl g < n → (W g ↔ W' g) := fun g hg => ih (lvlF lvl g) hg g (Nat.le_refl _)
      constructor
      · intro hw
        exact (h' f).2 (congr lvl P base n W W' hL f ((h f).1 hw) hf)
      · intro hw
        exact (h f).2 (congr lvl P base n W' W (fun g hg => (hL g hg).symm) f ((h' f).1 hw) hf)
  intro f
  exact key (lvlF lvl f) f (Nat.le_refl _)

def Mk (lvl : Nat → Nat) (P : Nat → Nat → Prop) (base : World) (n : Nat) : World :=
  ClS lvl P base (fun g => ∃ h : lvlF lvl g < n, Mk lvl P base (lvlF lvl g) g)
termination_by n
decreasing_by exact h

theorem model_exists (lvl : Nat → Nat) (P : Nat → Nat → Prop) (base : World) :
    ∃ W, Model lvl P base W := by
  refine ⟨fun f => Mk lvl P base (lvlF lvl f) f, ?_⟩
  intro f
  have hu : Mk lvl P base (lvlF lvl f) f = ClS lvl P base (fun g => ∃ h : lvlF lvl g < lvlF lvl f, Mk lvl P base (lvlF lvl g) g) f := by
    rw [Mk]
  show Mk lvl P base (lvlF lvl f) f ↔ _
  rw [hu]
  have hL : ∀ g, lvlF lvl g < lvlF lvl f →
      ((∃ h : lvlF lvl g < lvlF lvl f, Mk lvl P base (lvlF lvl g) g) ↔ Mk lvl P base (lvlF lvl g) g) :=
    fun g hg => ⟨fun ⟨_, hh⟩ => hh, fun hh => ⟨hg, hh⟩⟩
  constructor
  · intro hd
    exact congr lvl P base (lvlF lvl f) _ _ hL f hd (Nat.le_refl _)
  · intro hd
    exact congr lvl P base (lvlF lvl f) _ _ (fun g hg => (hL g hg).symm) f hd (Nat.le_refl _)

theorem conservative (base L : World) (c : Nat) (P : Nat → Nat → Prop) (hP : ∀ r s, ¬ P r s) :
    ∀ f, ClS (fun _ => c) P base L f ↔ Clo2 base f := by
  intro f
  constructor
  · intro h
    induction h with
    | base f hf => exact Clo2.base f hf
    | decl n r s _ _ _ _ ih1 ih2 => exact Clo2.decl n r s ih1 ih2
    | incl r s x y _ _ _ _ ih1 ih2 => exact Clo2.incl r s x y ih1 ih2
    | comp r s t x z y _ _ _ _ _ _ ih1 ih2 ih3 => exact Clo2.comp r s t x z y ih1 ih2 ih3
    | neg r s x y _ hp _ => exact absurd hp (hP r s)
  · intro h
    induction h with
    | base f hf => exact ClS.base f hf
    | decl n r s _ _ ih1 ih2 => exact ClS.decl n r s (Nat.le_refl _) (Nat.le_refl _) ih1 ih2
    | incl r s x y _ _ ih1 ih2 => exact ClS.incl r s x y (Nat.le_refl _) (Nat.le_refl _) ih1 ih2
    | comp r s t x z y _ _ _ ih1 ih2 ih3 => exact ClS.comp r s t x z y (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) ih1 ih2 ih3

theorem closedS (lvl : Nat → Nat) (P : Nat → Nat → Prop) (base L : World) : Closed lvl P base (ClS lvl P base L) L :=
  ⟨fun f hf => ClS.base f hf,
   fun n r s h1 h2 d1 d2 => ClS.decl n r s h1 h2 d1 d2,
   fun r s x y h1 h2 d1 d2 => ClS.incl r s x y h1 h2 d1 d2,
   fun r s t x z y h1 h2 h3 d1 d2 d3 => ClS.comp r s t x z y h1 h2 h3 d1 d2 d3,
   fun r s x y h1 h2 h3 => ClS.neg r s x y h1 h2 h3⟩

theorem leastS (lvl : Nat → Nat) (P : Nat → Nat → Prop) (base L W : World) (h : Closed lvl P base W L) : ∀ f, ClS lvl P base L f → W f := by
  intro f hf
  induction hf with
  | base f hf => exact h.1 f hf
  | decl n r s h1 h2 _ _ ih1 ih2 => exact h.2.1 n r s h1 h2 ih1 ih2
  | incl r s x y h1 h2 _ _ ih1 ih2 => exact h.2.2.1 r s x y h1 h2 ih1 ih2
  | comp r s t x z y h1 h2 h3 _ _ _ ih1 ih2 ih3 => exact h.2.2.2.1 r s t x z y h1 h2 h3 ih1 ih2 ih3
  | neg r s x y h1 h2 h3 => exact h.2.2.2.2 r s x y h1 h2 h3

/-- 3 つの規則が 1 つの世界で一緒に働く具体例: 層 0 の合成と包含、層 1 の否定。
    宣言 `comp(10, 11, 12)`、事実 `10(a,b)`・`11(b,c)` から `12(a,c)`（合成）。
    宣言 `incl(12, 13)`（`include(12,13)`）から `13(a,c)`（包含）。
    否定 `P 20 21`（層 20 = 0、層 21 = 1）: `21(a,c) ← ¬20(a,c)`。`20(a,c)` は導かれないので `21(a,c)` が導かれる。
    `P 13 21` なら `13(a,c)` が導かれるので `21(a,c)` は導かれない。 -/
def lvlEx : Nat → Nat := fun r => if r = 21 then 1 else 0
def baseEx : World := fun f =>
  f = .fact compRel (.rel 10) (.fact compRel (.rel 11) (.rel 12)) ∨ f = .fact 10 (.ind 0) (.ind 1) ∨ f = .fact 11 (.ind 1) (.ind 2)
  ∨ f = .fact inclRel (.rel 12) (.rel 13)
def PEx1 : Nat → Nat → Prop := fun r s => r = 20 ∧ s = 21
def PEx2 : Nat → Nat → Prop := fun r s => r = 13 ∧ s = 21

theorem ex_clo_comp (P : Nat → Nat → Prop) (L : World) :
    ClS lvlEx P baseEx L (.fact 12 (.ind 0) (.ind 2)) := by
  refine ClS.comp 10 11 12 (.ind 0) (.ind 1) (.ind 2) (by simp [lvlEx, compRel]) (by simp [lvlEx]) (by simp [lvlEx]) ?_ ?_ ?_
  · exact ClS.base _ (Or.inl rfl)
  · exact ClS.base _ (Or.inr (Or.inl rfl))
  · exact ClS.base _ (Or.inr (Or.inr (Or.inl rfl)))

theorem ex_clo_incl (P : Nat → Nat → Prop) (L : World) :
    ClS lvlEx P baseEx L (.fact 13 (.ind 0) (.ind 2)) := by
  refine ClS.incl 12 13 (.ind 0) (.ind 2) (by simp [lvlEx, inclRel]) (by simp [lvlEx]) ?_ (ex_clo_comp P L)
  exact ClS.base _ (Or.inr (Or.inr (Or.inr rfl)))

theorem ex_comp (W : World) (h : Model lvlEx PEx1 baseEx W) : W (.fact 12 (.ind 0) (.ind 2)) :=
  (h _).2 (ex_clo_comp _ _)

theorem ex_incl (W : World) (h : Model lvlEx PEx1 baseEx W) : W (.fact 13 (.ind 0) (.ind 2)) :=
  (h _).2 (ex_clo_incl _ _)

/-- PEx1 の閉包が導く文は、基礎の文と、関係 12・13・21 の文だけ。 -/
def Good (f : Obj) : Prop :=
  baseEx f ∨ ∃ x y, f = .fact 12 x y ∨ f = .fact 13 x y ∨ f = .fact 21 x y

theorem good_all (L : World) : ∀ f, ClS lvlEx PEx1 baseEx L f → Good f := by
  intro f h
  induction h with
  | base f hf => exact Or.inl hf
  | decl n r s _ _ _ _ ih1 _ =>
    exfalso
    rcases ih1 with hb | ⟨x, y, hb⟩
    · rcases hb with hb | hb | hb | hb <;> simp [preRel, compRel, inclRel] at hb
    · rcases hb with hb | hb | hb <;> simp [preRel] at hb
  | incl r s x y _ _ _ _ ih1 _ =>
    rcases ih1 with hb | ⟨a, b, hb⟩
    · rcases hb with hb | hb | hb | hb <;> simp [compRel, inclRel] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact Or.inr ⟨x, y, Or.inr (Or.inl rfl)⟩
    · rcases hb with hb | hb | hb <;> simp [inclRel] at hb
  | comp r s t x z y _ _ _ _ _ _ ih1 _ _ =>
    rcases ih1 with hb | ⟨a, b, hb⟩
    · rcases hb with hb | hb | hb | hb <;> simp [compRel, inclRel] at hb
      obtain ⟨rfl, rfl, rfl⟩ := hb
      exact Or.inr ⟨x, y, Or.inl rfl⟩
    · rcases hb with hb | hb | hb <;> simp [compRel] at hb
  | neg r s x y _ hp _ =>
    obtain ⟨rfl, rfl⟩ := hp
    exact Or.inr ⟨x, y, Or.inr (Or.inr rfl)⟩

theorem ex_neg1 (W : World) (h : Model lvlEx PEx1 baseEx W) : W (.fact 21 (.ind 0) (.ind 2)) := by
  refine (h _).2 (ClS.neg 20 21 (.ind 0) (.ind 2) (by simp [lvlEx]) ⟨rfl, rfl⟩ ?_)
  intro hw
  have hg := good_all W _ ((h _).1 hw)
  rcases hg with hb | ⟨x, y, hb | hb | hb⟩
  · rcases hb with hb | hb | hb | hb <;> simp [compRel, inclRel] at hb
  all_goals simp at hb

/-- PEx2 の閉包が導く文: 基礎の文、関係 12・13 の文、否定の前提が偽の関係 21 の文だけ。 -/
def Good2 (L : World) (f : Obj) : Prop :=
  baseEx f ∨ ∃ x y, f = .fact 12 x y ∨ f = .fact 13 x y ∨ (f = .fact 21 x y ∧ ¬ L (.fact 13 x y))

theorem good2_all (L : World) : ∀ f, ClS lvlEx PEx2 baseEx L f → Good2 L f := by
  intro f h
  induction h with
  | base f hf => exact Or.inl hf
  | decl n r s _ _ _ _ ih1 _ =>
    exfalso
    rcases ih1 with hb | ⟨x, y, hb⟩
    · rcases hb with hb | hb | hb | hb <;> simp [preRel, compRel, inclRel] at hb
    · rcases hb with hb | hb | ⟨hb, _⟩ <;> simp [preRel] at hb
  | incl r s x y _ _ _ _ ih1 _ =>
    rcases ih1 with hb | ⟨a, b, hb⟩
    · rcases hb with hb | hb | hb | hb <;> simp [compRel, inclRel] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact Or.inr ⟨x, y, Or.inr (Or.inl rfl)⟩
    · rcases hb with hb | hb | ⟨hb, _⟩ <;> simp [inclRel] at hb
  | comp r s t x z y _ _ _ _ _ _ ih1 _ _ =>
    rcases ih1 with hb | ⟨a, b, hb⟩
    · rcases hb with hb | hb | hb | hb <;> simp [compRel, inclRel] at hb
      obtain ⟨rfl, rfl, rfl⟩ := hb
      exact Or.inr ⟨x, y, Or.inl rfl⟩
    · rcases hb with hb | hb | ⟨hb, _⟩ <;> simp [compRel] at hb
  | neg r s x y _ hp hn =>
    obtain ⟨rfl, rfl⟩ := hp
    exact Or.inr ⟨x, y, Or.inr (Or.inr ⟨rfl, hn⟩)⟩

theorem ex_neg2 (W : World) (h : Model lvlEx PEx2 baseEx W) : ¬ W (.fact 21 (.ind 0) (.ind 2)) := by
  intro hw
  have h13 : W (.fact 13 (.ind 0) (.ind 2)) := (h _).2 (ex_clo_incl _ _)
  rcases good2_all W _ ((h _).1 hw) with hb | ⟨x, y, hb | hb | ⟨hb, hn⟩⟩
  · rcases hb with hb | hb | hb | hb <;> simp [compRel, inclRel] at hb
  · simp at hb
  · simp at hb
  · simp only [Obj.fact.injEq, true_and] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact hn h13

end Mix

#print axioms Mix.model_exists
#print axioms Mix.model_unique
#print axioms Mix.conservative
#print axioms Mix.leastS
#print axioms Mix.ex_neg1
#print axioms Mix.ex_neg2
