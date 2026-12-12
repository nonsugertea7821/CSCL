/- #230・#231（証明。命題は事前登録のまま）。定義は `Statements.lean` と同じものを写した。 -/
namespace AllThree

inductive Obj
  | ind (n : Nat) | rel (n : Nat) | pos (n : Nat) | law (n : Nat)
  | fact (r : Nat) (x y : Obj)
  deriving DecidableEq

abbrev World := Obj → Prop

def preRel : Nat := 0
def headRel : Nat := 1
def inclRel : Nat := 2

/-- 案 A（関係の個体を変数にした全称法則）・案 B（事実の個体）・案 C（法則の構造の事実から宣言を導く法則）を、1 つの世界の上で当てはめる閉包。 -/
inductive Clo (base : World) : World
  | base f : base f → Clo base f
  | decl n r s : Clo base (.fact preRel (.law n) (.rel r)) → Clo base (.fact headRel (.law n) (.rel s)) → Clo base (.fact inclRel (.rel r) (.rel s))
  | incl r s x y : Clo base (.fact inclRel (.rel r) (.rel s)) → Clo base (.fact r x y) → Clo base (.fact s x y)

end AllThree
open AllThree

namespace AllThree2
def compRel : Nat := 3

/-- #230: 合成の型を足した体系。宣言 `compRel(rel r, compRel(rel s, rel t))`（入れ子の事実の個体）と、`r(x,z) ∧ s(z,y) → t(x,y)`。 -/
inductive Clo2 (base : World) : World
  | base f : base f → Clo2 base f
  | decl n r s : Clo2 base (.fact preRel (.law n) (.rel r)) → Clo2 base (.fact headRel (.law n) (.rel s)) → Clo2 base (.fact inclRel (.rel r) (.rel s))
  | incl r s x y : Clo2 base (.fact inclRel (.rel r) (.rel s)) → Clo2 base (.fact r x y) → Clo2 base (.fact s x y)
  | comp r s t x z y : Clo2 base (.fact compRel (.rel r) (.fact compRel (.rel s) (.rel t))) → Clo2 base (.fact r x z) → Clo2 base (.fact s z y) → Clo2 base (.fact t x y)

def Closed2 (base W : World) : Prop :=
  (∀ f, base f → W f) ∧
  (∀ n r s, W (.fact preRel (.law n) (.rel r)) → W (.fact headRel (.law n) (.rel s)) → W (.fact inclRel (.rel r) (.rel s))) ∧
  (∀ r s x y, W (.fact inclRel (.rel r) (.rel s)) → W (.fact r x y) → W (.fact s x y)) ∧
  (∀ r s t x z y, W (.fact compRel (.rel r) (.fact compRel (.rel s) (.rel t))) → W (.fact r x z) → W (.fact s z y) → W (.fact t x y))

theorem closed2 (base : World) : Closed2 base (Clo2 base) :=
  ⟨fun f h => Clo2.base f h, fun n r s h1 h2 => Clo2.decl n r s h1 h2, fun r s x y h1 h2 => Clo2.incl r s x y h1 h2,
   fun r s t x z y h1 h2 h3 => Clo2.comp r s t x z y h1 h2 h3⟩
theorem least2 (base W : World) (h : Closed2 base W) : ∀ f, Clo2 base f → W f := by
  intro f hf
  induction hf with
  | base f hb => exact h.1 f hb
  | decl n r s _ _ ih1 ih2 => exact h.2.1 n r s ih1 ih2
  | incl r s x y _ _ ih1 ih2 => exact h.2.2.1 r s x y ih1 ih2
  | comp r s t x z y _ _ _ ih1 ih2 ih3 => exact h.2.2.2 r s t x z y ih1 ih2 ih3
theorem conservative (base : World) : ∀ f, Clo base f → Clo2 base f := by
  intro f hf
  induction hf with
  | base f hb => exact Clo2.base f hb
  | decl n r s _ _ ih1 ih2 => exact Clo2.decl n r s ih1 ih2
  | incl r s x y _ _ ih1 ih2 => exact Clo2.incl r s x y ih1 ih2
/-- 合成の具体例: 宣言 `comp(10, 11, 12)`、事実 `10(a,b)`・`11(b,c)` から `12(a,c)`。 -/
def base3 : World := fun f =>
  f = .fact compRel (.rel 10) (.fact compRel (.rel 11) (.rel 12)) ∨ f = .fact 10 (.ind 0) (.ind 1) ∨ f = .fact 11 (.ind 1) (.ind 2)
theorem comp_example : Clo2 base3 (.fact 12 (.ind 0) (.ind 2)) :=
  Clo2.comp 10 11 12 (.ind 0) (.ind 1) (.ind 2) (Clo2.base _ (Or.inl rfl)) (Clo2.base _ (Or.inr (Or.inl rfl))) (Clo2.base _ (Or.inr (Or.inr rfl)))

/-- #231: 層を付けた否定。`lvl r < lvl s` の組 `P r s` について、`s(x,y) ← ¬r(x,y)`。基礎の事実 `bs`。 -/
def stepL (lvl : Nat → Nat) (P : Nat → Nat → Prop) (bs : Nat → Obj → Obj → Prop) (W : World) : World :=
  fun f => ∃ s x y, f = .fact s x y ∧ (bs s x y ∨ ∃ r, lvl r < lvl s ∧ P r s ∧ ¬ W (.fact r x y))
/-- 層 `lvl s` についての整礎再帰で、層を付けた否定の値を定める。 -/
def val (lvl : Nat → Nat) (P : Nat → Nat → Prop) (bs : Nat → Obj → Obj → Prop) (s : Nat) (x y : Obj) : Prop :=
  bs s x y ∨ ∃ r, ∃ h : lvl r < lvl s, P r s ∧ ¬ val lvl P bs r x y
termination_by lvl s
decreasing_by exact h

theorem strat_exists (lvl : Nat → Nat) (P : Nat → Nat → Prop) (bs : Nat → Obj → Obj → Prop) :
    ∃ W : World, ∀ f, W f ↔ stepL lvl P bs W f := by
  refine ⟨fun f => match f with | .fact s x y => val lvl P bs s x y | _ => False, fun f => ?_⟩
  cases f with
  | fact s x y =>
    show val lvl P bs s x y ↔ _
    rw [val]
    constructor
    · rintro (h | ⟨r, hl, hp, hn⟩)
      · exact ⟨s, x, y, rfl, Or.inl h⟩
      · exact ⟨s, x, y, rfl, Or.inr ⟨r, hl, hp, hn⟩⟩
    · rintro ⟨s', x', y', he, h | ⟨r, hl, hp, hn⟩⟩
      · injection he with h1 h2 h3; subst h1; subst h2; subst h3; exact Or.inl h
      · injection he with h1 h2 h3; subst h1; subst h2; subst h3; exact Or.inr ⟨r, hl, hp, hn⟩
  | ind n => exact ⟨fun h => h.elim, fun ⟨_, _, _, he, _⟩ => by cases he⟩
  | rel n => exact ⟨fun h => h.elim, fun ⟨_, _, _, he, _⟩ => by cases he⟩
  | pos n => exact ⟨fun h => h.elim, fun ⟨_, _, _, he, _⟩ => by cases he⟩
  | law n => exact ⟨fun h => h.elim, fun ⟨_, _, _, he, _⟩ => by cases he⟩
theorem strat_unique (lvl : Nat → Nat) (P : Nat → Nat → Prop) (bs : Nat → Obj → Obj → Prop) (W W' : World)
    (h : ∀ f, W f ↔ stepL lvl P bs W f) (h' : ∀ f, W' f ↔ stepL lvl P bs W' f) : ∀ f, W f ↔ W' f := by
  have key : ∀ n, ∀ s x y, lvl s = n → (W (.fact s x y) ↔ W' (.fact s x y)) := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro s x y hn
      have e : ∀ (V : World), (∀ f, V f ↔ stepL lvl P bs V f) → (V (.fact s x y) ↔ (bs s x y ∨ ∃ r, lvl r < lvl s ∧ P r s ∧ ¬ V (.fact r x y))) := by
        intro V hV
        rw [hV]
        constructor
        · rintro ⟨s', x', y', he, h2⟩
          injection he with h1 h2' h3; subst h1; subst h2'; subst h3; exact h2
        · intro h2; exact ⟨s, x, y, rfl, h2⟩
      rw [e W h, e W' h']
      constructor
      · rintro (hb | ⟨r, hl, hp, hnw⟩)
        · exact Or.inl hb
        · exact Or.inr ⟨r, hl, hp, fun hw' => hnw ((ih (lvl r) (hn ▸ hl) r x y rfl).mpr hw')⟩
      · rintro (hb | ⟨r, hl, hp, hnw⟩)
        · exact Or.inl hb
        · exact Or.inr ⟨r, hl, hp, fun hw => hnw ((ih (lvl r) (hn ▸ hl) r x y rfl).mp hw)⟩
  intro f
  cases f with
  | fact s x y => exact key _ s x y rfl
  | ind n => rw [h, h']; exact ⟨fun ⟨_, _, _, he, _⟩ => (by cases he), fun ⟨_, _, _, he, _⟩ => (by cases he)⟩
  | rel n => rw [h, h']; exact ⟨fun ⟨_, _, _, he, _⟩ => (by cases he), fun ⟨_, _, _, he, _⟩ => (by cases he)⟩
  | pos n => rw [h, h']; exact ⟨fun ⟨_, _, _, he, _⟩ => (by cases he), fun ⟨_, _, _, he, _⟩ => (by cases he)⟩
  | law n => rw [h, h']; exact ⟨fun ⟨_, _, _, he, _⟩ => (by cases he), fun ⟨_, _, _, he, _⟩ => (by cases he)⟩
end AllThree2
