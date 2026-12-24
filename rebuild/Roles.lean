import Core
/-!
Roles: a relation instance is described by its participants.
Build in this folder: `lean -o Core.olean Core.lean && LEAN_PATH=. lean Roles.lean`

* `Term S` is `Term` of Core without the relation slot: a differentia is (step, target, affirmed).
  The alphabet `S` of steps is all there is to start from. Uniqueness of content holds for every `S`.
* `Two`: the steps along the two roles, from an instance to its participant and back.
* `Wide`: a third role, base kinds, and the step from an instance to another one between its ends.
* What a step alphabet cannot say is shown by a map between two models that respects all steps.
-/

set_option autoImplicit false

namespace Cscl.Roles

/-- Steps are told apart by a number; this gives the order of the normal form. -/
class Alphabet (S : Type) where
  num : S → Nat
  inj : ∀ {a b}, num a = num b → a = b

structure Diff (S α : Type) where
  step : S
  target : α
  affirm : Bool
  deriving DecidableEq

def Diff.map {S α β : Type} (f : α → β) (x : Diff S α) : Diff S β := ⟨x.step, f x.target, x.affirm⟩

inductive Term (S : Type) where
  | top : Term S
  | narrow (genus : Term S) (step : S) (target : Term S) (affirm : Bool) : Term S
  deriving DecidableEq

namespace Term

variable {S : Type}

/-! ## Uniqueness of content, for every alphabet (the proofs of Core) -/

def add (g : Term S) (x : Diff S (Term S)) : Term S := narrow g x.step x.target x.affirm

def diffs : Term S → List (Diff S (Term S))
  | top => []
  | narrow g s t a => ⟨s, t, a⟩ :: g.diffs

@[simp] theorem diffs_add (g : Term S) (x : Diff S (Term S)) : (g.add x).diffs = x :: g.diffs := rfl

/-- Same content: order and repetition of narrowing do not count, at any depth. -/
inductive Same : Term S → Term S → Prop where
  | refl (c) : Same c c
  | symm {c d} : Same c d → Same d c
  | trans {c d e} : Same c d → Same d e → Same c e
  | congr {g g' t t'} (s a) : Same g g' → Same t t' → Same (narrow g s t a) (narrow g' s t' a)
  | swap (g x y) : Same ((add g x).add y) ((add g y).add x)
  | dup (g x) : Same ((add g x).add x) (add g x)

variable [Alphabet S]

def tag (s : S) (a : Bool) : Nat := 2 * Alphabet.num s + (if a then 2 else 1)

theorem tag_inj {s s' : S} {a a' : Bool} (h : tag s a = tag s' a') : s = s' ∧ a = a' := by
  unfold tag at h
  have : Alphabet.num s = Alphabet.num s' ∧ a = a' := by
    cases a <;> cases a' <;> simp at h ⊢ <;> omega
  exact ⟨Alphabet.inj this.1, this.2⟩

def code : Term S → List Nat
  | top => [0]
  | narrow g s t a => tag s a :: (g.code ++ t.code)

theorem tag_ne (s : S) (a : Bool) : tag s a ≠ 0 := by unfold tag; cases a <;> simp

theorem code_prefix (c : Term S) : ∀ (d : Term S) (u v : List Nat),
    c.code ++ u = d.code ++ v → c = d ∧ u = v := by
  induction c with
  | top =>
    intro d u v h
    cases d with
    | top => simpa [code] using h
    | narrow g s t a => simp [code, (tag_ne s a).symm] at h
  | narrow g s t a ihg iht =>
    intro d u v h
    cases d with
    | top => simp [code, tag_ne s a] at h
    | narrow g' s' t' a' =>
      simp only [code, List.cons_append, List.append_assoc, List.cons.injEq] at h
      obtain ⟨h0, h1⟩ := h
      obtain ⟨rfl, h2⟩ := ihg _ _ _ h1
      obtain ⟨rfl, h3⟩ := iht _ _ _ h2
      obtain ⟨rfl, rfl⟩ := tag_inj h0
      exact ⟨rfl, h3⟩

def key (x : Diff S (Term S)) : List Nat := (add top x).code

theorem key_inj {x y : Diff S (Term S)} (h : key x = key y) : x = y := by
  have := (code_prefix (add top x) (add top y) [] [] (by simpa [key] using h)).1
  cases x; cases y; simpa [add] using this

theorem key_total {x y : Diff S (Term S)} (h : x ≠ y) (h' : ¬ key x < key y) : key y < key x := by
  rcases List.le_iff_lt_or_eq.mp (List.not_lt.mp h') with h1 | h1
  · exact h1
  · exact absurd (key_inj h1).symm h

variable [DecidableEq S]

def insert (x : Diff S (Term S)) : Term S → Term S
  | top => add top x
  | narrow g s t a =>
    if x = ⟨s, t, a⟩ then narrow g s t a
    else if key ⟨s, t, a⟩ < key x then (narrow g s t a).add x
    else narrow (insert x g) s t a

def normalise : Term S → Term S
  | top => top
  | narrow g s t a => insert ⟨s, t.normalise, a⟩ g.normalise

omit [DecidableEq S] in
/-- Differentiae strictly ordered, at every depth. -/
def Canon : Term S → Prop
  | top => True
  | narrow g s t a => g.Canon ∧ t.Canon ∧ ∀ y ∈ g.diffs, key y < key ⟨s, t, a⟩

theorem mem_insert (x y : Diff S (Term S)) (g : Term S) :
    y ∈ (insert x g).diffs ↔ y = x ∨ y ∈ g.diffs := by
  induction g with
  | top => simp [insert, diffs]
  | narrow g s t a ih _ =>
    unfold insert
    split
    · next h => subst h; simp [diffs]
    · split
      · simp [diffs]
      · simp only [diffs, List.mem_cons, ih]
        constructor <;> rintro (h | h | h) <;> simp [h]

theorem canon_insert {x : Diff S (Term S)} (ht : x.target.Canon) {g : Term S}
    (hg : g.Canon) : (insert x g).Canon := by
  induction g with
  | top => exact ⟨trivial, ht, by simp [diffs]⟩
  | narrow g s t a ih _ =>
    obtain ⟨h1, h3, h4⟩ := hg
    unfold insert
    split
    · exact ⟨h1, h3, h4⟩
    · next hne =>
      split
      · next hlt =>
        refine ⟨⟨h1, h3, h4⟩, ht, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hlt
        · exact List.lt_trans (h4 y hy) hlt
      · next hlt =>
        refine ⟨ih h1, h3, ?_⟩
        intro y hy
        rcases (mem_insert x y g).mp hy with rfl | hy
        · exact key_total (Ne.symm hne) hlt
        · exact h4 y hy

theorem canon_normalise (c : Term S) : c.normalise.Canon := by
  induction c with
  | top => trivial
  | narrow g s t a ihg iht => exact canon_insert iht ihg

omit [DecidableEq S] in
/-- A normal form is determined by the set of its differentiae. -/
theorem canon_ext {c : Term S} (hc : c.Canon) : ∀ {d : Term S}, d.Canon →
    (∀ x, x ∈ c.diffs ↔ x ∈ d.diffs) → c = d := by
  induction c with
  | top =>
    intro d _ h
    cases d with
    | top => rfl
    | narrow g s t a => exact absurd ((h _).mpr (List.mem_cons_self ..)) (by simp [diffs])
  | narrow g s t a ih _ =>
    intro d hd h
    cases d with
    | top => exact absurd ((h _).mp (List.mem_cons_self ..)) (by simp [diffs])
    | narrow g' s' t' a' =>
      obtain ⟨h1, _, h4⟩ := hc
      obtain ⟨h1', _, h4'⟩ := hd
      have heq : (⟨s, t, a⟩ : Diff S (Term S)) = ⟨s', t', a'⟩ := by
        rcases List.mem_cons.mp ((h _).mp (List.mem_cons_self ..)) with h5 | h5
        · exact h5
        · rcases List.mem_cons.mp ((h _).mpr (List.mem_cons_self ..)) with h6 | h6
          · exact h6.symm
          · exact absurd (List.lt_trans (h4' _ h5) (h4 _ h6)) (List.lt_irrefl _)
      have hrest : g = g' := by
        apply ih h1 h1'
        intro x
        have hx := h x
        simp only [diffs, List.mem_cons, ← heq] at hx
        constructor
        · intro hm
          rcases hx.mp (.inr hm) with rfl | h5
          · exact absurd (h4 _ hm) (List.lt_irrefl _)
          · exact h5
        · intro hm
          rcases hx.mpr (.inr hm) with rfl | h5
          · exact absurd (heq ▸ h4' _ hm) (List.lt_irrefl _)
          · exact h5
      cases heq; rw [hrest]

theorem mem_normalise (y : Diff S (Term S)) (c : Term S) :
    y ∈ c.normalise.diffs ↔ ∃ x ∈ c.diffs, x.map normalise = y := by
  induction c with
  | top => simp [normalise, diffs]
  | narrow g s t a ih _ =>
    simp only [normalise, mem_insert, ih, diffs, List.mem_cons, exists_eq_or_imp, Diff.map, eq_comm]

theorem normalise_canon {c : Term S} (hc : c.Canon) : c.normalise = c := by
  induction c with
  | top => rfl
  | narrow g s t a ihg iht =>
    have ⟨h1, h3, _⟩ := hc
    apply canon_ext (canon_normalise _) hc
    intro x
    simp only [normalise, ihg h1, iht h3, mem_insert, diffs, List.mem_cons]

theorem same_insert (x : Diff S (Term S)) (g : Term S) : Same (add g x) (insert x g) := by
  induction g with
  | top => exact .refl _
  | narrow g s t a ih _ =>
    unfold insert
    split
    · next h => subst h; exact .dup g ⟨s, t, a⟩
    · split
      · exact .refl _
      · exact .trans (.swap g ⟨s, t, a⟩ x) (.congr s a ih (.refl _))

theorem same_normalise (c : Term S) : Same c c.normalise := by
  induction c with
  | top => exact .refl _
  | narrow g s t a ihg iht =>
    exact .trans (.congr s a ihg iht) (same_insert ⟨s, t.normalise, a⟩ g.normalise)

/-- Sound and complete: the normal forms agree exactly when the content is the same. -/
theorem same_iff_normalise (c d : Term S) : Same c d ↔ c.normalise = d.normalise := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | congr s a _ _ h1 h3 => simp only [normalise, h1, h3]
    | swap g x y =>
      apply canon_ext (canon_normalise _) (canon_normalise _)
      intro z
      simp only [mem_normalise, diffs_add, List.mem_cons, exists_eq_or_imp]
      constructor <;> rintro (h | h | h) <;> simp [h]
    | dup g x =>
      apply canon_ext (canon_normalise _) (canon_normalise _)
      intro z
      simp [mem_normalise]
  · intro h
    exact .trans (same_normalise c) (h ▸ (same_normalise d).symm)

instance (c d : Term S) : Decidable (Same c d) := decidable_of_iff _ (same_iff_normalise c d).symm

def SameDiff (x y : Diff S (Term S)) : Prop :=
  x.step = y.step ∧ Same x.target y.target ∧ x.affirm = y.affirm

theorem sameDiff_iff (x y : Diff S (Term S)) : SameDiff x y ↔ x.map normalise = y.map normalise := by
  simp [SameDiff, Diff.map, same_iff_normalise]

/-- `Same` is hereditary set equality. -/
theorem same_iff_sets (c d : Term S) : Same c d ↔
    (∀ x ∈ c.diffs, ∃ y ∈ d.diffs, SameDiff x y) ∧ (∀ y ∈ d.diffs, ∃ x ∈ c.diffs, SameDiff x y) := by
  rw [same_iff_normalise]
  simp only [sameDiff_iff]
  constructor
  · intro h
    constructor
    · intro x hx
      have := (mem_normalise _ c).mpr ⟨x, hx, rfl⟩
      rw [h, mem_normalise] at this
      exact this.imp fun y hy => ⟨hy.1, hy.2.symm⟩
    · intro y hy
      have := (mem_normalise _ d).mpr ⟨y, hy, rfl⟩
      rwa [← h, mem_normalise] at this
  · rintro ⟨h1, h2⟩
    apply canon_ext (canon_normalise _) (canon_normalise _)
    intro z
    simp only [mem_normalise]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (h1 x hx).imp fun y hy => ⟨hy.1, hy.2.symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact h2 y hy

end Term

/-- The one definition of a concept. -/
def Concept (S : Type) [Alphabet S] : Type := { t : Term S // t.Canon }

namespace Concept

variable {S : Type} [Alphabet S] [DecidableEq S]

instance : DecidableEq (Concept S) := inferInstanceAs (DecidableEq { t : Term S // t.Canon })

def ofTerm (t : Term S) : Concept S := ⟨t.normalise, t.canon_normalise⟩

/-- Same content iff equal concept. -/
theorem ofTerm_eq_iff (s t : Term S) : ofTerm s = ofTerm t ↔ Term.Same s t :=
  Subtype.ext_iff.trans (Term.same_iff_normalise s t).symm

theorem ofTerm_val (c : Concept S) : ofTerm c.val = c := Subtype.ext (Term.normalise_canon c.property)

omit [DecidableEq S] in
/-- Uniqueness: a concept is nothing but the set of its differentiae. -/
theorem ext {c d : Concept S} : c = d ↔ ∀ x, x ∈ c.val.diffs ↔ x ∈ d.val.diffs :=
  ⟨fun h _ => h ▸ Iff.rfl, fun h => Subtype.ext (Term.canon_ext c.property d.property h)⟩

end Concept

/-! ## Meaning -/

/-- One two-place relation for each step. -/
structure Model (S : Type) where
  Dom : Type
  step : S → Dom → Dom → Prop

/-- "and", "there is", "not" over the steps, as in Core. -/
inductive Formula (S : Type) where
  | thing (i : Nat)
  | step (s : S) (x y : Nat)
  | and (p q : Formula S)
  | ex (p : Formula S)
  | not (p : Formula S)

def Formula.holds {S : Type} (M : Model S) : (Nat → M.Dom) → Formula S → Prop
  | _, thing _ => True
  | v, step s x y => M.step s (v x) (v y)
  | v, and p q => p.holds M v ∧ q.holds M v
  | v, ex p => ∃ a, p.holds M (push a v)
  | v, not p => ¬ p.holds M v

def Formula.sign {S : Type} : Bool → Formula S → Formula S
  | true, p => p
  | false, p => not p

namespace Term

variable {S : Type}

def Holds (M : Model S) : Term S → M.Dom → Prop
  | top, _ => True
  | narrow g s t a, x => g.Holds M x ∧ sign a (∃ y, M.step s x y ∧ t.Holds M y)

def formula : Term S → Nat → Formula S
  | top, i => .thing i
  | narrow g s t a, i => .and (g.formula i) (.sign a (.ex (.and (.step s (i + 1) 0) (t.formula 0))))

theorem formula_holds (M : Model S) (c : Term S) : ∀ (v : Nat → M.Dom) (i : Nat),
    (c.formula i).holds M v ↔ c.Holds M (v i) := by
  induction c with
  | top => intro v i; exact Iff.rfl
  | narrow g s t a ihg iht =>
    intro v i
    cases a <;> simp only [formula, Holds, Formula.holds, Formula.sign, sign, ihg, iht, push]

def DiffHolds (M : Model S) (d : Diff S (Term S)) (x : M.Dom) : Prop :=
  sign d.affirm (∃ y, M.step d.step x y ∧ d.target.Holds M y)

theorem holds_iff (M : Model S) (c : Term S) (x : M.Dom) :
    c.Holds M x ↔ ∀ d ∈ c.diffs, DiffHolds M d x := by
  induction c with
  | top => simp [Holds, diffs]
  | narrow g s t a ih _ =>
    simp only [Holds, ih, diffs, List.mem_cons, forall_eq_or_imp]
    exact and_comm

theorem normalise_holds [Alphabet S] [DecidableEq S] (M : Model S) (c : Term S) :
    ∀ x, c.normalise.Holds M x ↔ c.Holds M x := by
  induction c with
  | top => intro x; exact Iff.rfl
  | narrow g s t a ihg iht =>
    intro x
    rw [normalise, holds_iff]
    simp only [mem_insert, forall_eq_or_imp]
    rw [← holds_iff, ihg]
    simp only [DiffHolds, Holds, iht]
    exact and_comm

/-- Same content, same meaning. -/
theorem same_holds [Alphabet S] [DecidableEq S] {c d : Term S} (h : Same c d) (M : Model S)
    (x : M.Dom) : c.Holds M x ↔ d.Holds M x := by
  rw [← normalise_holds M c, ← normalise_holds M d, (same_iff_normalise c d).mp h]

end Term

/-! ## The measure of what steps can say

A map that respects every step forwards, and lifts every step backwards, changes no term. -/

structure Morph {S : Type} (N M : Model S) (f : N.Dom → M.Dom) : Prop where
  forth : ∀ s a b, N.step s a b → M.step s (f a) (f b)
  back : ∀ s a b, M.step s (f a) b → ∃ b', N.step s a b' ∧ f b' = b

theorem Morph.holds {S : Type} {N M : Model S} {f : N.Dom → M.Dom} (h : Morph N M f) (c : Term S) :
    ∀ a, c.Holds N a ↔ c.Holds M (f a) := by
  induction c with
  | top => intro a; exact Iff.rfl
  | narrow g s t q ihg iht =>
    intro a
    have : (∃ y, N.step s a y ∧ t.Holds N y) ↔ ∃ y, M.step s (f a) y ∧ t.Holds M y :=
      ⟨fun ⟨y, h1, h2⟩ => ⟨f y, h.forth _ _ _ h1, (iht y).1 h2⟩, fun ⟨y, h1, h2⟩ => by
        obtain ⟨y', h3, rfl⟩ := h.back _ _ _ h1
        exact ⟨y', h3, (iht y').2 h2⟩⟩
    simp only [Term.Holds, ihg, this]

/-! ## The two roles -/

/-- `part r`: from an instance to what stands at its end `r`. `inst r`: from a participant back. -/
inductive Two where
  | part (r : End)
  | inst (r : End)
  deriving DecidableEq

def endNum : End → Nat
  | .source => 0
  | .goal => 1

instance : Alphabet Two where
  num | .part r => endNum r | .inst r => 2 + endNum r
  inj := by rintro (_ | _) (_ | _) h <;> rename_i a b <;> cases a <;> cases b <;> simp_all [endNum]

/-- `role r e x`: `x` stands at the end `r` of `e`. These two are the only primitives. -/
structure RoleModel where
  Dom : Type
  role : End → Dom → Dom → Prop

abbrev RoleModel.model (M : RoleModel) : Model Two where
  Dom := M.Dom
  step | .part r, e, x => M.role r e x | .inst r, x, e => M.role r e x

/-- The three-place atom of Core, defined. -/
abbrev RoleModel.core (M : RoleModel) : Cscl.Model := ⟨M.Dom, fun e x y => M.role .source e x ∧ M.role .goal e y⟩

def other : End → End
  | .source => .goal
  | .goal => .source

open _root_.Cscl.Roles.Term

/-- `from: a, to: b` on a verb with genus `g`. -/
def verb (g a b : Term Two) : Term Two := (g.narrow (.part .source) a true).narrow (.part .goal) b true

/-- `of: [v, r], with: x` (and `neg`): one differentia, without a slot for the relation. -/
def use (v : Term Two) (r : End) (x : Term Two) (affirm : Bool) : Diff Two (Term Two) :=
  ⟨.inst r, v.narrow (.part (other r)) x true, affirm⟩

theorem verb_holds (M : RoleModel) (g a b : Term Two) (e : M.Dom) : (verb g a b).Holds M.model e ↔
    g.Holds M.model e ∧ (∃ x, M.role .source e x ∧ a.Holds M.model x) ∧
      ∃ y, M.role .goal e y ∧ b.Holds M.model y := and_assoc

theorem use_holds (M : RoleModel) (v : Term Two) (r : End) (t : Term Two) (x : M.Dom) :
    DiffHolds M.model (use v r t true) x ↔
      ∃ e, M.role r e x ∧ v.Holds M.model e ∧ ∃ y, M.role (other r) e y ∧ t.Holds M.model y := Iff.rfl

/-! ## Core inside roles -/

def tr : Cscl.Term → Term Two
  | .top => top
  | .narrow g r e t a => (tr g).add (use (tr r) e (tr t) a)

/-- The translation keeps the meaning. -/
theorem tr_holds (M : RoleModel) (c : Cscl.Term) : ∀ x, (tr c).Holds M.model x ↔ c.Holds M.core x := by
  induction c with
  | top => intro x; exact Iff.rfl
  | narrow g r e t a ihg ihr iht =>
    intro x
    have : (∃ i, M.role e i x ∧ (tr r).Holds M.model i ∧
          ∃ y, M.role (other e) i y ∧ (tr t).Holds M.model y) ↔
        ∃ i y, r.Holds M.core i ∧ M.core.linkAt e i x y ∧ t.Holds M.core y := by
      simp only [ihr, iht]
      constructor
      · rintro ⟨i, h1, h2, y, h3, h4⟩
        exact ⟨i, y, h2, by cases e <;> first | exact ⟨h1, h3⟩ | exact ⟨h3, h1⟩, h4⟩
      · rintro ⟨i, y, h1, h2, h3⟩
        cases e
        · exact ⟨i, h2.1, h1, y, h2.2, h3⟩
        · exact ⟨i, h2.2, h1, y, h2.1, h3⟩
    simp only [Cscl.Term.Holds, ← this, ← ihg]
    rfl

/-- A three-place link comes from two roles exactly when the ends combine freely. -/
theorem core_iff_free (D : Type) (link : D → D → D → Prop) :
    (∃ role : End → D → D → Prop, (RoleModel.mk D role).core = ⟨D, link⟩) ↔
      ∀ e x y x' y', link e x y → link e x' y' → link e x y' := by
  constructor
  · rintro ⟨role, h⟩ e x y x' y'
    simp only [RoleModel.core, Cscl.Model.mk.injEq, heq_eq_eq, true_and] at h
    subst h
    exact fun a b => ⟨a.1, b.2⟩
  · intro h
    refine ⟨fun r e x => match r with | .source => ∃ y, link e x y | .goal => ∃ y, link e y x, ?_⟩
    simp only [RoleModel.core, Cscl.Model.mk.injEq, heq_eq_eq, true_and]
    funext e x y
    exact propext ⟨fun ⟨⟨_, a⟩, ⟨_, b⟩⟩ => h _ _ _ _ _ a b, fun a => ⟨⟨_, a⟩, ⟨_, a⟩⟩⟩

/-- Any model of Core, with one copy of each instance for each pair of ends. -/
def split (M : Cscl.Model) : RoleModel where
  Dom := M.Dom × M.Dom × M.Dom
  role | .source, e, x => M.link e.1 e.2.1 e.2.2 ∧ x.1 = e.2.1
       | .goal, e, x => M.link e.1 e.2.1 e.2.2 ∧ x.1 = e.2.2

theorem split_holds (M : Cscl.Model) (c : Cscl.Term) :
    ∀ x : (split M).Dom, c.Holds (split M).core x ↔ c.Holds M x.1 := by
  induction c with
  | top => intro x; exact Iff.rfl
  | narrow g r e t a ihg ihr iht =>
    intro x
    have : (∃ i y, r.Holds (split M).core i ∧ (split M).core.linkAt e i x y ∧ t.Holds (split M).core y) ↔
        ∃ i y, r.Holds M i ∧ M.linkAt e i x.1 y ∧ t.Holds M y := by
      constructor
      · rintro ⟨i, y, h1, h2, h3⟩
        refine ⟨i.1, y.1, (ihr i).1 h1, ?_, (iht y).1 h3⟩
        cases e
        · obtain ⟨⟨h, e1⟩, _, e2⟩ := h2
          simpa only [Cscl.Model.linkAt, e1, e2] using h
        · obtain ⟨⟨h, e1⟩, _, e2⟩ := h2
          simpa only [Cscl.Model.linkAt, e1, e2] using h
      · rintro ⟨i, y, h1, h2, h3⟩
        cases e
        · exact ⟨(i, x.1, y), (y, y, y), (ihr _).2 h1, ⟨⟨h2, rfl⟩, ⟨h2, rfl⟩⟩, (iht _).2 h3⟩
        · exact ⟨(i, y, x.1), (y, y, y), (ihr _).2 h1, ⟨⟨h2, rfl⟩, ⟨h2, rfl⟩⟩, (iht _).2 h3⟩
    simp only [Cscl.Term.Holds, ihg, this]

/-- Nothing is gained or lost between concepts of Core: entailment is the same on both sides. -/
theorem tr_entails (c d : Cscl.Term) :
    (∀ (M : Cscl.Model) (x : M.Dom), c.Holds M x → d.Holds M x) ↔
      ∀ (M : RoleModel) (x : M.Dom), (tr c).Holds M.model x → (tr d).Holds M.model x := by
  constructor
  · intro h M x; rw [tr_holds, tr_holds]; exact h M.core x
  · intro h M x hx
    have hc := (tr_holds (split M) c (x, x, x)).2 ((split_holds M c (x, x, x)).2 hx)
    exact (split_holds M d (x, x, x)).1 ((tr_holds (split M) d (x, x, x)).1 (h (split M) (x, x, x) hc))

theorem tr_diffs (c : Cscl.Term) :
    (tr c).diffs = c.differentiae.map fun x => use (tr x.rel) x.own (tr x.target) x.affirm := by
  induction c with
  | top => rfl
  | narrow g r e t a ih _ _ => simp only [tr, diffs_add, ih, Cscl.Term.differentiae, List.map_cons]

theorem tr_no_part (c : Cscl.Term) : ∀ y ∈ (tr c).diffs, ∀ r, y.step ≠ .part r := by
  intro y hy r
  rw [tr_diffs, List.mem_map] at hy
  obtain ⟨x, _, rfl⟩ := hy
  simp [use]

/-- From a use of a relation both the relation and the target can be read back. -/
theorem use_back {r r' : Cscl.Term} {e : End} {t t' : Term Two}
    (h : Same ((tr r).narrow (.part e) t true) ((tr r').narrow (.part e) t' true)) :
    Same (tr r) (tr r') ∧ Same t t' := by
  rw [same_iff_sets] at h
  obtain ⟨h1, h2⟩ := h
  simp only [diffs, List.mem_cons, exists_eq_or_imp, forall_eq_or_imp] at h1 h2
  constructor
  · rw [same_iff_sets]
    constructor
    · intro x hx
      exact (h1.2 x hx).resolve_left fun k => tr_no_part r x hx e k.1
    · intro y hy
      exact (h2.2 y hy).resolve_left fun k => tr_no_part r' y hy e k.1.symm
  · rcases h1.1 with k | ⟨y, hy, k⟩
    · exact k.2.1
    · exact absurd k.1.symm (tr_no_part r' y hy e)

theorem size_mem {c : Cscl.Term} {x : Differentia Cscl.Term} (h : x ∈ c.differentiae) :
    sizeOf x.rel < sizeOf c ∧ sizeOf x.target < sizeOf c := by
  induction c with
  | top => simp [Cscl.Term.differentiae] at h
  | narrow g r e t a ih _ _ =>
    simp only [Cscl.Term.differentiae, List.mem_cons] at h
    rcases h with rfl | h
    · simp; omega
    · have := ih h; simp; omega

theorem tr_same_of (n : Nat) : ∀ c d : Cscl.Term, sizeOf c < n → Same (tr c) (tr d) →
    Cscl.Term.Same c d := by
  induction n with
  | zero => intro c d h; omega
  | succ n ih =>
    intro c d hn h
    rw [same_iff_sets, tr_diffs, tr_diffs] at h
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at h
    have key : ∀ x ∈ c.differentiae, ∀ y : Differentia Cscl.Term,
        SameDiff (use (tr x.rel) x.own (tr x.target) x.affirm)
          (use (tr y.rel) y.own (tr y.target) y.affirm) → Cscl.Term.SameDiff x y := by
      rintro x hx y ⟨h1, h2, h3⟩
      have ho : x.own = y.own := by simpa [use] using h1
      simp only [use, ← ho] at h2
      have hs := size_mem hx
      obtain ⟨k1, k2⟩ := use_back h2
      exact ⟨ih _ _ (by omega) k1, ho, ih _ _ (by omega) k2, h3⟩
    rw [Cscl.Term.same_iff_sets]
    constructor
    · intro x hx
      obtain ⟨_, ⟨y, hy, rfl⟩, h'⟩ := h.1 x hx
      exact ⟨y, hy, key x hx y h'⟩
    · intro y hy
      obtain ⟨_, ⟨x, hx, rfl⟩, h'⟩ := h.2 y hy
      exact ⟨x, hx, key x hx y h'⟩

/-- The translation neither joins nor separates contents. -/
theorem tr_same (c d : Cscl.Term) : Same (tr c) (tr d) ↔ Cscl.Term.Same c d := by
  refine ⟨tr_same_of _ c d (Nat.lt_succ_self _), fun h => ?_⟩
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ h1 h2 => exact h1.trans h2
  | congr e a _ _ _ h1 h2 h3 => exact .congr _ _ h1 (.congr _ _ h2 h3)
  | swap g x y => exact .swap _ _ _
  | dup g x => exact .dup _ _

/-- Roles say more than Core: the described thing can be the instance itself. -/
theorem part_not_in_core : ¬ ∃ c : Cscl.Term, ∀ (M : RoleModel) x,
    c.Holds M.core x ↔ (top.narrow (.part .source) top true : Term Two).Holds M.model x := by
  rintro ⟨c, h⟩
  -- one instance with a source and no goal: Core sees no link at all
  let M : RoleModel := ⟨Unit, fun r _ _ => r = .source⟩
  let N : RoleModel := ⟨Unit, fun _ _ _ => False⟩
  have move : ∀ l l' : Unit → Unit → Unit → Prop, l = l' → c.Holds ⟨Unit, l⟩ () → c.Holds ⟨Unit, l'⟩ () := by
    rintro l _ rfl; exact id
  have h1 := move _ (fun _ _ _ => False ∧ False) (by
    funext a b d
    exact propext ⟨fun k => (nomatch (show End.goal = End.source from k.2)), fun k => k.1.elim⟩) ((h M ()).2 ⟨trivial, (), rfl, trivial⟩)
  obtain ⟨_, _, k, _⟩ := (h N ()).1 h1
  exact k

/-! ## What the two roles cannot say

`Says K P T`: `T` holds of exactly the things with `P`, in the models of the class `K`. -/

def Says (K : RoleModel → Prop) (P : ∀ M : RoleModel, M.Dom → Prop) (T : Term Two) : Prop :=
  ∀ M, K M → ∀ x, T.Holds M.model x ↔ P M x

/-- An instance has at most one thing at each end. -/
def Single (M : RoleModel) : Prop := ∀ r e x y, M.role r e x → M.role r e y → x = y

/-- Neither `P` nor its denial can be said if a respectful map joins a case and a counter-case. -/
theorem blind {K : RoleModel → Prop} {P : ∀ M : RoleModel, M.Dom → Prop} {N M : RoleModel}
    {f : N.Dom → M.Dom} (h : Morph N.model M.model f) (kn : K N) (km : K M) (a : N.Dom)
    (hn : ¬ P N a) (hm : P M (f a)) :
    (¬ ∃ T, Says K P T) ∧ ¬ ∃ T, Says K (fun M x => ¬ P M x) T := by
  constructor
  · rintro ⟨T, hT⟩
    exact hn ((hT N kn a).1 ((h.holds T a).2 ((hT M km _).2 hm)))
  · rintro ⟨T, hT⟩
    exact (hT M km _).1 ((h.holds T a).1 ((hT N kn a).2 hn)) hm

/-- A finite model from a list of (instance, source, goal). -/
abbrev graph (n : Nat) (l : List (Nat × Nat × Nat)) : RoleModel where
  Dom := Fin n
  role | .source, e, x => (l.any fun t => t.1 == e.val && t.2.1 == x.val) = true
       | .goal, e, x => (l.any fun t => t.1 == e.val && t.2.2 == x.val) = true

theorem morph_two {N M : RoleModel} (f : N.Dom → M.Dom)
    (h1 : ∀ r e x, N.role r e x → M.role r (f e) (f x))
    (h2 : ∀ r e x, M.role r (f e) x → ∃ x', N.role r e x' ∧ f x' = x)
    (h3 : ∀ r e x, M.role r e (f x) → ∃ e', N.role r e' x ∧ f e' = e) : Morph N.model M.model f where
  forth s a b := by cases s <;> exact h1 _ _ _
  back s a b := by cases s; exact h2 _ _ _; exact h3 _ _ _

/-- Between the ends of `e`, some instance runs the other way. -/
def Reversed (M : RoleModel) (e : M.Dom) : Prop :=
  ∃ x y e', M.role .source e x ∧ M.role .goal e y ∧ M.role .source e' y ∧ M.role .goal e' x

/-- A cycle of two instances against a cycle of four. -/
abbrev cycle4 : RoleModel := graph 8 [(4, 0, 1), (5, 1, 2), (6, 2, 3), (7, 3, 0)]
abbrev cycle2 : RoleModel := graph 4 [(2, 0, 1), (3, 1, 0)]
def wrap : cycle4.Dom → cycle2.Dom := fun a =>
  if a.val < 4 then ⟨a.val % 2, by omega⟩ else ⟨2 + a.val % 2, by omega⟩

theorem reversed_unsayable :
    (¬ ∃ T, Says Single Reversed T) ∧ ¬ ∃ T, Says Single (fun M e => ¬ Reversed M e) T := by
  refine blind (N := cycle4) (M := cycle2) (f := wrap) (morph_two wrap ?_ ?_ ?_) ?_ ?_ (4 : Fin 8) ?_ ?_
  · intro r; cases r <;> decide +kernel
  · intro r; cases r <;> decide +kernel
  · intro r; cases r <;> decide +kernel
  · intro r; cases r <;> decide +kernel
  · intro r; cases r <;> decide +kernel
  · unfold Reversed; decide +kernel
  · unfold Reversed; decide +kernel

/-- The same thing at both ends. -/
def Loop (M : RoleModel) (e : M.Dom) : Prop := ∃ x, M.role .source e x ∧ M.role .goal e x

/-- One thing with a loop against two things joined in every way. -/
abbrev square : RoleModel := graph 6 [(2, 0, 0), (3, 0, 1), (4, 1, 0), (5, 1, 1)]
abbrev loop : RoleModel := graph 2 [(1, 0, 0)]
def fold : square.Dom → loop.Dom := fun a => if a.val < 2 then ⟨0, by omega⟩ else ⟨1, by omega⟩

theorem loop_unsayable : (¬ ∃ T, Says Single Loop T) ∧ ¬ ∃ T, Says Single (fun M e => ¬ Loop M e) T := by
  refine blind (N := square) (M := loop) (f := fold) (morph_two fold ?_ ?_ ?_) ?_ ?_ (3 : Fin 6) ?_ ?_
  · intro r; cases r <;> decide +kernel
  · intro r; cases r <;> decide +kernel
  · intro r; cases r <;> decide +kernel
  · intro r; cases r <;> decide +kernel
  · intro r; cases r <;> decide +kernel
  · unfold Loop; decide +kernel
  · unfold Loop; decide +kernel

/-- Between the ends of `e`, the same way round, runs an instance of a given kind; here the kind
"is itself the source of something". Without a kind, `e` would be its own witness. -/
def Beside (M : RoleModel) (e : M.Dom) : Prop :=
  ∃ x y e', (top.narrow (.inst .source) top true : Term Two).Holds M.model e' ∧
    M.role .source e x ∧ M.role .goal e y ∧ M.role .source e' x ∧ M.role .goal e' y

abbrev marked2 : RoleModel := graph 11 [(4, 0, 2), (5, 1, 3), (6, 0, 3), (7, 1, 2), (8, 6, 10), (9, 7, 10)]
abbrev marked1 : RoleModel := graph 6 [(2, 0, 1), (3, 0, 1), (4, 3, 5)]
def halve11 : marked2.Dom → marked1.Dom := fun a => ⟨a.val / 2, by have := a.isLt; omega⟩

theorem beside_unsayable :
    (¬ ∃ T, Says Single Beside T) ∧ ¬ ∃ T, Says Single (fun M e => ¬ Beside M e) T := by
  refine blind (N := marked2) (M := marked1) (f := halve11) (morph_two halve11 ?_ ?_ ?_) ?_ ?_ (4 : Fin 11) ?_ ?_
  · intro r; cases r <;> decide +kernel
  · intro r; cases r <;> decide +kernel
  · intro r; cases r <;> decide +kernel
  · intro r; cases r <;> decide +kernel
  · intro r; cases r <;> decide +kernel
  · unfold Beside; simp only [Holds, sign, true_and, and_true]; decide +kernel
  · unfold Beside; simp only [Holds, sign, true_and, and_true]; decide +kernel

/-- Both ends of `e` lead to one third thing. -/
def Meet (M : RoleModel) (e : M.Dom) : Prop :=
  ∃ x y n, (M.role .source e x ∧ M.role .goal e y) ∧
    (∃ r, M.role .source r x ∧ M.role .goal r n) ∧ ∃ r, M.role .source r y ∧ M.role .goal r n

abbrev triangle : RoleModel := graph 6 [(3, 0, 1), (4, 0, 2), (5, 1, 2)]
/-- Two sheets of the triangle, crossed at the last side. -/
abbrev sheets : RoleModel :=
  graph 12 [(6, 0, 2), (7, 1, 3), (8, 0, 4), (9, 1, 5), (10, 2, 5), (11, 3, 4)]
def halve : sheets.Dom → triangle.Dom := fun a => ⟨a.val / 2, by have := a.isLt; omega⟩

theorem not_meet_sheets : ¬ Meet sheets (6 : Fin 12) := by unfold Meet; decide +kernel
theorem meet_triangle : Meet triangle (halve (6 : Fin 12)) := by unfold Meet; decide +kernel

theorem halve_two : Morph sheets.model triangle.model halve := by
  refine morph_two halve ?_ ?_ ?_ <;> intro r <;> cases r <;> decide +kernel

theorem meet_unsayable : (¬ ∃ T, Says Single Meet T) ∧ ¬ ∃ T, Says Single (fun M e => ¬ Meet M e) T := by
  refine blind halve_two ?_ ?_ (6 : Fin 12) not_meet_sheets meet_triangle <;>
    intro r <;> cases r <;> decide +kernel

/-- At most one thing at the goal. No term forces `Single`, so it is a law about models. -/
def OneGoal (M : RoleModel) (e : M.Dom) : Prop := ∀ y y', M.role .goal e y → M.role .goal e y' → y = y'

abbrev oneGoal : RoleModel := graph 3 [(0, 1, 2)]
abbrev twoGoals : RoleModel := graph 4 [(0, 1, 2), (0, 1, 3)]
def join : twoGoals.Dom → oneGoal.Dom := fun a => ⟨min a.val 2, by have := a.isLt; omega⟩

theorem one_goal_unsayable :
    (¬ ∃ T, Says (fun _ => True) OneGoal T) ∧ ¬ ∃ T, Says (fun _ => True) (fun M e => ¬ OneGoal M e) T := by
  refine blind (N := twoGoals) (M := oneGoal) (f := join) (morph_two join ?_ ?_ ?_) trivial trivial
    (0 : Fin 4) ?_ ?_
  · intro r; cases r <;> decide +kernel
  · intro r; cases r <;> decide +kernel
  · intro r; cases r <;> decide +kernel
  · unfold OneGoal; decide +kernel
  · unfold OneGoal; decide +kernel

/-! ## The wider alphabet -/

inductive Place where
  | source
  | goal
  | new
  deriving DecidableEq

def Place.num : Place → Nat
  | source => 0
  | goal => 1
  | new => 2

/-- `pair i j`: to an instance whose source is my `i` and whose goal is my `j`; one line of `holds`.
`base n`: the described thing is of the undefined kind `n`; the target carries nothing. -/
inductive Wide where
  | part (p : Place)
  | inst (p : Place)
  | pair (i j : Place)
  | base (n : Nat)
  deriving DecidableEq

instance : Alphabet Wide where
  num | .part p => p.num | .inst p => 3 + p.num | .pair i j => 6 + 3 * i.num + j.num | .base n => 15 + n
  inj := by
    have small : ∀ p : Place, p.num < 3 := by intro p; cases p <;> decide
    have num_inj : ∀ {p q : Place}, p.num = q.num → p = q := by
      intro p q; cases p <;> cases q <;> simp [Place.num]
    rintro (p | p | ⟨i, j⟩ | n) (q | q | ⟨k, l⟩ | m) h <;> simp only at h
    case part.part => exact congrArg _ (num_inj h)
    case inst.inst => exact congrArg _ (num_inj (by omega))
    case pair.pair =>
      have := small j; have := small l
      rw [num_inj (p := i) (q := k) (by omega), num_inj (p := j) (q := l) (by omega)]
    case base.base => exact congrArg _ (by omega)
    all_goals
      exfalso
      first | have := small p | have := small i; have := small j | skip
      first | have := small q | have := small k; have := small l | skip
      omega

structure WideModel where
  Dom : Type
  role : Place → Dom → Dom → Prop
  base : Nat → Dom → Prop

abbrev WideModel.step (M : WideModel) : Wide → M.Dom → M.Dom → Prop
  | .part p, e, x => M.role p e x
  | .inst p, x, e => M.role p e x
  | .pair i j, e, e' => ∃ x y, (M.role i e x ∧ M.role j e y) ∧ M.role .source e' x ∧ M.role .goal e' y
  | .base n, e, _ => M.base n e

abbrev WideModel.model (M : WideModel) : Model Wide := ⟨M.Dom, M.step⟩

/-- `{is: r, from: i, to: j}` in `holds`, with `neg` as the sign. -/
def held (r : Term Wide) (i j : Place) (affirm : Bool) : Diff Wide (Term Wide) := ⟨.pair i j, r, affirm⟩

/-- With one thing `p i` at each place, a line of `holds` means what is written: the lines of one
verb speak of the same things although each is a differentia of its own. -/
theorem held_exact (M : WideModel) (e : M.Dom) (p : Place → M.Dom)
    (hp : ∀ i x, M.role i e x ↔ x = p i) (r : Term Wide) (i j : Place) (a : Bool) :
    DiffHolds M.model (held r i j a) e ↔
      sign a (∃ e', r.Holds M.model e' ∧ M.role .source e' (p i) ∧ M.role .goal e' (p j)) := by
  have : (∃ y, M.model.step (.pair i j) e y ∧ r.Holds M.model y) ↔
      ∃ e', r.Holds M.model e' ∧ M.role .source e' (p i) ∧ M.role .goal e' (p j) := by
    constructor
    · rintro ⟨e', ⟨x, y, ⟨h1, h2⟩, h3, h4⟩, h5⟩
      rw [hp] at h1 h2
      subst h1 h2
      exact ⟨e', h5, h3, h4⟩
    · rintro ⟨e', h5, h3, h4⟩
      exact ⟨e', ⟨p i, p j, ⟨(hp _ _).2 rfl, (hp _ _).2 rfl⟩, h3, h4⟩, h5⟩
  unfold DiffHolds held
  cases a <;> simp only [sign, this]

/-- Taking `r` as the genus says more than the line `holds: r from from to to` ... -/
theorem genus_gives_held (M : WideModel) (e x y : M.Dom) (r : Term Wide) (h : r.Holds M.model e)
    (hx : M.role .source e x) (hy : M.role .goal e y) :
    DiffHolds M.model (held r .source .goal true) e := ⟨e, ⟨x, y, ⟨hx, hy⟩, hx, hy⟩, h⟩

/-- ... and strictly more. -/
theorem held_not_genus : ∃ (M : WideModel) (e : M.Dom) (r : Term Wide),
    DiffHolds M.model (held r .source .goal true) e ∧ ¬ r.Holds M.model e := by
  refine ⟨⟨Bool, fun _ _ x => x = true, fun _ e => e = true⟩, false, top.narrow (.base 0) top true, ?_, ?_⟩
  · exact ⟨true, ⟨true, true, ⟨rfl, rfl⟩, rfl, rfl⟩, trivial, true, rfl, trivial⟩
  · rintro ⟨_, _, h, _⟩; exact absurd (show false = true from h) (by decide)

/-- `holds` read as a further genus is only one more differentia set: two genera join by union. -/
def both {S : Type} (c d : Term S) : Term S := d.diffs.foldr (fun x g => g.add x) c

theorem both_holds {S : Type} (M : Model S) (c d : Term S) (x : M.Dom) :
    (both c d).Holds M x ↔ c.Holds M x ∧ d.Holds M x := by
  rw [holds_iff M d]
  unfold both
  generalize d.diffs = l
  induction l with
  | nil => simp
  | cons y l ih =>
    have : ((y :: l).foldr (fun x g => g.add x) c).Holds M x ↔
        (l.foldr (fun x g => g.add x) c).Holds M x ∧ DiffHolds M y x := Iff.rfl
    rw [this, ih]
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, c, b⟩, fun ⟨a, c, b⟩ => ⟨⟨a, b⟩, c⟩⟩

/-! ### Still out of reach: the same thing at two ends, a shared unnamed third, "at most one" -/

/-- A model of the two roles, with nothing at the third place and no base kinds. -/
abbrev plain (M : RoleModel) : WideModel where
  Dom := M.Dom
  role | .source => M.role .source | .goal => M.role .goal | .new => fun _ _ => False
  base _ _ := False

theorem morph_wide {N M : RoleModel} {f : N.Dom → M.Dom} (h : Morph N.model M.model f)
    (hp : ∀ i j e e', (plain M).step (.pair i j) (f e) e' →
      ∃ e'', (plain N).step (.pair i j) e e'' ∧ f e'' = e') : Morph (plain N).model (plain M).model f := by
  have fw : ∀ p a b, (plain N).role p a b → (plain M).role p (f a) (f b) := by
    intro p a b
    cases p
    · exact h.forth (.part .source) a b
    · exact h.forth (.part .goal) a b
    · exact id
  constructor
  · intro s a b k
    cases s with
    | part p => exact fw _ _ _ k
    | inst p => exact fw _ _ _ k
    | base n => exact k
    | pair i j =>
      obtain ⟨x, y, ⟨k1, k2⟩, k3, k4⟩ := k
      exact ⟨f x, f y, ⟨fw _ _ _ k1, fw _ _ _ k2⟩, fw .source _ _ k3, fw .goal _ _ k4⟩
  · intro s a b k
    cases s with
    | part p =>
      cases p
      · exact h.back (.part .source) a b k
      · exact h.back (.part .goal) a b k
      · exact k.elim
    | inst p =>
      cases p
      · exact h.back (.inst .source) a b k
      · exact h.back (.inst .goal) a b k
      · exact k.elim
    | base n => exact k.elim
    | pair i j => exact hp i j a b k

def WideSays (K : RoleModel → Prop) (P : ∀ M : RoleModel, M.Dom → Prop) (T : Term Wide) : Prop :=
  ∀ M, K M → ∀ x : M.Dom, T.Holds (plain M).model x ↔ P M x

theorem wide_blind {K : RoleModel → Prop} {P : ∀ M : RoleModel, M.Dom → Prop} {N M : RoleModel}
    {f : N.Dom → M.Dom} (h : Morph (plain N).model (plain M).model f) (kn : K N) (km : K M)
    (a : N.Dom) (hn : ¬ P N a) (hm : P M (f a)) :
    (¬ ∃ T, WideSays K P T) ∧ ¬ ∃ T, WideSays K (fun M x => ¬ P M x) T := by
  constructor
  · rintro ⟨T, hT⟩
    exact hn ((hT N kn a).1 ((h.holds T a).2 ((hT M km _).2 hm)))
  · rintro ⟨T, hT⟩
    exact (hT M km _).1 ((h.holds T a).1 ((hT N kn a).2 hn)) hm

theorem loop_unsayable_wide :
    (¬ ∃ T, WideSays Single Loop T) ∧ ¬ ∃ T, WideSays Single (fun M e => ¬ Loop M e) T := by
  refine wide_blind (N := square) (M := loop) (f := fold) (morph_wide (morph_two fold ?_ ?_ ?_) ?_) ?_ ?_
    (3 : Fin 6) ?_ ?_
  · intro r; cases r <;> decide +kernel
  · intro r; cases r <;> decide +kernel
  · intro r; cases r <;> decide +kernel
  · intro i j; cases i <;> cases j <;> decide +kernel
  · intro r; cases r <;> decide +kernel
  · intro r; cases r <;> decide +kernel
  · unfold Loop; decide +kernel
  · unfold Loop; decide +kernel

/-- So the third place is needed for verbs whose two ends meet in something new. -/
theorem meet_unsayable_wide :
    (¬ ∃ T, WideSays Single Meet T) ∧ ¬ ∃ T, WideSays Single (fun M e => ¬ Meet M e) T := by
  refine wide_blind (morph_wide halve_two ?_) ?_ ?_ (6 : Fin 12) not_meet_sheets meet_triangle
  · intro i j; cases i <;> cases j <;> decide +kernel
  · intro r; cases r <;> decide +kernel
  · intro r; cases r <;> decide +kernel

theorem one_goal_unsayable_wide : (¬ ∃ T, WideSays (fun _ => True) OneGoal T) ∧
    ¬ ∃ T, WideSays (fun _ => True) (fun M e => ¬ OneGoal M e) T := by
  refine wide_blind (N := twoGoals) (M := oneGoal) (f := join)
    (morph_wide (morph_two join ?_ ?_ ?_) ?_) trivial trivial (0 : Fin 4) ?_ ?_
  · intro r; cases r <;> decide +kernel
  · intro r; cases r <;> decide +kernel
  · intro r; cases r <;> decide +kernel
  · intro i j; cases i <;> cases j <;> decide +kernel
  · unfold OneGoal; decide +kernel
  · unfold OneGoal; decide +kernel

/-! ## Before and after

`pre` and `post` speak of other states than the one in which the verb is described. -/

/-- No term says in one state what holds in another. -/
theorem other_state_unsayable {S : Type} (s : S) (T : Term S) :
    ¬ ∀ R R' : S → Unit → Unit → Prop, T.Holds ⟨Unit, R⟩ () ↔ ∃ y, R' s () y := by
  intro h
  have h1 := (h (fun _ _ _ => True) (fun _ _ _ => True)).2 ⟨(), trivial⟩
  obtain ⟨_, h2⟩ := (h (fun _ _ _ => True) (fun _ _ _ => False)).1 h1
  exact h2

/-- Above the states: the same steps, each taken now, before or after the transition. -/
inductive Timed (S : Type) where
  | now (s : S)
  | pre (s : S)
  | post (s : S)
  deriving DecidableEq

/-- So contents with `pre` and `post` are unique as well, as concepts of the transition system. -/
instance {S : Type} [Alphabet S] : Alphabet (Timed S) where
  num | .now s => 3 * Alphabet.num s | .pre s => 3 * Alphabet.num s + 1 | .post s => 3 * Alphabet.num s + 2
  inj := by
    rintro (a | a | a) (b | b | b) h <;> simp only at h <;>
      first | exact congrArg _ (Alphabet.inj (by omega)) | (exfalso; omega)

example (s t : Term (Timed Wide)) : Concept.ofTerm s = Concept.ofTerm t ↔ Same s t :=
  Concept.ofTerm_eq_iff s t

def timed {S : Type} {D : Type} (now pre post : S → D → D → Prop) : Model (Timed S) where
  Dom := D
  step | .now s => now s | .pre s => pre s | .post s => post s

theorem post_sayable {S : Type} (s : S) {D : Type} (now pre post : S → D → D → Prop) (x : D) :
    (top.narrow (.post s) top true).Holds (timed now pre post) x ↔ ∃ y, post s x y := by
  simp [Holds, sign, timed]

end Cscl.Roles
