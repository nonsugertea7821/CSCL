/-!
Core: a concept is a finite set of differentiae; the empty set is the top concept.

* `Term` is what is written: a genus narrowed by one differentia. Order and repetition show.
* `Concept` is the one definition: a term in normal form. Equal content is equality (`Concept.ext`).
* A differentia is (relation, own end, target, affirmed or denied). Relation and target are
  concepts themselves, so "same" has to hold at every depth (`Term.Same`).
* The meaning is a formula with "and", "there is", "not" over one three-place atom `link e x y`:
  `e` is a relation instance from `x` to `y`. Relation instances are members of the domain,
  because relations are concepts.
-/

set_option autoImplicit false

namespace Cscl

/-- The end of the relation at which the described thing stands. -/
inductive End where
  | source
  | goal
  deriving DecidableEq, Repr

/-- `affirm`: there is such a relation to such a target. Otherwise: there is none. -/
structure Differentia (α : Type) where
  rel : α
  own : End
  target : α
  affirm : Bool
  deriving DecidableEq, Repr

def Differentia.map {α β : Type} (f : α → β) (x : Differentia α) : Differentia β :=
  ⟨f x.rel, x.own, f x.target, x.affirm⟩

inductive Term where
  | top : Term
  | narrow (genus rel : Term) (own : End) (target : Term) (affirm : Bool) : Term
  deriving DecidableEq, Repr

namespace Term

/-! ## Written terms -/

def add (g : Term) (x : Differentia Term) : Term := narrow g x.rel x.own x.target x.affirm

def differentiae : Term → List (Differentia Term)
  | top => []
  | narrow g r e t a => ⟨r, e, t, a⟩ :: g.differentiae

@[simp] theorem differentiae_add (g : Term) (x : Differentia Term) :
    (g.add x).differentiae = x :: g.differentiae := rfl

/-- Same content: order and repetition of narrowing do not count, at any depth. -/
inductive Same : Term → Term → Prop where
  | refl (c) : Same c c
  | symm {c d} : Same c d → Same d c
  | trans {c d e} : Same c d → Same d e → Same c e
  | congr {g g' r r' t t'} (e a) : Same g g' → Same r r' → Same t t' →
      Same (narrow g r e t a) (narrow g' r' e t' a)
  | swap (g x y) : Same ((add g x).add y) ((add g y).add x)
  | dup (g x) : Same ((add g x).add x) (add g x)

/-! ## A total order on terms, by an injective code -/

def tag : End → Bool → Nat
  | .source, false => 1
  | .source, true => 2
  | .goal, false => 3
  | .goal, true => 4

def code : Term → List Nat
  | top => [0]
  | narrow g r e t a => tag e a :: (g.code ++ (r.code ++ t.code))

theorem code_prefix (c : Term) : ∀ (d : Term) (u v : List Nat),
    c.code ++ u = d.code ++ v → c = d ∧ u = v := by
  induction c with
  | top =>
    intro d u v h
    cases d with
    | top => simpa [code] using h
    | narrow g r e t a => cases e <;> cases a <;> simp [code, tag] at h
  | narrow g r e t a ihg ihr iht =>
    intro d u v h
    cases d with
    | top => cases e <;> cases a <;> simp [code, tag] at h
    | narrow g' r' e' t' a' =>
      simp only [code, List.cons_append, List.append_assoc, List.cons.injEq] at h
      obtain ⟨h0, h1⟩ := h
      obtain ⟨rfl, h2⟩ := ihg _ _ _ h1
      obtain ⟨rfl, h3⟩ := ihr _ _ _ h2
      obtain ⟨rfl, h4⟩ := iht _ _ _ h3
      refine ⟨?_, h4⟩
      cases e <;> cases a <;> cases e' <;> cases a' <;> simp [tag] at h0 ⊢

def key (x : Differentia Term) : List Nat := (add top x).code

theorem key_inj {x y : Differentia Term} (h : key x = key y) : x = y := by
  have := (code_prefix (add top x) (add top y) [] [] (by simpa [key] using h)).1
  cases x; cases y; simpa [add] using this

theorem key_total {x y : Differentia Term} (h : x ≠ y) (h' : ¬ key x < key y) : key y < key x := by
  rcases List.le_iff_lt_or_eq.mp (List.not_lt.mp h') with h1 | h1
  · exact h1
  · exact absurd (key_inj h1).symm h

/-! ## Normal form -/

/-- Put a differentia at its place; do nothing if it is there already. -/
def insert (x : Differentia Term) : Term → Term
  | top => add top x
  | narrow g r e t a =>
    if x = ⟨r, e, t, a⟩ then narrow g r e t a
    else if key ⟨r, e, t, a⟩ < key x then (narrow g r e t a).add x
    else narrow (insert x g) r e t a

def normalise : Term → Term
  | top => top
  | narrow g r e t a => insert ⟨r.normalise, e, t.normalise, a⟩ g.normalise

/-- Differentiae strictly ordered, at every depth. -/
def Canon : Term → Prop
  | top => True
  | narrow g r e t a =>
    g.Canon ∧ r.Canon ∧ t.Canon ∧ ∀ y ∈ g.differentiae, key y < key ⟨r, e, t, a⟩

theorem mem_insert (x y : Differentia Term) (g : Term) :
    y ∈ (insert x g).differentiae ↔ y = x ∨ y ∈ g.differentiae := by
  induction g with
  | top => simp [insert, differentiae]
  | narrow g r e t a ih _ _ =>
    unfold insert
    split
    · next h => subst h; simp [differentiae]
    · split
      · simp [differentiae]
      · simp only [differentiae, List.mem_cons, ih]
        constructor <;> rintro (h | h | h) <;> simp [h]

theorem canon_insert {x : Differentia Term} (hr : x.rel.Canon) (ht : x.target.Canon) {g : Term}
    (hg : g.Canon) : (insert x g).Canon := by
  induction g with
  | top => exact ⟨trivial, hr, ht, by simp [differentiae]⟩
  | narrow g r e t a ih _ _ =>
    obtain ⟨h1, h2, h3, h4⟩ := hg
    unfold insert
    split
    · exact ⟨h1, h2, h3, h4⟩
    · next hne =>
      split
      · next hlt =>
        refine ⟨⟨h1, h2, h3, h4⟩, hr, ht, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hlt
        · exact List.lt_trans (h4 y hy) hlt
      · next hlt =>
        refine ⟨ih h1, h2, h3, ?_⟩
        intro y hy
        rcases (mem_insert x y g).mp hy with rfl | hy
        · exact key_total (Ne.symm hne) hlt
        · exact h4 y hy

theorem canon_normalise (c : Term) : c.normalise.Canon := by
  induction c with
  | top => trivial
  | narrow g r e t a ihg ihr iht => exact canon_insert ihr iht ihg

/-- A normal form is determined by the set of its differentiae. -/
theorem canon_ext {c : Term} (hc : c.Canon) : ∀ {d : Term}, d.Canon →
    (∀ x, x ∈ c.differentiae ↔ x ∈ d.differentiae) → c = d := by
  induction c with
  | top =>
    intro d _ h
    cases d with
    | top => rfl
    | narrow g r e t a => exact absurd ((h _).mpr (List.mem_cons_self ..)) (by simp [differentiae])
  | narrow g r e t a ih _ _ =>
    intro d hd h
    cases d with
    | top => exact absurd ((h _).mp (List.mem_cons_self ..)) (by simp [differentiae])
    | narrow g' r' e' t' a' =>
      obtain ⟨h1, _, _, h4⟩ := hc
      obtain ⟨h1', _, _, h4'⟩ := hd
      have heq : (⟨r, e, t, a⟩ : Differentia Term) = ⟨r', e', t', a'⟩ := by
        rcases List.mem_cons.mp ((h _).mp (List.mem_cons_self ..)) with h5 | h5
        · exact h5
        · rcases List.mem_cons.mp ((h _).mpr (List.mem_cons_self ..)) with h6 | h6
          · exact h6.symm
          · exact absurd (List.lt_trans (h4' _ h5) (h4 _ h6)) (List.lt_irrefl _)
      have hrest : g = g' := by
        apply ih h1 h1'
        intro x
        have hx := h x
        simp only [differentiae, List.mem_cons, ← heq] at hx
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

theorem mem_normalise (y : Differentia Term) (c : Term) :
    y ∈ c.normalise.differentiae ↔ ∃ x ∈ c.differentiae, x.map normalise = y := by
  induction c with
  | top => simp [normalise, differentiae]
  | narrow g r e t a ih _ _ =>
    simp only [normalise, mem_insert, ih, differentiae, List.mem_cons, exists_eq_or_imp,
      Differentia.map, eq_comm]

theorem normalise_canon {c : Term} (hc : c.Canon) : c.normalise = c := by
  induction c with
  | top => rfl
  | narrow g r e t a ihg ihr iht =>
    have ⟨h1, h2, h3, _⟩ := hc
    apply canon_ext (canon_normalise _) hc
    intro x
    simp only [normalise, ihg h1, ihr h2, iht h3, mem_insert, differentiae, List.mem_cons]

theorem canon_iff (c : Term) : c.Canon ↔ c.normalise = c :=
  ⟨normalise_canon, fun h => h ▸ canon_normalise c⟩

instance (c : Term) : Decidable c.Canon := decidable_of_iff _ (canon_iff c).symm

theorem normalise_idem (c : Term) : c.normalise.normalise = c.normalise :=
  normalise_canon (canon_normalise c)

theorem same_insert (x : Differentia Term) (g : Term) : Same (add g x) (insert x g) := by
  induction g with
  | top => exact .refl _
  | narrow g r e t a ih _ _ =>
    unfold insert
    split
    · next h => subst h; exact .dup g ⟨r, e, t, a⟩
    · split
      · exact .refl _
      · exact .trans (.swap g ⟨r, e, t, a⟩ x) (.congr e a ih (.refl _) (.refl _))

/-- Normalising never leaves the content. -/
theorem same_normalise (c : Term) : Same c c.normalise := by
  induction c with
  | top => exact .refl _
  | narrow g r e t a ihg ihr iht =>
    exact .trans (.congr e a ihg ihr iht)
      (same_insert ⟨r.normalise, e, t.normalise, a⟩ g.normalise)

/-- Sound and complete: the normal forms agree exactly when the content is the same. -/
theorem same_iff_normalise (c d : Term) : Same c d ↔ c.normalise = d.normalise := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | congr e a _ _ _ h1 h2 h3 => simp only [normalise, h1, h2, h3]
    | swap g x y =>
      apply canon_ext (canon_normalise _) (canon_normalise _)
      intro z
      simp only [mem_normalise, differentiae_add, List.mem_cons, exists_eq_or_imp]
      constructor <;> rintro (h | h | h) <;> simp [h]
    | dup g x =>
      apply canon_ext (canon_normalise _) (canon_normalise _)
      intro z
      simp [mem_normalise]
  · intro h
    exact .trans (same_normalise c) (h ▸ (same_normalise d).symm)

instance (c d : Term) : Decidable (Same c d) := decidable_of_iff _ (same_iff_normalise c d).symm

/-- Differentiae agree when own end and sign are equal and relation and target have same content. -/
def SameDiff (x y : Differentia Term) : Prop :=
  Same x.rel y.rel ∧ x.own = y.own ∧ Same x.target y.target ∧ x.affirm = y.affirm

theorem sameDiff_iff (x y : Differentia Term) :
    SameDiff x y ↔ x.map normalise = y.map normalise := by
  simp [SameDiff, Differentia.map, same_iff_normalise]

/-- `Same` is hereditary set equality: each differentia of one side has its equal on the other. -/
theorem same_iff_sets (c d : Term) : Same c d ↔
    (∀ x ∈ c.differentiae, ∃ y ∈ d.differentiae, SameDiff x y) ∧
    (∀ y ∈ d.differentiae, ∃ x ∈ c.differentiae, SameDiff x y) := by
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

/-! ## Concepts -/

/-- The one definition of a concept. -/
def Concept : Type := { t : Term // t.Canon }

namespace Concept

instance : DecidableEq Concept := inferInstanceAs (DecidableEq { t : Term // t.Canon })

/-- The concept that a written term denotes. -/
def ofTerm (t : Term) : Concept := ⟨t.normalise, t.canon_normalise⟩

/-- Same content iff equal concept. -/
theorem ofTerm_eq_iff (s t : Term) : ofTerm s = ofTerm t ↔ Term.Same s t :=
  Subtype.ext_iff.trans (Term.same_iff_normalise s t).symm

theorem ofTerm_val (c : Concept) : ofTerm c.val = c := Subtype.ext (Term.normalise_canon c.property)

def top : Concept := ⟨.top, trivial⟩

def narrow (g : Concept) (x : Differentia Concept) : Concept :=
  ⟨Term.insert (x.map Subtype.val) g.val, Term.canon_insert x.rel.property x.target.property g.property⟩

def differentiaeOf : (t : Term) → t.Canon → List (Differentia Concept)
  | .top, _ => []
  | .narrow g r e t a, h => ⟨⟨r, h.2.1⟩, e, ⟨t, h.2.2.1⟩, a⟩ :: differentiaeOf g h.1

def differentiae (c : Concept) : List (Differentia Concept) := differentiaeOf c.val c.property

theorem val_inj {x y : Differentia Concept} : x.map Subtype.val = y.map Subtype.val ↔ x = y := by
  have hv (a b : Concept) : a.val = b.val ↔ a = b := Subtype.ext_iff.symm
  cases x; cases y
  simp [Differentia.map, hv]

theorem map_differentiaeOf (t : Term) (h : t.Canon) :
    (differentiaeOf t h).map (·.map Subtype.val) = t.differentiae := by
  induction t with
  | top => rfl
  | narrow g r e t a ih _ _ =>
    rw [differentiaeOf, List.map_cons, ih]; rfl

theorem mem_val (c : Concept) (x : Differentia Concept) :
    x.map Subtype.val ∈ c.val.differentiae ↔ x ∈ c.differentiae := by
  rw [← map_differentiaeOf c.val c.property, List.mem_map]
  exact ⟨fun ⟨y, hy, h⟩ => val_inj.mp h ▸ hy, fun h => ⟨x, h, rfl⟩⟩

theorem exists_of_mem_val {c : Concept} {y : Differentia Term} (h : y ∈ c.val.differentiae) :
    ∃ x ∈ c.differentiae, x.map Subtype.val = y := by
  rwa [← map_differentiaeOf c.val c.property, List.mem_map] at h

/-- Uniqueness: a concept is nothing but the set of its differentiae. -/
theorem ext {c d : Concept} : c = d ↔ ∀ x, x ∈ c.differentiae ↔ x ∈ d.differentiae := by
  refine ⟨fun h _ => h ▸ Iff.rfl, fun h => Subtype.ext (Term.canon_ext c.property d.property ?_)⟩
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := exists_of_mem_val hy
    exact (mem_val d x).mpr ((h x).mp hx)
  · intro hy
    obtain ⟨x, hx, rfl⟩ := exists_of_mem_val hy
    exact (mem_val c x).mpr ((h x).mpr hx)

@[simp] theorem not_mem_top (x : Differentia Concept) : x ∉ top.differentiae := by
  simp [top, differentiae, differentiaeOf]

@[simp] theorem mem_narrow (g : Concept) (x y : Differentia Concept) :
    y ∈ (narrow g x).differentiae ↔ y = x ∨ y ∈ g.differentiae := by
  rw [← mem_val, ← mem_val]
  exact (Term.mem_insert _ _ _).trans (or_congr val_inj Iff.rfl)

/-- The order of narrowing makes no difference. -/
theorem narrow_comm (g : Concept) (x y : Differentia Concept) :
    (g.narrow x).narrow y = (g.narrow y).narrow x := by
  rw [ext]; intro z; simp only [mem_narrow]
  constructor <;> rintro (h | h | h) <;> simp [h]

theorem narrow_of_mem {g : Concept} {x : Differentia Concept} (h : x ∈ g.differentiae) :
    g.narrow x = g := by
  rw [ext]; intro z; rw [mem_narrow]
  exact ⟨fun h' => h'.elim (· ▸ h) id, .inr⟩

/-- Narrow a genus by each differentia of a list. -/
def narrowAll (g : Concept) (l : List (Differentia Concept)) : Concept :=
  l.foldr (fun x c => c.narrow x) g

@[simp] theorem mem_narrowAll (g : Concept) (l : List (Differentia Concept))
    (y : Differentia Concept) :
    y ∈ (narrowAll g l).differentiae ↔ y ∈ l ∨ y ∈ g.differentiae := by
  induction l with
  | nil => simp [narrowAll]
  | cons x l ih => simp only [narrowAll, List.foldr_cons, mem_narrow, List.mem_cons, or_assoc]
                   exact or_congr Iff.rfl ih

theorem narrowAll_differentiae (c : Concept) : narrowAll top c.differentiae = c := by
  rw [ext]; intro z; simp

/-! ## Order of concepts -/

/-- `Below c d`: the content of `c` includes the content of `d`. -/
def Below (c d : Concept) : Prop := ∀ x ∈ d.differentiae, x ∈ c.differentiae

instance (c d : Concept) : Decidable (Below c d) :=
  inferInstanceAs (Decidable (∀ x ∈ d.differentiae, x ∈ c.differentiae))

theorem Below.refl (c : Concept) : Below c c := fun _ h => h
theorem Below.trans {c d e : Concept} (h : Below c d) (h' : Below d e) : Below c e :=
  fun x hx => h x (h' x hx)
theorem Below.antisymm {c d : Concept} (h : Below c d) (h' : Below d c) : c = d :=
  ext.mpr fun x => ⟨h' x, h x⟩
theorem below_top (c : Concept) : Below c top := fun x hx => absurd hx (not_mem_top x)
theorem narrow_below (g : Concept) (x : Differentia Concept) : Below (g.narrow x) g :=
  fun _ h => (mem_narrow ..).mpr (.inr h)

theorem inherits {c d : Concept} (h : Below c d) : ∀ x ∈ d.differentiae, x ∈ c.differentiae := h

/-- Derivation by steps of narrowing, as a genus is written. -/
inductive Derived : Concept → Concept → Prop where
  | refl (c) : Derived c c
  | step {g d} (x) : Derived g d → Derived (narrow g x) d

/-- Inclusion of content is the same thing as derivation by narrowing. -/
theorem below_iff_derived (c d : Concept) : Below c d ↔ Derived c d := by
  constructor
  · intro h
    have : c = narrowAll d c.differentiae := by
      rw [ext]; intro z; rw [mem_narrowAll]
      exact ⟨.inl, fun h' => h'.elim id (h z)⟩
    rw [this]
    generalize c.differentiae = l
    induction l with
    | nil => exact .refl d
    | cons x l ih => exact .step x ih
  · intro h
    induction h with
    | refl => exact .refl _
    | step x _ ih => exact (narrow_below _ x).trans ih

/-- The shared part of two concepts. -/
def common (c d : Concept) : Concept :=
  narrowAll top (c.differentiae.filter fun x => decide (x ∈ d.differentiae))

theorem mem_common (c d : Concept) (x : Differentia Concept) :
    x ∈ (common c d).differentiae ↔ x ∈ c.differentiae ∧ x ∈ d.differentiae := by
  simp [common]

theorem common_in_both (c d : Concept) : Below c (common c d) ∧ Below d (common c d) :=
  ⟨fun x h => ((mem_common c d x).mp h).1, fun x h => ((mem_common c d x).mp h).2⟩

/-- The shared part is the lowest concept above both. -/
theorem common_least {c d e : Concept} (hc : Below c e) (hd : Below d e) : Below (common c d) e :=
  fun x h => (mem_common c d x).mpr ⟨hc x h, hd x h⟩

/-! ## Consistency -/

/-- A denial clashes with an affirmation at the same end whose relation and target are each below
the denied ones. -/
def clash (x y : Differentia Concept) : Bool :=
  !x.affirm && y.affirm && decide (x.own = y.own) && decide (Below y.rel x.rel) &&
    decide (Below y.target x.target)

def consistent (c : Concept) : Bool :=
  c.differentiae.all fun x => c.differentiae.all fun y => !clash x y

/-- A consistent concept never sits below an inconsistent one. -/
theorem consistent_above {c d : Concept} (h : Below c d) (hc : c.consistent = true) :
    d.consistent = true := by
  simp only [consistent, List.all_eq_true] at hc ⊢
  intro x hx y hy
  exact hc x (inherits h x hx) y (inherits h y hy)

end Concept

/-! ## Meaning -/

/-- `link e x y`: `e` is a relation instance from `x` to `y`. This is the only primitive. -/
structure Model where
  Dom : Type
  link : Dom → Dom → Dom → Prop

/-- Exactly "and", "there is", "not" over the atoms. Variables count binders outwards.
`thing i` is always true: it is the top concept, the empty conjunction. -/
inductive Formula where
  | thing (i : Nat)
  | link (e x y : Nat)
  | and (p q : Formula)
  | ex (p : Formula)
  | not (p : Formula)

def push {α : Type} (a : α) (v : Nat → α) : Nat → α
  | 0 => a
  | n + 1 => v n

def Formula.holds (M : Model) : (Nat → M.Dom) → Formula → Prop
  | _, thing _ => True
  | v, link e x y => M.link (v e) (v x) (v y)
  | v, and p q => p.holds M v ∧ q.holds M v
  | v, ex p => ∃ a, p.holds M (push a v)
  | v, not p => ¬ p.holds M v

def Formula.linkAt : End → (e self other : Nat) → Formula
  | .source, e, self, other => link e self other
  | .goal, e, self, other => link e other self

def Model.linkAt (M : Model) : End → (e self other : M.Dom) → Prop
  | .source, e, self, other => M.link e self other
  | .goal, e, self, other => M.link e other self

def Formula.sign : Bool → Formula → Formula
  | true, p => p
  | false, p => not p

def sign : Bool → Prop → Prop
  | true, p => p
  | false, p => ¬ p

namespace Term

/-- The formula of a term about variable `i`:
genus and (not) there are `e`, `y` with `rel e`, `e` between `i` and `y`, and `target y`. -/
def formula : Term → Nat → Formula
  | top, i => .thing i
  | narrow g r e t a, i =>
    .and (g.formula i) (.sign a
      (.ex (.ex (.and (r.formula 1) (.and (.linkAt e 1 (i + 2) 0) (t.formula 0))))))

/-- The same meaning written directly in Lean. -/
def Holds (M : Model) : Term → M.Dom → Prop
  | top, _ => True
  | narrow g r e t a, x =>
    g.Holds M x ∧ sign a (∃ i y, r.Holds M i ∧ M.linkAt e i x y ∧ t.Holds M y)

theorem formula_holds (M : Model) (c : Term) : ∀ (v : Nat → M.Dom) (i : Nat),
    (c.formula i).holds M v ↔ c.Holds M (v i) := by
  induction c with
  | top => intro v i; exact Iff.rfl
  | narrow g r e t a ihg ihr iht =>
    intro v i
    cases e <;> cases a <;>
      simp only [formula, Holds, Formula.holds, Formula.sign, sign, Formula.linkAt, Model.linkAt,
        ihg, ihr, iht, push]

def DiffHolds (M : Model) (d : Differentia Term) (x : M.Dom) : Prop :=
  sign d.affirm (∃ i y, d.rel.Holds M i ∧ M.linkAt d.own i x y ∧ d.target.Holds M y)

/-- A term holds of a thing exactly when each of its differentiae does. -/
theorem holds_iff (M : Model) (c : Term) (x : M.Dom) :
    c.Holds M x ↔ ∀ d ∈ c.differentiae, DiffHolds M d x := by
  induction c with
  | top => simp [Holds, differentiae]
  | narrow g r e t a ih _ _ =>
    simp only [Holds, ih, differentiae, List.mem_cons, forall_eq_or_imp]
    exact and_comm

/-- Normalising preserves meaning. -/
theorem normalise_holds (M : Model) (c : Term) : ∀ x, c.normalise.Holds M x ↔ c.Holds M x := by
  induction c with
  | top => intro x; exact Iff.rfl
  | narrow g r e t a ihg ihr iht =>
    intro x
    rw [normalise, holds_iff]
    simp only [mem_insert, forall_eq_or_imp]
    rw [← holds_iff, ihg]
    simp only [DiffHolds, Holds, ihr, iht]
    exact and_comm

/-- Same content, same meaning. -/
theorem same_holds {c d : Term} (h : Same c d) (M : Model) (x : M.Dom) :
    c.Holds M x ↔ d.Holds M x := by
  rw [← normalise_holds M c, ← normalise_holds M d, (same_iff_normalise c d).mp h]

end Term

namespace Concept

/-- `x` is an instance of `c` in `M`. -/
def Holds (M : Model) (c : Concept) (x : M.Dom) : Prop := c.val.Holds M x

/-- Every instance of `c` is an instance of `d`, in every model. -/
def Entails (c d : Concept) : Prop := ∀ (M : Model) (x : M.Dom), c.Holds M x → d.Holds M x

/-- The instances are those of the formula, written with "and", "there is", "not". -/
theorem holds_iff_formula (M : Model) (c : Concept) (v : Nat → M.Dom) :
    c.Holds M (v 0) ↔ (c.val.formula 0).holds M v := (c.val.formula_holds M v 0).symm

theorem ofTerm_holds (M : Model) (t : Term) (x : M.Dom) : (ofTerm t).Holds M x ↔ t.Holds M x :=
  t.normalise_holds M x

theorem holds_iff (M : Model) (c : Concept) (x : M.Dom) : c.Holds M x ↔
    ∀ d ∈ c.differentiae,
      sign d.affirm (∃ i y, d.rel.Holds M i ∧ M.linkAt d.own i x y ∧ d.target.Holds M y) := by
  refine (c.val.holds_iff M x).trans ⟨fun h d hd => h _ ((mem_val c d).mpr hd), fun h d hd => ?_⟩
  obtain ⟨d', hd', rfl⟩ := exists_of_mem_val hd
  exact h d' hd'

@[simp] theorem holds_top (M : Model) (x : M.Dom) : top.Holds M x := trivial

@[simp] theorem holds_narrow (M : Model) (g : Concept) (d : Differentia Concept) (x : M.Dom) :
    (g.narrow d).Holds M x ↔ g.Holds M x ∧
      sign d.affirm (∃ i y, d.rel.Holds M i ∧ M.linkAt d.own i x y ∧ d.target.Holds M y) := by
  rw [holds_iff, holds_iff M g]
  simp only [mem_narrow, forall_eq_or_imp]
  exact and_comm

/-- More content, fewer instances. -/
theorem below_entails {c d : Concept} (h : Below c d) : Entails c d := by
  intro M x hx
  rw [holds_iff] at hx ⊢
  exact fun y hy => hx y (h y hy)

/-- An inconsistent concept has no instance in any model. -/
theorem inconsistent_empty {c : Concept} (h : c.consistent = false) (M : Model) (x : M.Dom) :
    ¬ c.Holds M x := by
  intro hx
  rw [holds_iff] at hx
  have : ∃ a ∈ c.differentiae, ∃ b ∈ c.differentiae, clash a b = true := by
    simpa [consistent] using h
  obtain ⟨a, ha, b, hb, hab⟩ := this
  simp only [clash, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hab
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hab
  have hna := hx a ha
  have hpb := hx b hb
  rw [h1] at hna
  rw [h2] at hpb
  obtain ⟨i, y, hi, hl, hy⟩ := hpb
  exact hna ⟨i, y, below_entails h4 M i hi, h3 ▸ hl, below_entails h5 M y hy⟩

/-! ## The converse fails: equal meaning does not give equal content

All examples use `top` as the relation, but the proofs never look inside the relation. -/

/-- Something at `own` end of some relation to a `t`. -/
def linked (own : End) (t : Concept) : Concept := top.narrow ⟨top, own, t, true⟩

/-- The meaning is not trivial: a model separates `top` from a narrowed concept. -/
theorem top_not_entails : ¬ Entails top (linked .source top) := by
  intro h
  have := h ⟨Unit, fun _ _ _ => False⟩ () trivial
  simp [linked, sign, Model.linkAt] at this

/-- A narrower target entails the wider one, yet the content is not included. -/
theorem entails_not_below : ∃ c d : Concept, c.consistent = true ∧ d.consistent = true ∧
    Entails c d ∧ ¬ Below c d := by
  refine ⟨linked .source (linked .source top), linked .source top, by decide, by decide, ?_,
    by decide⟩
  intro M x h
  simp only [linked, holds_narrow, holds_top, sign, true_and] at h ⊢
  obtain ⟨i, y, h1, _⟩ := h
  exact ⟨i, y, h1, trivial⟩

/-- A differentia implied by another one gives a second concept with the same meaning. -/
theorem redundant_same_meaning : ∃ c d : Concept, c.consistent = true ∧ d.consistent = true ∧
    c ≠ d ∧ ∀ (M : Model) (x : M.Dom), c.Holds M x ↔ d.Holds M x := by
  refine ⟨linked .source (linked .source top),
    (linked .source (linked .source top)).narrow ⟨top, .source, top, true⟩,
    by decide, by decide, by decide, ?_⟩
  intro M x
  simp only [linked, holds_narrow, holds_top, sign, true_and]
  constructor
  · intro h
    exact ⟨h, h.imp fun _ => Exists.imp fun _ h' => ⟨h'.1, trivial⟩⟩
  · exact fun h => h.1

/-- Even with one differentia each, meaning does not fix content: the target of a relation
always stands at its goal, so saying so adds content but no meaning. -/
theorem converse_end_same_meaning : ∃ c d : Concept, c.consistent = true ∧ d.consistent = true ∧
    c.differentiae.length = 1 ∧ d.differentiae.length = 1 ∧
    c ≠ d ∧ (∃ (M : Model) (x : M.Dom), c.Holds M x) ∧
    ∀ (M : Model) (x : M.Dom), c.Holds M x ↔ d.Holds M x := by
  refine ⟨linked .source top, linked .source (linked .goal top),
    by decide, by decide, by decide, by decide, by decide,
    ⟨⟨Unit, fun _ _ _ => True⟩, (), by simp [linked, sign, Model.linkAt]⟩, ?_⟩
  intro M x
  simp only [linked, holds_narrow, holds_top, sign, true_and, Model.linkAt, and_true]
  exact ⟨fun ⟨i, y, h⟩ => ⟨i, y, h, i, x, h⟩, fun ⟨i, y, h, _⟩ => ⟨i, y, h⟩⟩

/-- `consistent` does not find every concept without instances: here the clash is in the target. -/
theorem consistent_but_empty : ∃ c : Concept, c.consistent = true ∧
    ∀ (M : Model) (x : M.Dom), ¬ c.Holds M x := by
  refine ⟨linked .source ((linked .source top).narrow ⟨top, .source, top, false⟩), by decide, ?_⟩
  intro M x h
  simp only [linked, holds_narrow, holds_top, sign, true_and] at h
  obtain ⟨_, _, _, h1, h2⟩ := h
  exact h2 h1

end Concept
end Cscl
