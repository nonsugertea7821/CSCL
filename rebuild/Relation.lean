/-! Step 3 test: is a relation identified by the laws it satisfies? -/

set_option autoImplicit false

namespace Cscl.Relation

abbrev Rel (D : Type) := D → D → Prop

/-- What the laws may mention besides the relation itself.
`vis` : the domain of the right end is visible from the domain of the left end.
`anc` : the ancestor relation built from `extends`. -/
structure Frame (D : Type) where
  ex : D → Prop
  same : Rel D
  cont : D → Prop
  occ : D → Prop
  vis : Rel D
  anc : Rel D

/-- Laws with the relation left as a hole. The last group is not stated today. -/
inductive Law where
  | asym | trans | antisym | endExists | reflEx | selfEx | layered | isAncestor
  | occCont | contCont | cotrans
  deriving DecidableEq

def Law.sem {D : Type} (F : Frame D) (R : Rel D) : Law → Prop
  | asym => ∀ a b, R a b → ¬ R b a
  | trans => ∀ a b c, R a c → R c b → R a b
  | antisym => ∀ a b, R a b → R b a → F.same a b
  | endExists => ∀ a b, F.ex a → R a b → F.ex b
  | reflEx => ∀ a, F.ex a → R a a
  | selfEx => ∀ a, R a a → F.ex a
  | layered => ∀ a b, R a b → F.vis a b
  | isAncestor => ∀ a b, R a b ↔ F.anc a b
  | occCont => ∀ a b, R a b → F.occ a ∧ F.cont b
  | contCont => ∀ a b, R a b → F.cont a ∧ F.cont b
  | cotrans => ∀ a b c, R a b → R a c ∨ R c b

/-- `exists` is unary and equals `same a a`, so it is not listed. -/
inductive Name where
  | above | refer | depend | part | after | involve | same
  deriving DecidableEq

/-- Laws whose only relation from `base` is the named one (plus `exists` and `same`). -/
def core : Name → List Law
  | .above => [.asym, .trans]
  | .after => [.asym, .trans]
  | .part => [.antisym, .trans]
  | .depend => [.endExists]
  | .involve => [.endExists]
  | .refer => []
  | .same => [.reflEx, .selfEx]

/-- `core` plus the laws tying a relation to the definition graph (`syntax`). -/
def today : Name → List Law
  | .above => [.asym, .trans, .isAncestor]
  | .refer => [.layered]
  | n => core n

def Sat {D : Type} (F : Frame D) (R : Rel D) (ls : List Law) : Prop :=
  ∀ l ∈ ls, l.sem F R

/-! ## Which relations share a profile -/

theorem core_shared (m n : Name) : core m = core n ↔
    m = n ∨ (m = .above ∧ n = .after) ∨ (m = .after ∧ n = .above) ∨
    (m = .depend ∧ n = .involve) ∨ (m = .involve ∧ n = .depend) := by
  cases m <;> cases n <;> decide

theorem today_shared (m n : Name) : today m = today n ↔
    m = n ∨ (m = .depend ∧ n = .involve) ∨ (m = .involve ∧ n = .depend) := by
  cases m <;> cases n <;> decide

/-- Whatever satisfies the laws of `after` also satisfies those of `part`. -/
theorem after_laws_give_part_laws {D : Type} (F : Frame D) (R : Rel D)
    (h : Sat F R (today .after)) : Sat F R (today .part) := by
  have ha : Law.asym.sem F R := h _ (by decide)
  have ht : Law.trans.sem F R := h _ (by decide)
  intro l hl
  simp [today, core] at hl
  rcases hl with rfl | rfl
  · intro a b x y; exact absurd y (ha a b x)
  · exact ht

/-- The empty relation satisfies all of today's laws but those of `above` and `same`;
so different lists alone never force different relations. -/
theorem empty_satisfies {D : Type} (F : Frame D) (n : Name) (h : n ≠ .same) (h' : n ≠ .above) :
    Sat F (fun _ _ => False) (today n) := by
  intro l hl
  cases n <;> simp [today, core] at hl h h' <;> (try rcases hl with rfl | rfl) <;>
    (try subst hl) <;> simp [Law.sem]

/-! ## Laws fix a kind, not a relation -/

def pull {D : Type} (f : D → D) (R : Rel D) : Rel D := fun a b => R (f a) (f b)

def Frame.pull {D : Type} (f : D → D) (F : Frame D) : Frame D where
  ex a := F.ex (f a)
  same a b := F.same (f a) (f b)
  cont a := F.cont (f a)
  occ a := F.occ (f a)
  vis a b := F.vis (f a) (f b)
  anc a b := F.anc (f a) (f b)

/-- A law in any language: it may not depend on which element is which. -/
def Invariant {D : Type} (p : Frame D → Rel D → Prop) : Prop :=
  ∀ f g : D → D, (∀ a, f (g a) = a) → (∀ a, g (f a) = a) →
    ∀ F R, p F R → p (F.pull f) (pull f R)

theorem Law.invariant {D : Type} (l : Law) : Invariant (D := D) (fun F R => l.sem F R) := by
  intro f g fg _ F R h
  cases l
  case asym => exact fun a b => h _ _
  case trans => exact fun a b c => h _ _ _
  case antisym => exact fun a b => h _ _
  case endExists => exact fun a b => h _ _
  case reflEx => exact fun a => h _
  case selfEx => exact fun a => h _
  case layered => exact fun a b => h _ _
  case isAncestor => exact fun a b => h _ _
  case occCont => exact fun a b => h _ _
  case contCont => exact fun a b => h _ _
  case cotrans => exact fun a b c => h _ _ _

/-- If a symmetry of the frame moves `R`, another relation satisfies exactly the same laws,
whatever laws are added. -/
theorem no_laws_pin {D : Type} (F : Frame D) (R : Rel D) (f g : D → D)
    (fg : ∀ a, f (g a) = a) (gf : ∀ a, g (f a) = a)
    (sym : F.pull f = F) (moved : pull f R ≠ R) :
    ∃ S : Rel D, S ≠ R ∧ ∀ p, Invariant p → (p F R ↔ p F S) := by
  refine ⟨pull f R, moved, fun p hp => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := hp f g fg gf F R h
    rwa [sym] at this
  · have h2 := hp g f gf fg F (pull f R) h
    have e1 : pull g (pull f R) = R := by funext a b; simp [pull, fg]
    have e2 : F.pull g = F := by
      have : (F.pull f).pull g = F := by simp [Frame.pull, fg]
      rwa [sym] at this
    rwa [e1, e2] at h2

/-- Two elements, both existing, nothing else told apart. -/
def two : Frame (Fin 2) := ⟨fun _ => True, Eq, fun _ => True, fun _ => False, fun _ _ => True, fun _ _ => False⟩
def up : Rel (Fin 2) := fun a b => a = 1 ∧ b = 0
def down : Rel (Fin 2) := fun a b => a = 0 ∧ b = 1

/-- One structure, two different relations, the same laws under every invariant law. -/
theorem two_relations_same_laws : up ≠ down ∧
    Sat two up (today .after) ∧ Sat two down (today .after) ∧
    ∀ p, Invariant p → (p two up ↔ p two down) := by
  have hne : up ≠ down := by
    intro h; have := congrFun (congrFun h 1) 0; simp [up, down] at this
  have hu : Sat two up (today .after) := by
    intro l hl
    simp [today, core] at hl
    rcases hl with rfl | rfl
    · intro a b h k; simp [up] at h k; omega
    · intro a b c h k; simp [up] at h k; omega
  have e : pull Fin.rev up = down := by
    funext a b; simp only [pull, up, down, eq_iff_iff]
    revert a b; decide
  have e' : pull Fin.rev down = up := by
    funext a b; simp only [pull, up, down, eq_iff_iff]
    revert a b; decide
  have key : ∀ p, Invariant p → (p two up ↔ p two down) := by
    intro p hp
    have r := hp Fin.rev Fin.rev Fin.rev_rev Fin.rev_rev two
    have s : two.pull Fin.rev = two := by
      simp only [Frame.pull, two, Frame.mk.injEq, true_and, and_true]
      funext a b; simp
    rw [s] at r
    exact ⟨fun h => e ▸ r up h, fun h => e' ▸ r down h⟩
  exact ⟨hne, hu, fun l hl => (key _ l.invariant).1 (hu l hl), key⟩

/-- Taking relations with the same laws as one concept is wrong: no single relation obeying the
laws can contain both of these. -/
theorem merge_impossible : ¬ ∃ R : Rel (Fin 2),
    Law.asym.sem two R ∧ (∀ a b, up a b → R a b) ∧ (∀ a b, down a b → R a b) := by
  rintro ⟨R, h, hu, hd⟩
  exact h 1 0 (hu 1 0 ⟨rfl, rfl⟩) (hd 0 1 ⟨rfl, rfl⟩)

/-- A law does pin its relation when it is a definition by the rest of the frame. -/
theorem definition_pins {D : Type} (F : Frame D) (R S : Rel D)
    (hR : Law.isAncestor.sem F R) (hS : Law.isAncestor.sem F S) : R = S := by
  funext a b; exact propext ((hR a b).trans (hS a b).symm)

/-- The laws of `same` leave room for a `same` that joins different elements. -/
theorem same_laws_allow_non_identity :
    Sat two (fun _ _ => True) (today .same) ∧ Sat two Eq (today .same) ∧
    (fun _ _ => True : Rel (Fin 2)) ≠ Eq := by
  refine ⟨?_, ?_, ?_⟩
  · intro l hl; simp [today, core] at hl; rcases hl with rfl | rfl <;> simp [Law.sem, two]
  · intro l hl; simp [today, core] at hl; rcases hl with rfl | rfl <;> simp [Law.sem, two]
  · intro h; have := congrFun (congrFun h 0) 1; simp at this

/-! ## Separating `depend` and `involve` by the kinds of their ends -/

/-- `0` is an occurrent, `1` and `2` are continuants. -/
def kinds : Frame (Fin 3) :=
  ⟨fun _ => True, Eq, fun a => a ≠ 0, fun a => a = 0, fun _ _ => True, fun _ _ => False⟩
def quality : Rel (Fin 3) := fun a b => a = 1 ∧ b = 2
def takesPart : Rel (Fin 3) := fun a b => a = 0 ∧ b = 1

def involveNew : List Law := [.endExists, .occCont]
def dependNew : List Law := [.endExists, .contCont]

/-- Each new list has a nonempty model that the other list rejects. -/
theorem typed_ends_separate :
    (Sat kinds quality dependNew ∧ ¬ Sat kinds quality involveNew) ∧
    (Sat kinds takesPart involveNew ∧ ¬ Sat kinds takesPart dependNew) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro l hl; simp [dependNew] at hl
    rcases hl with rfl | rfl <;> simp +contextual [Law.sem, kinds, quality]
  · intro h; have := (h .occCont (by decide) 1 2 ⟨rfl, rfl⟩).1; simp [kinds] at this
  · intro l hl; simp [involveNew] at hl
    rcases hl with rfl | rfl <;> simp +contextual [Law.sem, kinds, takesPart]
  · intro h; have := (h .contCont (by decide) 0 1 ⟨rfl, rfl⟩).1; simp [kinds] at this

/-- With both lists typed and the kinds exclusive, no pair is in both relations. -/
theorem typed_ends_disjoint {D : Type} (F : Frame D) (dep inv : Rel D)
    (excl : ∀ a, F.cont a → F.occ a → False)
    (hd : Sat F dep dependNew) (hi : Sat F inv involveNew) (a b : D) :
    ¬ (dep a b ∧ inv a b) := fun ⟨x, y⟩ =>
  excl a (hd .contCont (by decide) a b x).1 (hi .occCont (by decide) a b y).1

/-- Typing only `involve` separates one way: its laws still imply those of `depend`. -/
theorem involve_typed_alone {D : Type} (F : Frame D) (R : Rel D)
    (h : Sat F R involveNew) : Sat F R (today .depend) := by
  intro l hl; simp [today, core] at hl; subst hl; exact h _ (by decide)

/-- `v_trigger` makes an occurrent depend on something, so `depend` cannot be typed as above. -/
theorem trigger_breaks_typing {D : Type} (F : Frame D) (dep : Rel D)
    (excl : ∀ a, F.cont a → F.occ a → False) (hd : Law.contCont.sem F dep)
    (a b : D) (hb : F.occ b) (h : dep b a) : False := excl b (hd b a h).1 hb

/-! ## The two uses of `after` -/

/-- `v_level`: neither comes after the other. -/
def Level {D : Type} (R : Rel D) (a b : D) : Prop := ¬ R a b ∧ ¬ R b a

/-- `v_level` is an equivalence exactly when the extra law `cotrans` holds. -/
theorem level_trans_iff {D : Type} (F : Frame D) (R : Rel D) (h : Sat F R (today .after)) :
    (∀ a b c, Level R a c → Level R c b → Level R a b) ↔ Law.cotrans.sem F R := by
  have ha : Law.asym.sem F R := h _ (by decide)
  have ht : Law.trans.sem F R := h _ (by decide)
  constructor
  · intro L a b c hab
    refine Classical.byContradiction fun hn => ?_
    have n1 : ¬ R a c := fun x => hn (.inl x)
    have n2 : ¬ R c b := fun x => hn (.inr x)
    exact (L a b c ⟨n1, fun x => n2 (ht c b a x hab)⟩
      ⟨n2, fun x => n1 (ht a c b hab x)⟩).1 hab
  · intro C a b c h1 h2
    exact ⟨fun x => (C a b c x).elim h1.1 h2.1, fun x => (C b a c x).elim h2.2 h1.2⟩

/-- Order by a measured value has the extra law. -/
theorem magnitude_cotrans {D : Type} (F : Frame D) (size : D → Nat) :
    Sat F (fun a b => size b < size a) [.asym, .trans, .cotrans] := by
  intro l hl; simp at hl
  rcases hl with rfl | rfl | rfl
  · intro a b h k; exact absurd h (Nat.lt_asymm k)
  · intro a b c h k; exact Nat.lt_trans k h
  · intro a b c h; show size c < size a ∨ size b < size c; have : size b < size a := h; omega

/-- `1` comes after `0`; `2` is unrelated: a parallel run, or a thing of another domain. -/
def parallel : Rel (Fin 3) := fun a b => a = 1 ∧ b = 0

/-- Temporal order with a parallel run obeys today's laws and fails the extra one;
"level" then joins `1`-`2` and `2`-`0` but not `1`-`0`. -/
theorem parallel_not_magnitude : Sat kinds parallel (today .after) ∧
    ¬ Law.cotrans.sem kinds parallel ∧
    Level parallel 1 2 ∧ Level parallel 2 0 ∧ ¬ Level parallel 1 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro l hl; simp [today, core] at hl
    rcases hl with rfl | rfl
    · intro a b h k; simp [parallel] at h k; omega
    · intro a b c h k; simp [parallel] at h k; omega
  · intro h; have := h 1 0 2 ⟨rfl, rfl⟩; simp [parallel] at this
  all_goals simp [Level, parallel]

/-- One relation cannot serve both uses on things that have both a size and a time: if some
pair is ordered oppositely, no asymmetric relation contains both orders. -/
theorem one_after_two_uses {D : Type} (F : Frame D) (size time : D → Nat) (a b : D)
    (hs : size b < size a) (ht : time a < time b) :
    ¬ ∃ R : Rel D, Law.asym.sem F R ∧
      (∀ x y, size y < size x → R x y) ∧ (∀ x y, time y < time x → R x y) :=
  fun ⟨_, h, h1, h2⟩ => h a b (h1 a b hs) (h2 b a ht)

/-- On separate domains one `after` can hold both orders and keep today's laws. -/
theorem separate_domains_ok {D : Type} (F : Frame D) (A : D → Prop) (R S : Rel D)
    (hR : Sat F R (today .after)) (hS : Sat F S (today .after))
    (inA : ∀ a b, R a b → A a ∧ A b) (outA : ∀ a b, S a b → ¬ A a ∧ ¬ A b) :
    Sat F (fun a b => R a b ∨ S a b) (today .after) := by
  have ra : Law.asym.sem F R := hR _ (by decide)
  have rt : Law.trans.sem F R := hR _ (by decide)
  have sa : Law.asym.sem F S := hS _ (by decide)
  have st : Law.trans.sem F S := hS _ (by decide)
  intro l hl; simp [today, core] at hl
  rcases hl with rfl | rfl
  · rintro a b (h | h) (k | k)
    · exact ra a b h k
    · exact (outA b a k).1 (inA a b h).2
    · exact (outA a b h).2 (inA b a k).1
    · exact sa a b h k
  · rintro a b c (h | h) (k | k)
    · exact .inl (rt a b c h k)
    · exact absurd (inA a c h).2 (outA c b k).1
    · exact absurd (inA c b k).1 (outA a c h).2
    · exact .inr (st a b c h k)

/-- But then things of the two domains are always "level" with each other. -/
theorem separate_domains_level {D : Type} (A : D → Prop) (R S : Rel D)
    (inA : ∀ a b, R a b → A a ∧ A b) (outA : ∀ a b, S a b → ¬ A a ∧ ¬ A b)
    (a b : D) (ha : A a) (hb : ¬ A b) : Level (fun a b => R a b ∨ S a b) a b :=
  ⟨fun h => h.elim (fun x => hb (inA a b x).2) (fun x => (outA a b x).1 ha),
   fun h => h.elim (fun x => hb (inA b a x).1) (fun x => (outA b a x).2 ha)⟩

/-- `same` read as `v_level` is reflexive everywhere, so by "same a a gives exists a"
everything exists. -/
theorem same_as_level_makes_all_exist {D : Type} (F : Frame D) (R : Rel D)
    (h : Law.asym.sem F R) (hs : Sat F (Level R) (today .same)) (a : D) : F.ex a :=
  hs .selfEx (by decide) a ⟨fun x => h a a x x, fun x => h a a x x⟩

end Cscl.Relation
