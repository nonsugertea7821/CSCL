import Meaning.Element

/-! What is outside is a category of its own. CSCL names some of its objects and morphisms and knows nothing else of them.
The names and the laws are those of category theory; each law is proved here and not assumed. -/

set_option autoImplicit false

namespace Cscl

/-- Objects, morphisms between them, an identity for each object and a composite of each two that meet. -/
structure Category (Ob : Type) where
  Hom : Ob → Ob → Type
  one : (a : Ob) → Hom a a
  comp : {a b c : Ob} → Hom a b → Hom b c → Hom a c
  one_comp : ∀ {a b : Ob} (f : Hom a b), comp (one a) f = f
  comp_one : ∀ {a b : Ob} (f : Hom a b), comp f (one b) = f
  assoc : ∀ {a b c d : Ob} (f : Hom a b) (g : Hom b c) (h : Hom c d), comp (comp f g) h = comp f (comp g h)

namespace Category
variable {Ob : Type} (C : Category Ob)

/-- `g` undoes `f`, on both sides. -/
def Undoes {a b : Ob} (f : C.Hom a b) (g : C.Hom b a) : Prop := C.comp f g = C.one a ∧ C.comp g f = C.one b
/-- Isomorphic: no morphism of the category tells the two apart. -/
def Iso (a b : Ob) : Prop := ∃ f : C.Hom a b, ∃ g, C.Undoes f g

/-- There is one identity. -/
theorem one_unique {a : Ob} (e : C.Hom a a) (h : ∀ f : C.Hom a a, C.comp e f = f) : e = C.one a :=
  (C.comp_one e).symm.trans (h _)

/-- There is one inverse. -/
theorem undo_unique {a b : Ob} {f : C.Hom a b} {g g' : C.Hom b a} (h : C.Undoes f g) (h' : C.Undoes f g') : g = g' := by
  rw [← C.comp_one g, ← h'.1, ← C.assoc, h.2, C.one_comp]

theorem iso_refl (a : Ob) : C.Iso a a := ⟨C.one a, C.one a, C.one_comp _, C.one_comp _⟩
theorem iso_symm {a b : Ob} : C.Iso a b → C.Iso b a | ⟨f, g, h⟩ => ⟨g, f, h.2, h.1⟩

theorem undoes_comp {a b c : Ob} {f : C.Hom a b} {g : C.Hom b a} {f' : C.Hom b c} {g' : C.Hom c b}
    (h : C.Undoes f g) (h' : C.Undoes f' g') : C.Undoes (C.comp f f') (C.comp g' g) := by
  constructor
  · rw [C.assoc, ← C.assoc f' g' g, h'.1, C.one_comp, h.1]
  · rw [C.assoc, ← C.assoc g f f', h.2, C.one_comp, h'.2]

theorem iso_trans {a b c : Ob} : C.Iso a b → C.Iso b c → C.Iso a c
  | ⟨_, _, h⟩, ⟨_, _, h'⟩ => ⟨_, _, C.undoes_comp h h'⟩

/-- An automorphism: an isomorphism of an object with itself. -/
def Auto (a : Ob) := { p : C.Hom a a × C.Hom a a // C.Undoes p.1 p.2 }

/-! The automorphisms of an object are a group. -/
def Auto.one (a : Ob) : C.Auto a := ⟨(C.one a, C.one a), C.one_comp _, C.one_comp _⟩
def Auto.comp {a : Ob} (p q : C.Auto a) : C.Auto a := ⟨(C.comp p.1.1 q.1.1, C.comp q.1.2 p.1.2), C.undoes_comp p.2 q.2⟩
def Auto.undo {a : Ob} (p : C.Auto a) : C.Auto a := ⟨(p.1.2, p.1.1), p.2.2, p.2.1⟩

theorem Auto.one_comp {a : Ob} (p : C.Auto a) : Auto.comp C (Auto.one C a) p = p :=
  Subtype.ext (Prod.ext (C.one_comp _) (C.comp_one _))
theorem Auto.assoc {a : Ob} (p q r : C.Auto a) : Auto.comp C (Auto.comp C p q) r = Auto.comp C p (Auto.comp C q r) :=
  Subtype.ext (Prod.ext (C.assoc _ _ _) (C.assoc _ _ _).symm)
theorem Auto.undo_comp {a : Ob} (p : C.Auto a) : Auto.comp C (Auto.undo C p) p = Auto.one C a :=
  Subtype.ext (Prod.ext p.2.2 p.2.2)

/-- A way to turn morphisms into `a` into morphisms into `b` that agrees with composing. -/
structure Natural (a b : Ob) where
  at' : (x : Ob) → C.Hom x a → C.Hom x b
  agrees : ∀ {x y : Ob} (f : C.Hom x y) (g : C.Hom y a), at' x (C.comp f g) = C.comp f (at' y g)

/-- Yoneda: such a way is composing with one morphism from `a` to `b`. -/
theorem yoneda {a b : Ob} (t : C.Natural a b) (x : Ob) (f : C.Hom x a) : t.at' x f = C.comp f (t.at' a (C.one a)) := by
  rw [← t.agrees, C.comp_one]

/-- An object is told by the morphisms into it: if they match, both ways, the objects are isomorphic. -/
theorem told_by_morphisms {a b : Ob} (t : C.Natural a b) (u : C.Natural b a)
    (h : ∀ x f, u.at' x (t.at' x f) = f) (h' : ∀ x f, t.at' x (u.at' x f) = f) : C.Iso a b :=
  ⟨t.at' a (C.one a), u.at' b (C.one b), by rw [← C.yoneda u, h], by rw [← C.yoneda t, h']⟩

end Category

/-- A functor keeps identities and composites. -/
structure Functor {Ob Ob' : Type} (C : Category Ob) (D : Category Ob') where
  ob : Ob → Ob'
  hom : {a b : Ob} → C.Hom a b → D.Hom (ob a) (ob b)
  one : ∀ a, hom (C.one a) = D.one (ob a)
  comp : ∀ {a b c : Ob} (f : C.Hom a b) (g : C.Hom b c), hom (C.comp f g) = D.comp (hom f) (hom g)

/-- What is isomorphic stays so under a functor. -/
theorem Functor.iso {Ob Ob' : Type} {C : Category Ob} {D : Category Ob'} (F : Functor C D) {a b : Ob} :
    C.Iso a b → D.Iso (F.ob a) (F.ob b)
  | ⟨f, g, h, h'⟩ => ⟨F.hom f, F.hom g, by rw [← F.comp, h, F.one], by rw [← F.comp, h', F.one]⟩

/-! ## The category outside

An object is a kind of element; a morphism from one to another is a relation that holds only between them. -/

def outside : Category (Element → Prop) where
  Hom a b := { r : Element → Element → Prop // ∀ x y, r x y → a x ∧ b y }
  one a := ⟨fun x y => x = y ∧ a x, fun _ _ h => ⟨h.2, h.1 ▸ h.2⟩⟩
  comp f g := ⟨fun x z => ∃ y, f.1 x y ∧ g.1 y z, fun _ _ ⟨_, h, h'⟩ => ⟨(f.2 _ _ h).1, (g.2 _ _ h').2⟩⟩
  one_comp f := Subtype.ext <| funext fun x => funext fun _ => propext
    ⟨fun ⟨_, ⟨h, _⟩, h'⟩ => h ▸ h', fun h => ⟨x, ⟨rfl, (f.2 _ _ h).1⟩, h⟩⟩
  comp_one f := Subtype.ext <| funext fun _ => funext fun y => propext
    ⟨fun ⟨_, h, h', _⟩ => h' ▸ h, fun h => ⟨y, h, rfl, (f.2 _ _ h).2⟩⟩
  assoc _ _ _ := Subtype.ext <| funext fun _ => funext fun _ => propext
    ⟨fun ⟨z, ⟨y, h, h'⟩, k⟩ => ⟨y, h, z, h', k⟩, fun ⟨y, h, z, h', k⟩ => ⟨z, ⟨y, h, h'⟩, k⟩⟩

/-- A differentia inside a differentia, `a { f(b { g(c) }) }`, is the composite of the two morphisms. -/
theorem nested {a b c : Element → Prop} (f : outside.Hom a b) (g : outside.Hom b c) (d : Element → Prop) (x : Element) :
    (∃ y, f.1 x y ∧ ∃ z, g.1 y z ∧ d z) ↔ ∃ z, (outside.comp f g).1 x z ∧ d z :=
  ⟨fun ⟨y, h, z, h', k⟩ => ⟨z, ⟨y, h, h'⟩, k⟩, fun ⟨z, ⟨y, h, h'⟩, k⟩ => ⟨y, h, z, h', k⟩⟩

/-- Two objects by different names have no element in common. -/
theorem objects_apart {n m : Nat} (h : n ≠ m) (x : Element) : object n x → ¬ object m x :=
  fun hn hm => h (Option.some.inj (hn.symm.trans hm))

end Cscl
