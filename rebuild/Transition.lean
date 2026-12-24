/-! Step 5: transitions as functors on the system of states, the guard, and the two top kinds. -/

set_option autoImplicit false

namespace Cscl.Transition

variable {α : Type}

/-! ## States and steps -/

/-- A state is a set of facts. -/
abbrev State (α : Type) := α → Prop

def Sub (s t : State α) : Prop := ∀ a, s a → t a

theorem Sub.rfl {s : State α} : Sub s s := fun _ h => h
theorem Sub.trans {s t u : State α} (h : Sub s t) (k : Sub t u) : Sub s u := fun a x => k a (h a x)
theorem Sub.antisymm {s t : State α} (h : Sub s t) (k : Sub t s) : s = t :=
  funext fun a => propext ⟨h a, k a⟩

/-- `v_x_pre`, `v_x_pos`, `v_x_neg`. -/
structure Rule (α : Type) where
  pre : State α
  pos : State α
  neg : State α

/-- `x_frame` on the left, `x_post` on the right. A fact in both `neg` and `pos` ends up true. -/
def step (r : Rule α) (s : State α) : State α := fun a => (s a ∧ ¬ r.neg a) ∨ r.pos a

/-- `step` is the least state obeying `x_post` and `x_frame`; the two laws alone only bound it
from below, and the closed world makes it exact. -/
theorem step_least (r : Rule α) (s : State α) :
    (∀ a, r.pos a → step r s a) ∧ (∀ a, s a → ¬ r.neg a → step r s a) ∧
    ∀ t : State α, (∀ a, r.pos a → t a) → (∀ a, s a → ¬ r.neg a → t a) → Sub (step r s) t :=
  ⟨fun _ h => .inr h, fun _ h k => .inl ⟨h, k⟩,
   fun _ hp hf a h => h.elim (fun x => hf a x.1 x.2) (hp a)⟩

theorem step_mono (r : Rule α) {s t : State α} (h : Sub s t) : Sub (step r s) (step r t) :=
  fun a x => x.imp (fun y => ⟨h a y.1, y.2⟩) id

/-- Facts are kept exactly when nothing present is removed without being added back. -/
theorem kept_iff (r : Rule α) (s : State α) :
    Sub s (step r s) ↔ ∀ a, s a → r.neg a → r.pos a := by
  constructor
  · intro h a hs hn; exact (h a hs).elim (fun x => absurd hn x.2) id
  · intro h a hs
    exact (Classical.em (r.neg a)).elim (fun hn => .inr (h a hs hn)) (fun hn => .inl ⟨hs, hn⟩)

/-- So a transition is not an arrow of the state system. -/
theorem not_inclusion : ∃ (r : Rule Unit) (s : State Unit),
    (∀ a, r.pre a → s a) ∧ ¬ Sub s (step r s) ∧ Sub (step r s) s ∧ s ≠ step r s := by
  refine ⟨⟨fun _ => True, fun _ => False, fun _ => True⟩, fun _ => True, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ => trivial
  · intro h; simpa [step] using h () trivial
  · exact fun _ _ => trivial
  · intro h; simpa [step] using congrFun h ()

/-- And it may be an arrow in neither direction. -/
theorem not_comparable : ∃ (r : Rule Bool) (s : State Bool),
    (∀ a, r.pre a → s a) ∧ ¬ Sub s (step r s) ∧ ¬ Sub (step r s) s := by
  refine ⟨⟨fun a => a = true, fun a => a = false, fun a => a = true⟩, fun a => a = true, ?_, ?_, ?_⟩
  · exact fun _ h => h
  · intro h; simpa [step] using h true rfl
  · intro h; simpa using h false (.inr rfl)

/-! ## Categories and functors -/

universe u v u' v'

structure Cat where
  Obj : Type u
  Hom : Obj → Obj → Type v
  one : (a : Obj) → Hom a a
  comp : {a b c : Obj} → Hom a b → Hom b c → Hom a c
  one_comp : ∀ {a b : Obj} (f : Hom a b), comp (one a) f = f
  comp_one : ∀ {a b : Obj} (f : Hom a b), comp f (one b) = f
  assoc : ∀ {a b c d : Obj} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    comp (comp f g) h = comp f (comp g h)

structure Fun (C : Cat.{u, v}) (D : Cat.{u', v'}) where
  obj : C.Obj → D.Obj
  map : {a b : C.Obj} → C.Hom a b → D.Hom (obj a) (obj b)
  map_one : ∀ a, map (C.one a) = D.one (obj a)
  map_comp : ∀ {a b c : C.Obj} (f : C.Hom a b) (g : C.Hom b c),
    map (C.comp f g) = D.comp (map f) (map g)

/-- The state system: states, with one arrow for each inclusion. -/
def states (α : Type) : Cat where
  Obj := State α
  Hom s t := PLift (Sub s t)
  one _ := ⟨Sub.rfl⟩
  comp f g := ⟨f.down.trans g.down⟩
  one_comp _ := rfl
  comp_one _ := rfl
  assoc _ _ _ := rfl

/-- One rule is a functor from the state system to itself. -/
def stepFun (r : Rule α) : Fun (states α) (states α) where
  obj := step r
  map f := ⟨step_mono r f.down⟩
  map_one _ := rfl
  map_comp _ _ := rfl

/-- The free category on one object with the rules as loops: sequences, in order of execution. -/
def sequences (ρ : Type) : Cat where
  Obj := Unit
  Hom _ _ := List ρ
  one _ := []
  comp xs ys := xs ++ ys
  one_comp _ := rfl
  comp_one xs := List.append_nil xs
  assoc xs ys zs := List.append_assoc xs ys zs

/-- A functor between state systems is a monotone map. -/
theorem fun_mono {β : Type} (F : Fun (states α) (states β)) (s t : State α) (h : Sub s t) :
    Sub (F.obj s) (F.obj t) := (F.map (a := s) (b := t) ⟨h⟩).down

/-- State systems and monotone maps, that is, the functors between them. -/
def systems : Cat where
  Obj := Type
  Hom α β := { f : State α → State β // ∀ s t, Sub s t → Sub (f s) (f t) }
  one _ := ⟨id, fun _ _ h => h⟩
  comp f g := ⟨g.1 ∘ f.1, fun _ _ h => g.2 _ _ (f.2 _ _ h)⟩
  one_comp _ := rfl
  comp_one _ := rfl
  assoc _ _ _ := rfl

def run : List (Rule α) → State α → State α
  | [], s => s
  | r :: rs, s => run rs (step r s)

theorem run_append (xs ys : List (Rule α)) (s : State α) :
    run (xs ++ ys) s = run ys (run xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons r rs ih => exact ih _

theorem run_mono (rs : List (Rule α)) : ∀ s t : State α, Sub s t → Sub (run rs s) (run rs t) := by
  induction rs with
  | nil => exact fun _ _ h => h
  | cons r rs ih => exact fun s t h => ih _ _ (step_mono r h)

/-- Ignoring `pre`, the transition system is a functor `sequences → systems`. -/
def runFun (α : Type) : Fun (sequences (Rule α)) systems where
  obj _ := α
  map rs := ⟨run rs, run_mono rs⟩
  map_one _ := rfl
  map_comp xs ys := Subtype.ext (funext fun s => run_append xs ys s)

/-! ## The guard `pre` -/

/-- `x_step`: the rule applies only where `pre` holds. -/
def Fires (r : Rule α) (s t : State α) : Prop := Sub r.pre s ∧ t = step r s

def Path : List (Rule α) → State α → State α → Prop
  | [], s, t => t = s
  | r :: rs, s, t => ∃ m, Fires r s m ∧ Path rs m t

/-- At most one result: a partial map. -/
def Partial {β : Type} (R : State α → State β → Prop) : Prop := ∀ s t t', R s t → R s t' → t = t'

/-- Larger states can do the same, with a larger result. -/
def Up {β : Type} (R : State α → State β → Prop) : Prop :=
  ∀ s s' t, Sub s s' → R s t → ∃ t', R s' t' ∧ Sub t t'

theorem fires_up (r : Rule α) : Up (Fires r) := by
  rintro s s' _ h ⟨hp, rfl⟩
  exact ⟨step r s', ⟨hp.trans h, rfl⟩, step_mono r h⟩

theorem path_append (xs ys : List (Rule α)) (s t : State α) :
    Path (xs ++ ys) s t ↔ ∃ m, Path xs s m ∧ Path ys m t := by
  induction xs generalizing s with
  | nil => exact ⟨fun h => ⟨s, rfl, h⟩, fun ⟨_, e, h⟩ => e ▸ h⟩
  | cons r rs ih =>
    constructor
    · rintro ⟨m, h, k⟩
      obtain ⟨n, a, b⟩ := (ih m).1 k
      exact ⟨n, ⟨m, h, a⟩, b⟩
    · rintro ⟨n, ⟨m, h, a⟩, b⟩
      exact ⟨m, h, (ih m).2 ⟨n, a, b⟩⟩

theorem path_partial (rs : List (Rule α)) : Partial (Path rs) := by
  induction rs with
  | nil => intro s t t' h k; exact h.trans k.symm
  | cons r rs ih =>
    rintro s t t' ⟨_, ⟨_, rfl⟩, k⟩ ⟨_, ⟨_, rfl⟩, k'⟩
    exact ih _ _ _ k k'

theorem path_up (rs : List (Rule α)) : Up (Path rs) := by
  induction rs with
  | nil => rintro s s' _ h rfl; exact ⟨s', rfl, h⟩
  | cons r rs ih =>
    rintro s s' t h ⟨m, f, k⟩
    obtain ⟨m', f', hm⟩ := fires_up r s s' m h f
    obtain ⟨t', k', ht⟩ := ih m m' t hm k
    exact ⟨t', ⟨m', f', k'⟩, ht⟩

/-- The guarded run is the plain run wherever it is defined. -/
theorem path_eq_run (rs : List (Rule α)) (s t : State α) (h : Path rs s t) : t = run rs s := by
  induction rs generalizing s with
  | nil => exact h
  | cons r rs ih => obtain ⟨_, ⟨_, rfl⟩, k⟩ := h; exact ih _ k

/-- State systems with partial maps. `good` is an extra property closed under composition. -/
def partials (good : {α β : Type} → (State α → State β → Prop) → Prop)
    (g1 : ∀ α : Type, good (fun s t : State α => t = s))
    (g2 : ∀ {α β γ : Type} (R : State α → State β → Prop) (S : State β → State γ → Prop),
      good R → good S → good (fun s u => ∃ m, R s m ∧ S m u)) : Cat where
  Obj := Type
  Hom α β := { R : State α → State β → Prop // Partial R ∧ good R }
  one α := ⟨fun s t => t = s, fun _ _ _ h k => h.trans k.symm, g1 α⟩
  comp R S := ⟨fun s u => ∃ m, R.1 s m ∧ S.1 m u,
    fun s t t' ⟨m, a, b⟩ ⟨m', a', b'⟩ => S.2.1 m t t' b (R.2.1 s m' m a' a ▸ b'),
    g2 _ _ R.2.2 S.2.2⟩
  one_comp _ := Subtype.ext <| funext fun s => funext fun _ => propext
    ⟨fun ⟨_, e, h⟩ => e ▸ h, fun h => ⟨s, rfl, h⟩⟩
  comp_one _ := Subtype.ext <| funext fun _ => funext fun t => propext
    ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨t, h, rfl⟩⟩
  assoc _ _ _ := Subtype.ext <| funext fun _ => funext fun _ => propext
    ⟨fun ⟨n, ⟨m, a, b⟩, c⟩ => ⟨m, a, n, b, c⟩, fun ⟨m, a, n, b, c⟩ => ⟨n, ⟨m, a, b⟩, c⟩⟩

def allPartial : Cat := partials (fun _ => True) (fun _ => trivial) (fun _ _ _ _ => trivial)

def upPartial : Cat := partials Up (fun _ => by rintro s s' _ h rfl; exact ⟨s', rfl, h⟩)
  (fun R S hR hS => by
    rintro s s' u h ⟨m, a, b⟩
    obtain ⟨m', a', hm⟩ := hR s s' m h a
    obtain ⟨u', b', hu⟩ := hS m m' u hm b
    exact ⟨u', ⟨m', a', b'⟩, hu⟩)

/-- With a guard without negation the functor survives, into partial maps that respect inclusion. -/
def pathFun (α : Type) : Fun (sequences (Rule α)) upPartial where
  obj _ := α
  map rs := ⟨Path rs, path_partial rs, path_up rs⟩
  map_one _ := rfl
  map_comp xs ys := Subtype.ext <| funext fun s => funext fun t => propext (path_append xs ys s t)

/-- Leaving the state alone when `pre` fails, instead of being undefined, breaks monotonicity. -/
theorem skip_not_mono : ∃ (r : Rule Bool) (f : State Bool → State Bool),
    (∀ s, Sub r.pre s → f s = step r s) ∧ (∀ s, ¬ Sub r.pre s → f s = s) ∧
    ∃ s t, Sub s t ∧ ¬ Sub (f s) (f t) := by
  -- `true` is the guard, `false` is removed
  let r : Rule Bool := ⟨fun a => a = true, fun _ => False, fun a => a = false⟩
  refine ⟨r, fun s a => (Sub r.pre s ∧ step r s a) ∨ (¬ Sub r.pre s ∧ s a), ?_, ?_,
    fun a => a = false, fun _ => True, fun _ _ => trivial, ?_⟩
  · intro s h; funext a; simp [h]
  · intro s h; funext a; simp [h]
  · intro h
    have := h false (.inr ⟨fun k => by simpa using k true rfl, rfl⟩)
    rcases this with ⟨_, x⟩ | ⟨x, _⟩
    · simp [step, r] at x
    · exact x fun _ _ => trivial

/-! ## A guard with negated facts -/

structure NRule (α : Type) extends Rule α where
  npre : State α

def NFires (r : NRule α) (s t : State α) : Prop :=
  Sub r.pre s ∧ (∀ a, r.npre a → ¬ s a) ∧ t = step r.toRule s

def NPath : List (NRule α) → State α → State α → Prop
  | [], s, t => t = s
  | r :: rs, s, t => ∃ m, NFires r s m ∧ NPath rs m t

/-- "Create `x`, given that `x` does not exist": enabled in the smaller state only. -/
theorem negated_guard_not_up : ∃ r : NRule Unit, ¬ Up (NFires r) := by
  refine ⟨⟨⟨fun _ => False, fun _ => True, fun _ => False⟩, fun _ => True⟩, fun h => ?_⟩
  obtain ⟨_, ⟨_, k, _⟩, _⟩ := h (fun _ => False) (fun _ => True) _ (fun _ h => h.elim)
    ⟨fun _ h => h, fun _ _ h => h, rfl⟩
  exact k () trivial trivial

/-- In general: a rule that fires somewhere and has a negated guard never respects inclusion. -/
theorem negated_guard_never_up (r : NRule α) (s t : State α) (h : NFires r s t) (a : α)
    (ha : r.npre a) : ¬ Up (NFires r) := by
  intro u
  obtain ⟨_, ⟨_, k, _⟩, _⟩ := u s (fun _ => True) t (fun _ _ => trivial) h
  exact k a ha trivial

theorem npath_append (xs ys : List (NRule α)) (s t : State α) :
    NPath (xs ++ ys) s t ↔ ∃ m, NPath xs s m ∧ NPath ys m t := by
  induction xs generalizing s with
  | nil => exact ⟨fun h => ⟨s, rfl, h⟩, fun ⟨_, e, h⟩ => e ▸ h⟩
  | cons r rs ih =>
    constructor
    · rintro ⟨m, h, k⟩
      obtain ⟨n, a, b⟩ := (ih m).1 k
      exact ⟨n, ⟨m, h, a⟩, b⟩
    · rintro ⟨n, ⟨m, h, a⟩, b⟩
      exact ⟨m, h, (ih m).2 ⟨n, a, b⟩⟩

theorem npath_partial (rs : List (NRule α)) : Partial (NPath rs) := by
  induction rs with
  | nil => intro s t t' h k; exact h.trans k.symm
  | cons r rs ih =>
    rintro s t t' ⟨_, ⟨_, _, rfl⟩, k⟩ ⟨_, ⟨_, _, rfl⟩, k'⟩
    exact ih _ _ _ k k'

/-- Sequences still compose: the functor survives, into partial maps that forget inclusion. -/
def npathFun (α : Type) : Fun (sequences (NRule α)) allPartial where
  obj _ := α
  map rs := ⟨NPath rs, npath_partial rs, trivial⟩
  map_one _ := rfl
  map_comp xs ys := Subtype.ext <| funext fun s => funext fun t => propext (npath_append xs ys s t)

/-! ### Repair: write "not a" as a fact of its own -/

/-- `(a, true)`: `a` holds; `(a, false)`: `a` does not hold. -/
def signed (s : State α) : State (α × Bool) := fun p => (p.2 = true ∧ s p.1) ∨ (p.2 = false ∧ ¬ s p.1)

def NRule.signed (r : NRule α) : Rule (α × Bool) where
  pre p := (p.2 = true ∧ r.pre p.1) ∨ (p.2 = false ∧ r.npre p.1)
  pos p := (p.2 = true ∧ r.pos p.1) ∨ (p.2 = false ∧ r.neg p.1 ∧ ¬ r.pos p.1)
  neg p := (p.2 = true ∧ r.neg p.1) ∨ (p.2 = false ∧ r.pos p.1)

/-- Negated guards become plain guards, with the same transitions. -/
theorem signed_fires (r : NRule α) (s t : State α) :
    NFires r s t → Fires r.signed (signed s) (signed t) := by
  rintro ⟨h1, h2, rfl⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b⟩ (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact .inl ⟨rfl, h1 a h⟩
    · exact .inr ⟨rfl, h2 a h⟩
  · funext ⟨a, b⟩
    apply propext
    by_cases hs : s a <;> by_cases hn : r.neg a <;> by_cases hp : r.pos a <;> cases b <;>
      simp [signed, step, NRule.signed, hs, hn, hp]

theorem signed_inj (s t : State α) (h : signed s = signed t) : s = t := by
  funext a; simpa [signed] using congrFun h (a, true)

theorem signed_fires_iff (r : NRule α) (s t : State α) :
    NFires r s t ↔ Fires r.signed (signed s) (signed t) := by
  refine ⟨signed_fires r s t, fun ⟨h, e⟩ => ?_⟩
  have h1 : Sub r.pre s := fun a x => by simpa [signed] using h (a, true) (.inl ⟨rfl, x⟩)
  have h2 : ∀ a, r.npre a → ¬ s a := fun a x => by
    simpa [signed] using h (a, false) (.inr ⟨rfl, x⟩)
  refine ⟨h1, h2, signed_inj _ _ (e.trans ?_)⟩
  exact (signed_fires r s _ ⟨h1, h2, rfl⟩).2.symm

/-- The price: between complete signed states inclusion is equality, so nothing is left to
respect. The order says something only for states that may leave a fact undecided. -/
theorem signed_flat (s t : State α) (h : Sub (signed s) (signed t)) : s = t := by
  funext a
  apply propext
  constructor
  · intro x; simpa [signed] using h (a, true) (.inl ⟨rfl, x⟩)
  · intro x
    exact Classical.byContradiction fun n => by
      have := h (a, false) (.inr ⟨rfl, n⟩); simp [signed] at this; exact this x

/-! ## `continuant` and `occurrent` -/

/-- A transition system: some states and arrows between them. -/
structure World (α : Type) where
  mem : State α → Prop
  arrow : State α → State α → Prop
  src : ∀ {s t}, arrow s t → mem s
  tgt : ∀ {s t}, arrow s t → mem t

/-- `always: exists self`; `e` is the fact "x exists". -/
def Continuant (W : World α) (e : α) : Prop := ∀ s, W.mem s → s e

/-- `sometime`: some arrow makes x exist, or some arrow makes it cease. -/
def Occurrent (W : World α) (e : α) : Prop :=
  ∃ s t, W.arrow s t ∧ ((¬ s e ∧ t e) ∨ (s e ∧ ¬ t e))

theorem exclusive (W : World α) (e : α) : ¬ (Continuant W e ∧ Occurrent W e) := by
  rintro ⟨c, s, t, h, ⟨a, _⟩ | ⟨_, b⟩⟩
  · exact a (c s (W.src h))
  · exact b (c t (W.tgt h))

/-- One state, existing thing, no arrow. -/
def still : World Unit := ⟨fun s => s = fun _ => True, fun _ _ => False, fun h => h.elim, fun h => h.elim⟩
/-- The same state, and an arrow to the empty one. -/
def ending : World Unit :=
  ⟨fun _ => True, fun s t => (s = fun _ => True) ∧ t = fun _ => False, fun _ => trivial, fun _ => trivial⟩
/-- The same states as `ending`, without its arrow. -/
def apart : World Unit := ⟨fun _ => True, fun _ _ => False, fun _ => trivial, fun _ => trivial⟩

/-- Neither can be read off one state. -/
theorem not_facts_of_a_state :
    (¬ ∃ P : State Unit → Prop, ∀ W s, W.mem s → (Continuant W () ↔ P s)) ∧
    (¬ ∃ P : State Unit → Prop, ∀ W s, W.mem s → (Occurrent W () ↔ P s)) := by
  constructor
  · rintro ⟨P, h⟩
    have c : Continuant still () := fun s e => by rw [show s = _ from e]; trivial
    have p := (h still _ rfl).1 c
    exact ((h ending (fun _ => True) trivial).2 p) (fun _ => False) trivial
  · rintro ⟨P, h⟩
    have o : Occurrent ending () := ⟨_, _, ⟨rfl, rfl⟩, .inr ⟨trivial, id⟩⟩
    have p := (h ending (fun _ => True) trivial).1 o
    obtain ⟨_, _, a, _⟩ := (h still _ rfl).2 p
    exact a

/-- `continuant` needs only the collection of states. -/
theorem continuant_by_states (W W' : World α) (e : α) (h : ∀ s, W.mem s ↔ W'.mem s) :
    Continuant W e ↔ Continuant W' e :=
  ⟨fun c s m => c s ((h s).2 m), fun c s m => c s ((h s).1 m)⟩

/-- `occurrent` needs the arrows themselves. -/
theorem occurrent_needs_arrows : (∀ s, ending.mem s ↔ apart.mem s) ∧
    Occurrent ending () ∧ ¬ Occurrent apart () :=
  ⟨fun _ => Iff.rfl, ⟨_, _, ⟨rfl, rfl⟩, .inr ⟨trivial, id⟩⟩, fun ⟨_, _, a, _⟩ => a⟩

/-- They do not cover everything: `apart` has a thing that is neither, and so does any world
where the thing never exists. -/
theorem not_exhaustive : ¬ Continuant apart () ∧ ¬ Occurrent apart () :=
  ⟨fun c => c (fun _ => False) trivial, fun ⟨_, _, a, _⟩ => a⟩

/-- Joined by arrows, in either direction. -/
inductive Joined (W : World α) (s : State α) : State α → Prop where
  | refl : Joined W s s
  | fwd {t u} : Joined W s t → W.arrow t u → Joined W s u
  | bwd {t u} : Joined W s t → W.arrow u t → Joined W s u

/-- In a connected world the only third case is a thing that never exists. -/
theorem three_cases (W : World α) (e : α) (conn : ∀ s t, W.mem s → W.mem t → Joined W s t) :
    Continuant W e ∨ Occurrent W e ∨ ∀ s, W.mem s → ¬ s e := by
  by_cases o : Occurrent W e
  · exact .inr (.inl o)
  have same : ∀ s t, W.arrow s t → (s e ↔ t e) := fun s t a =>
    ⟨fun x => Classical.byContradiction fun n => o ⟨s, t, a, .inr ⟨x, n⟩⟩,
     fun x => Classical.byContradiction fun n => o ⟨s, t, a, .inl ⟨n, x⟩⟩⟩
  have all : ∀ s t, Joined W s t → (s e ↔ t e) := by
    intro s t j
    induction j with
    | refl => exact Iff.rfl
    | fwd _ a ih => exact ih.trans (same _ _ a)
    | bwd _ a ih => exact ih.trans (same _ _ a).symm
  by_cases n : ∀ s, W.mem s → ¬ s e
  · exact .inr (.inr n)
  · refine .inl fun t ht => Classical.byContradiction fun x => n fun s hs y => ?_
    exact x ((all s t (conn s t hs ht)).1 y)

/-- The shape of `v_compute`, `v_design`, `v_execute`: pre "x does not exist", post "x exists".
Firing one makes x an occurrent, so x is not a continuant. -/
theorem created_is_not_continuant (W : World α) (r : NRule α) (e : α)
    (hn : r.npre e) (hp : r.pos e) (s t : State α) (a : W.arrow s t) (f : NFires r s t) :
    Occurrent W e ∧ ¬ Continuant W e := by
  have o : Occurrent W e := ⟨s, t, a, .inl ⟨f.2.1 e hn, by rw [f.2.2]; exact .inr hp⟩⟩
  exact ⟨o, fun c => exclusive W e ⟨c, o⟩⟩

end Cscl.Transition
