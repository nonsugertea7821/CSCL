set_option autoImplicit false

structure Model where
  ex : Fin 2 → Bool
  same : Fin 2 → Fin 2 → Bool
  above : Fin 2 → Fin 2 → Bool
  refer : Fin 2 → Fin 2 → Bool
  depend : Fin 2 → Fin 2 → Bool
  part : Fin 2 → Fin 2 → Bool
  after : Fin 2 → Fin 2 → Bool
  involve : Fin 2 → Fin 2 → Bool

/-- The ten laws that mention only primitive relations. -/
def T (m : Model) : Prop :=
  (∀ a b, m.above a b = true → m.above b a = false) ∧
  (∀ a b c, m.above a b = true → m.above b c = true → m.above a c = true) ∧
  (∀ a b, m.after a b = true → m.after b a = false) ∧
  (∀ a b c, m.after a c = true → m.after c b = true → m.after a b = true) ∧
  (∀ a b, m.part a b = true → m.part b a = true → m.same a b = true) ∧
  (∀ a b c, m.part a c = true → m.part c b = true → m.part a b = true) ∧
  (∀ a b, m.ex a = true → m.depend a b = true → m.ex b = true) ∧
  (∀ a b, m.ex a = true → m.involve a b = true → m.ex b = true) ∧
  (∀ a, m.ex a = true → m.same a a = true) ∧
  (∀ a, m.same a a = true → m.ex a = true)

theorem ex_definable (m : Model) (h : T m) (a : Fin 2) : m.ex a = m.same a a := by
  obtain ⟨_, _, _, _, _, _, _, _, h9, h10⟩ := h
  have f := h9 a; have g := h10 a
  cases hx : m.ex a <;> cases hs : m.same a a <;> simp_all

/-- `x` is not a function of the other primitives among models of `T`. -/
def Independent {β γ : Type} (others : Model → β) (x : Model → γ) : Prop :=
  ∃ m n : Model, T m ∧ T n ∧ others m = others n ∧ x m ≠ x n

def none2 : Fin 2 → Fin 2 → Bool := fun _ _ => false
/-- One pair `(0, 1)`. -/
def one : Fin 2 → Fin 2 → Bool := fun a b => a == 0 && b == 1
def empty : Model := ⟨fun _ => false, none2, none2, none2, none2, none2, none2, none2⟩

theorem T_empty : T empty := by simp [T, empty, none2]

theorem pick {r : Fin 2 → Fin 2 → Bool} (h : r = one) : none2 ≠ r := by
  intro e; subst h; exact Bool.noConfusion (congrFun (congrFun e 0) 1)

local macro "witness" w:term : tactic =>
  `(tactic| exact ⟨empty, $w, T_empty, by unfold T empty none2 one; decide, rfl, pick rfl⟩)

theorem same_independent : Independent (fun m => (m.ex, m.above, m.refer, m.depend, m.part, m.after, m.involve)) Model.same := by
  witness { empty with same := one }
theorem above_independent : Independent (fun m => (m.ex, m.same, m.refer, m.depend, m.part, m.after, m.involve)) Model.above := by
  witness { empty with above := one }
theorem refer_independent : Independent (fun m => (m.ex, m.same, m.above, m.depend, m.part, m.after, m.involve)) Model.refer := by
  witness { empty with refer := one }
theorem depend_independent : Independent (fun m => (m.ex, m.same, m.above, m.refer, m.part, m.after, m.involve)) Model.depend := by
  witness { empty with depend := one }
theorem part_independent : Independent (fun m => (m.ex, m.same, m.above, m.refer, m.depend, m.after, m.involve)) Model.part := by
  witness { empty with part := one }
theorem after_independent : Independent (fun m => (m.ex, m.same, m.above, m.refer, m.depend, m.part, m.involve)) Model.after := by
  witness { empty with after := one }
theorem involve_independent : Independent (fun m => (m.ex, m.same, m.above, m.refer, m.depend, m.part, m.after)) Model.involve := by
  witness { empty with involve := one }

theorem above_after_swap (m : Model) (h : T m) : T { m with above := m.after, after := m.above } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨h3, fun a b c x y => h4 a c b x y, h1, fun a b c x y => h2 a c b x y, h5, h6, h7, h8, h9, h10⟩
theorem depend_involve_swap (m : Model) (h : T m) : T { m with depend := m.involve, involve := m.depend } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h8, h7, h9, h10⟩
