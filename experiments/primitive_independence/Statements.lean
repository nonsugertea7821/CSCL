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

theorem ex_definable (m : Model) (h : T m) (a : Fin 2) : m.ex a = m.same a a := sorry

/-- `x` is not a function of the other primitives among models of `T`. -/
def Independent {β γ : Type} (others : Model → β) (x : Model → γ) : Prop :=
  ∃ m n : Model, T m ∧ T n ∧ others m = others n ∧ x m ≠ x n

theorem same_independent : Independent (fun m => (m.ex, m.above, m.refer, m.depend, m.part, m.after, m.involve)) Model.same := sorry
theorem above_independent : Independent (fun m => (m.ex, m.same, m.refer, m.depend, m.part, m.after, m.involve)) Model.above := sorry
theorem refer_independent : Independent (fun m => (m.ex, m.same, m.above, m.depend, m.part, m.after, m.involve)) Model.refer := sorry
theorem depend_independent : Independent (fun m => (m.ex, m.same, m.above, m.refer, m.part, m.after, m.involve)) Model.depend := sorry
theorem part_independent : Independent (fun m => (m.ex, m.same, m.above, m.refer, m.depend, m.after, m.involve)) Model.part := sorry
theorem after_independent : Independent (fun m => (m.ex, m.same, m.above, m.refer, m.depend, m.part, m.involve)) Model.after := sorry
theorem involve_independent : Independent (fun m => (m.ex, m.same, m.above, m.refer, m.depend, m.part, m.after)) Model.involve := sorry

theorem above_after_swap (m : Model) (h : T m) : T { m with above := m.after, after := m.above } := sorry
theorem depend_involve_swap (m : Model) (h : T m) : T { m with depend := m.involve, involve := m.depend } := sorry
