/-! #156 事前登録。結果を見たあとで命題の文を変えるときは、理由を commit のメッセージに書き、元の文は消さない。 -/
namespace Forms

/-- 鍵の制約: E で結ばれる、名前が違う2つは、f の値が違う -/
def KeyP {α β : Type} (E : α → α → Prop) (f : α → β) : Prop :=
  ∀ u v, E u v → u ≠ v → f u ≠ f v

/-- 同一の制約: E で結ばれる2つは、同じ -/
def KeyS {α : Type} (E : α → α → Prop) : Prop :=
  ∀ u v, E u v → u = v

theorem keyP_iff_keyS {α β : Type} (E : α → α → Prop) (f : α → β) :
    KeyP E f ↔ KeyS (fun u v => E u v ∧ f u = f v) := by
  constructor
  · intro h u v ⟨e, hf⟩
    exact Classical.byContradiction fun hne => h u v e hne hf
  · intro h u v e hne hf
    exact hne (h u v ⟨e, hf⟩)

theorem keyS_iff_keyP_const {α : Type} (E : α → α → Prop) :
    KeyS E ↔ KeyP E (fun _ => ()) := by
  constructor
  · intro h u v e hne _
    exact hne (h u v e)
  · intro h u v e
    exact Classical.byContradiction fun hne => h u v e hne rfl

/-- 集合値の関数 g。lacks u v: v が持ち、u が持たない要素がある。differ: lacks のどちらかの向き -/
def lacks {α γ : Type} (g : α → γ → Prop) (u v : α) : Prop := ∃ z, g v z ∧ ¬ g u z
def differ {α γ : Type} (g : α → γ → Prop) (u v : α) : Prop := lacks g u v ∨ lacks g v u

theorem differ_iff_ne {α γ : Type} (g : α → γ → Prop) (u v : α) : differ g u v ↔ g u ≠ g v := by
  constructor
  · intro h heq
    rcases h with ⟨z, hv, hu⟩ | ⟨z, hu, hv⟩
    · exact hu (heq ▸ hv)
    · exact hv (heq ▸ hu)
  · intro h
    apply Classical.byContradiction
    intro hn
    apply h
    funext z
    apply propext
    constructor
    · intro hu
      exact Classical.byContradiction fun hv => hn (Or.inr ⟨z, hu, hv⟩)
    · intro hv
      exact Classical.byContradiction fun hu => hn (Or.inl ⟨z, hv, hu⟩)

/-- r_differ を求める書き方は、集合値の関数 g の鍵の制約 -/
theorem keyP_iff_differ {α γ : Type} (E : α → α → Prop) (g : α → γ → Prop) :
    KeyP E g ↔ ∀ u v, E u v → u ≠ v → differ g u v := by
  constructor
  · intro h u v e hne
    exact (differ_iff_ne g u v).2 (h u v e hne)
  · intro h u v e hne
    exact (differ_iff_ne g u v).1 (h u v e hne)

/-- 同じ位置の限定で区別する（r_same_slot で結ばれる組）ことは、位置との組で区別することと同値 -/
theorem slot_iff_joint {α σ β : Type} (s : α → σ) (f : α → β) :
    KeyP (fun u v => s u = s v) f ↔ KeyP (fun _ _ => True) (fun u => (s u, f u)) := by
  constructor
  · intro h u v _ hne hp
    have h1 : s u = s v := congrArg Prod.fst hp
    have h2 : f u = f v := congrArg Prod.snd hp
    exact h u v h1 hne h2
  · intro h u v e hne hf
    exact h u v trivial hne (Prod.ext e hf)

/-- E を狭めると、制約は弱くなる -/
theorem keyP_mono {α β : Type} (E E' : α → α → Prop) (f : α → β) (h : ∀ u v, E' u v → E u v) :
    KeyP E f → KeyP E' f := by
  intro hk u v e hne
  exact hk u v (h u v e) hne

/-- 狭めた E' の制約が成り立つのに、E の制約が成り立たない例がある -/
theorem restriction_strict :
    ∃ (E E' : Fin 3 → Fin 3 → Prop) (f : Fin 3 → Nat),
      (∀ u v, E' u v → E u v) ∧ KeyP E' f ∧ ¬ KeyP E f := by
  -- 要素 0・1・2、f は 0 ↦ 0、1 ↦ 1、2 ↦ 1。E は全ての組、E' は 0 と 1 の組だけ
  refine ⟨fun _ _ => True, fun u v => (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0), fun u => if u = 0 then 0 else 1, ?_, ?_, ?_⟩
  · intro u v _; trivial
  · intro u v e hne
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · intro h
    exact h 1 2 trivial (by decide) (by decide)

end Forms

#print axioms Forms.keyP_iff_keyS
#print axioms Forms.keyS_iff_keyP_const
#print axioms Forms.differ_iff_ne
#print axioms Forms.keyP_iff_differ
#print axioms Forms.slot_iff_joint
#print axioms Forms.keyP_mono
#print axioms Forms.restriction_strict
