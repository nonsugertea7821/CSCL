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
  sorry

theorem keyS_iff_keyP_const {α : Type} (E : α → α → Prop) :
    KeyS E ↔ KeyP E (fun _ => ()) := by
  sorry

/-- 集合値の関数 g。lacks u v: v が持ち、u が持たない要素がある。differ: lacks のどちらかの向き -/
def lacks {α γ : Type} (g : α → γ → Prop) (u v : α) : Prop := ∃ z, g v z ∧ ¬ g u z
def differ {α γ : Type} (g : α → γ → Prop) (u v : α) : Prop := lacks g u v ∨ lacks g v u

theorem differ_iff_ne {α γ : Type} (g : α → γ → Prop) (u v : α) : differ g u v ↔ g u ≠ g v := by
  sorry

/-- r_differ を求める書き方は、集合値の関数 g の鍵の制約 -/
theorem keyP_iff_differ {α γ : Type} (E : α → α → Prop) (g : α → γ → Prop) :
    KeyP E g ↔ ∀ u v, E u v → u ≠ v → differ g u v := by
  sorry

/-- 同じ位置の限定で区別する（r_same_slot で結ばれる組）ことは、位置との組で区別することと同値 -/
theorem slot_iff_joint {α σ β : Type} (s : α → σ) (f : α → β) :
    KeyP (fun u v => s u = s v) f ↔ KeyP (fun _ _ => True) (fun u => (s u, f u)) := by
  sorry

/-- E を狭めると、制約は弱くなる -/
theorem keyP_mono {α β : Type} (E E' : α → α → Prop) (f : α → β) (h : ∀ u v, E' u v → E u v) :
    KeyP E f → KeyP E' f := by
  sorry

/-- 狭めた E' の制約が成り立つのに、E の制約が成り立たない例がある -/
theorem restriction_strict :
    ∃ (E E' : Fin 3 → Fin 3 → Prop) (f : Fin 3 → Nat),
      (∀ u v, E' u v → E u v) ∧ KeyP E' f ∧ ¬ KeyP E f := by
  sorry

end Forms
