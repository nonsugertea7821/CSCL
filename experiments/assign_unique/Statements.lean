set_option autoImplicit false
/-! 割り当ての一意性。事前登録した命題（証明の前）。 -/
namespace Assign

variable {n : Nat}

abbrev Dict (n : Nat) := List (Nat × Fin n)

def Unique (d : Dict n) : Prop :=
  (∀ w s t, (w, s) ∈ d → (w, t) ∈ d → s = t) ∧ (∀ v w s, (v, s) ∈ d → (w, s) ∈ d → v = w)

def Total (d : Dict n) : Prop := ∀ s, ∃ w, (w, s) ∈ d

theorem extend_unique (d : Dict n) (w : Nat) (s : Fin n) (hd : Unique d)
    (hw : ∀ t, (w, t) ∉ d) (hs : ∀ v, (v, s) ∉ d) : Unique ((w, s) :: d) := sorry

theorem total_extension (d : Dict n) (hd : Unique d) :
    ∃ e : Dict n, (∀ p ∈ d, p ∈ e) ∧ Unique e ∧ Total e := sorry

theorem two_assignments (hn : 2 ≤ n) :
    ∃ d e : Dict n, Unique d ∧ Total d ∧ Unique e ∧ Total e ∧ ∃ p, p ∈ d ∧ p ∉ e := sorry

theorem outside_collapse (hn : 2 ≤ n) (d : Dict n) (hd : Unique d) (ht : Total d) :
    ∃ (m : Fin n → Unit) (v w : Nat) (s t : Fin n),
      (v, s) ∈ d ∧ (w, t) ∈ d ∧ v ≠ w ∧ m s = m t := sorry

end Assign
