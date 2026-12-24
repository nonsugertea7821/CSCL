set_option autoImplicit false
/-! 割り当ての一意性。事前登録した命題の証明。 -/
namespace Assign

variable {n : Nat}

abbrev Dict (n : Nat) := List (Nat × Fin n)

def Unique (d : Dict n) : Prop :=
  (∀ w s t, (w, s) ∈ d → (w, t) ∈ d → s = t) ∧ (∀ v w s, (v, s) ∈ d → (w, s) ∈ d → v = w)

def Total (d : Dict n) : Prop := ∀ s, ∃ w, (w, s) ∈ d

theorem le_sum (l : List Nat) (a : Nat) (h : a ∈ l) : a ≤ l.foldr (· + ·) 0 := by
  induction l with
  | nil => simp at h
  | cons b t ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

def fresh (d : Dict n) : Nat := (d.map (·.1)).foldr (· + ·) 0 + 1

theorem fresh_unused (d : Dict n) (t : Fin n) : (fresh d, t) ∉ d := by
  intro h
  have := le_sum (d.map (·.1)) (fresh d) (List.mem_map.2 ⟨_, h, rfl⟩)
  unfold fresh at this; omega

theorem extend_unique (d : Dict n) (w : Nat) (s : Fin n) (hd : Unique d)
    (hw : ∀ t, (w, t) ∉ d) (hs : ∀ v, (v, s) ∉ d) : Unique ((w, s) :: d) := by
  refine ⟨?_, ?_⟩
  · intro x a b ha hb
    rcases List.mem_cons.1 ha with ha | ha <;> rcases List.mem_cons.1 hb with hb | hb
    · cases ha; cases hb; rfl
    · cases ha; exact absurd hb (hw b)
    · cases hb; exact absurd ha (hw a)
    · exact hd.1 x a b ha hb
  · intro x y a ha hb
    rcases List.mem_cons.1 ha with ha | ha <;> rcases List.mem_cons.1 hb with hb | hb
    · cases ha; cases hb; rfl
    · cases ha; exact absurd hb (hs y)
    · cases hb; exact absurd ha (hs x)
    · exact hd.2 x y a ha hb

/-- 並べた構造のすべてに語がある拡張を作る。 -/
theorem cover (l : List (Fin n)) (d : Dict n) (hd : Unique d) :
    ∃ e : Dict n, (∀ p ∈ d, p ∈ e) ∧ Unique e ∧ ∀ s ∈ l, ∃ w, (w, s) ∈ e := by
  induction l generalizing d with
  | nil => exact ⟨d, fun _ h => h, hd, fun _ h => by simp at h⟩
  | cons s t ih =>
    by_cases h : ∃ w, (w, s) ∈ d
    · obtain ⟨e, hsub, hu, hc⟩ := ih d hd
      refine ⟨e, hsub, hu, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · obtain ⟨w, hw⟩ := h; exact ⟨w, hsub _ hw⟩
      · exact hc x hx
    · have hd' := extend_unique d (fresh d) s hd (fresh_unused d) (fun v hv => h ⟨v, hv⟩)
      obtain ⟨e, hsub, hu, hc⟩ := ih _ hd'
      refine ⟨e, fun p hp => hsub p (List.mem_cons_of_mem _ hp), hu, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨fresh d, hsub _ (List.mem_cons_self ..)⟩
      · exact hc x hx

theorem total_extension (d : Dict n) (hd : Unique d) :
    ∃ e : Dict n, (∀ p ∈ d, p ∈ e) ∧ Unique e ∧ Total e := by
  obtain ⟨e, hsub, hu, hc⟩ := cover (List.finRange n) d hd
  exact ⟨e, hsub, hu, fun s => hc s (List.mem_finRange s)⟩

theorem two_assignments (hn : 2 ≤ n) :
    ∃ d e : Dict n, Unique d ∧ Total d ∧ Unique e ∧ Total e ∧ ∃ p, p ∈ d ∧ p ∉ e := by
  -- 語を構造の番号にする辞書と、番号に 1 を足す辞書
  let f (k : Nat) : Dict n := (List.finRange n).map fun s => (s.val + k, s)
  have mem (k w : Nat) (s : Fin n) : (w, s) ∈ f k ↔ w = s.val + k := by
    constructor
    · intro h
      obtain ⟨x, _, hx⟩ := List.mem_map.1 h
      cases hx; rfl
    · intro h
      exact List.mem_map.2 ⟨s, List.mem_finRange s, by rw [h]⟩
  have uq (k : Nat) : Unique (f k) := by
    refine ⟨fun w s t hs ht => ?_, fun v w s hv hw => ?_⟩
    · rw [mem] at hs ht; exact Fin.ext (by omega)
    · rw [mem] at hv hw; omega
  have tt (k : Nat) : Total (f k) := fun s => ⟨s.val + k, (mem k _ s).2 rfl⟩
  refine ⟨f 0, f 1, uq 0, tt 0, uq 1, tt 1, (0, ⟨0, by omega⟩), (mem 0 _ _).2 rfl, ?_⟩
  intro h
  rw [mem] at h
  simp at h

theorem outside_collapse (hn : 2 ≤ n) (d : Dict n) (hd : Unique d) (ht : Total d) :
    ∃ (m : Fin n → Unit) (v w : Nat) (s t : Fin n),
      (v, s) ∈ d ∧ (w, t) ∈ d ∧ v ≠ w ∧ m s = m t := by
  obtain ⟨v, hv⟩ := ht ⟨0, by omega⟩
  obtain ⟨w, hw⟩ := ht ⟨1, by omega⟩
  refine ⟨fun _ => (), v, w, _, _, hv, hw, ?_, rfl⟩
  intro e
  subst e
  have := hd.1 v _ _ hv hw
  simp [Fin.ext_iff] at this

/-- 追加（事前登録の外）: 言語と型ごとに辞書と構造の数が違う族でも、全体を一度に拡張できる。 -/
theorem family_extension {ι : Type} (size : ι → Nat) (d : (i : ι) → Dict (size i)) (hd : ∀ i, Unique (d i)) :
    ∃ e : (i : ι) → Dict (size i), ∀ i, (∀ p ∈ d i, p ∈ e i) ∧ Unique (e i) ∧ Total (e i) :=
  ⟨fun i => Classical.choose (total_extension (d i) (hd i)),
   fun i => Classical.choose_spec (total_extension (d i) (hd i))⟩

end Assign

#print axioms Assign.extend_unique
#print axioms Assign.total_extension
#print axioms Assign.two_assignments
#print axioms Assign.outside_collapse
#print axioms Assign.family_extension
