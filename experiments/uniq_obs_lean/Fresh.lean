set_option autoImplicit false
set_option linter.deprecated false
/-! 事実を足しても O1 は回避できる。関係の名札（Nat）を持つ事実 (r, x, y) の世界で、
    どの世界でも、まだ使われていない関係の名札を要素ごとに 1 つ足すだけで、O1 の U が成り立つ。 -/
namespace Fresh

variable {n : Nat}

def sw (u v x : Fin n) : Fin n := if x = u then v else if x = v then u else x

structure World (n : Nat) where
  facts : List (Nat × Fin n × Fin n)

def inv1 (W : World n) (u v : Fin n) : Prop :=
  ∀ p ∈ W.facts, (p.1, sw u v p.2.1, sw u v p.2.2) ∈ W.facts

def U (W : World n) : Prop := ∀ u v, inv1 W u v → u = v

/-- 使われていない名札の下限。 -/
def bound (fs : List (Nat × Fin n × Fin n)) : Nat := (fs.map (·.1)).foldr (· + ·) 0 + 1

theorem le_foldr_add (l : List Nat) (a : Nat) (h : a ∈ l) : a ≤ l.foldr (· + ·) 0 := by
  induction l with
  | nil => simp at h
  | cons b t ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

def extend (W : World n) : World n :=
  ⟨W.facts ++ (List.finRange n).map fun k => (bound W.facts + k.val, k, k)⟩

theorem fresh_game (W : World n) : U (extend W) := by
  intro u v h
  by_cases e : u = v
  · exact e
  · exfalso
    have hp : (bound W.facts + u.val, u, u) ∈ (extend W).facts := by
      unfold extend
      exact List.mem_append.2 (Or.inr (List.mem_map.2 ⟨u, List.mem_finRange u, rfl⟩))
    have h1 := h _ hp
    have hu : sw u v u = v := by simp [sw]
    simp only [hu] at h1
    unfold extend at h1
    rcases List.mem_append.1 h1 with h2 | h2
    · -- 元の事実の名札は bound より小さい
      have := le_foldr_add (W.facts.map (·.1)) (bound W.facts + u.val) (List.mem_map.2 ⟨_, h2, rfl⟩)
      unfold bound at this; omega
    · obtain ⟨k, _, hk⟩ := List.mem_map.1 h2
      have hk1 : bound W.facts + k.val = bound W.facts + u.val := congrArg (·.1) hk
      have hk2 : k = v := by
        have := congrArg (fun p => p.2.1) hk
        simpa using this
      have hk3 : k = u := Fin.ext (by omega)
      exact e (hk3.symm.trans hk2)

end Fresh
#print axioms Fresh.fresh_game
