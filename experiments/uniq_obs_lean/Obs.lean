/-! 一意性の要請 U と、観察の選び方（≈）。mem_o_uniq_obs の測定（出現位置まで見る定義は、法則を足すだけで区別できてしまう）を、一般の有限の世界の定理にする。
    世界 = n 個の要素、事実（要素の対）、法則（本文に現れる要素の並び）。 -/
set_option autoImplicit false
set_option linter.deprecated false
namespace Obs

variable {n : Nat}

/-- u と v の入れ替え。 -/
def sw (u v x : Fin n) : Fin n := if x = u then v else if x = v then u else x

structure World (n : Nat) where
  facts : List (Fin n × Fin n)
  laws  : List (List (Fin n))

/-- O1: 固定した関係（事実）だけで見る。u と v を入れ替えても、事実の集合が変わらない。 -/
def inv1 (W : World n) (u v : Fin n) : Prop :=
  ∀ p ∈ W.facts, (sw u v p.1, sw u v p.2) ∈ W.facts

/-- O2: 出現位置まで見る。事実に加えて、法則の本文の中の位置も、入れ替えて変わらない。 -/
def inv2 (W : World n) (u v : Fin n) : Prop :=
  inv1 W u v ∧ ∀ l ∈ W.laws, l.map (sw u v) ∈ W.laws

/-- 一意性の要請 U(≈): 区別できない 2 要素は、同じ要素。 -/
def U (inv : World n → Fin n → Fin n → Prop) (W : World n) : Prop :=
  ∀ u v, inv W u v → u = v

def addLaw (W : World n) (l : List (Fin n)) : World n := { W with laws := l :: W.laws }

/-- 定理 1: O1 は、法則を足しても変わらない（法則は、観察に入らない）。 -/
theorem inv1_addLaw (W : World n) (l : List (Fin n)) (u v : Fin n) :
    inv1 (addLaw W l) u v ↔ inv1 W u v := Iff.rfl

theorem U1_addLaw (W : World n) (l : List (Fin n)) : U inv1 (addLaw W l) ↔ U inv1 W := Iff.rfl

/-- 定理 2（具体）: 事実も法則も無い 3 要素の世界で、0 と 1 は O2 で区別できない。法則 [0] を 1 つ足すと、区別できる。 -/
def W0 : World 3 := ⟨[], []⟩

theorem w0_indistinct : inv2 W0 0 1 := by
  refine ⟨?_, ?_⟩ <;> intro _ h <;> simp [W0] at h

theorem w0_game : ¬ inv2 (addLaw W0 [0]) 0 1 := by
  intro ⟨_, h⟩
  have := h [0] (by simp [addLaw])
  simp [addLaw, W0, sw] at this

/-- 定理 3（一般）: 回避できる。どの世界でも、法則を足すだけで、O2 の U が成り立つ。事実は、そのまま。 -/
def chain (n : Nat) : List (List (Fin n)) :=
  (List.finRange n).map fun k => (List.finRange n).filter fun x => decide (x.val ≤ k.val)

theorem sw_comm (u v x : Fin n) : sw u v x = sw v u x := by
  unfold sw
  by_cases h1 : x = u
  · by_cases h2 : x = v
    · rw [if_pos h1, if_pos h2, ← h1, ← h2]
    · rw [if_pos h1, if_neg h2, if_pos h1]
  · by_cases h2 : x = v
    · rw [if_neg h1, if_pos h2, if_pos h2]
    · rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1]

theorem sw_comm_fun (u v : Fin n) : sw u v = sw v u := funext (sw_comm u v)

theorem chain_game_aux (W : World n) (hl : W.laws = chain n) (u v : Fin n) (huv : u.val < v.val)
    (h : inv2 W u v) : False := by
  obtain ⟨_, h2⟩ := h
  -- 法則 l_u = [x | x ≤ u]
  have hmem : (List.finRange n).filter (fun x => decide (x.val ≤ u.val)) ∈ W.laws := by
    rw [hl]; unfold chain
    exact List.mem_map.2 ⟨u, List.mem_finRange u, rfl⟩
  have himg := h2 _ hmem
  rw [hl] at himg
  unfold chain at himg
  obtain ⟨k, _, hk⟩ := List.mem_map.1 himg
  -- v は、入れ替えた法則の中にある
  have hvne : v ≠ u := fun e => by rw [e] at huv; exact Nat.lt_irrefl _ huv
  have hv : v ∈ ((List.finRange n).filter (fun x => decide (x.val ≤ u.val))).map (sw u v) := by
    refine List.mem_map.2 ⟨u, ?_, ?_⟩
    · simp [List.mem_filter, List.mem_finRange]
    · simp [sw]
  rw [← hk] at hv
  have hvk : v.val ≤ k.val := by simpa [List.mem_filter, List.mem_finRange] using hv
  -- u は、入れ替えた法則の中に無い
  have hu : u ∈ ((List.finRange n).filter (fun x => decide (x.val ≤ u.val))).map (sw u v) → False := by
    intro hh
    obtain ⟨x, hx, hxu⟩ := List.mem_map.1 hh
    have hxle : x.val ≤ u.val := by simpa [List.mem_filter, List.mem_finRange] using hx
    by_cases hxu' : x = u
    · subst hxu'
      simp [sw] at hxu
      exact hvne hxu
    · have hxv : x ≠ v := fun e => by rw [e] at hxle; omega
      have : sw u v x = x := by simp [sw, hxu', hxv]
      rw [this] at hxu
      exact hxu' hxu
  have : u ∈ ((List.finRange n).filter (fun x => decide (x.val ≤ u.val))).map (sw u v) := by
    rw [← hk]
    simp [List.mem_filter, List.mem_finRange]; omega
  exact hu this

theorem chain_game (W : World n) : U inv2 { W with laws := chain n } := by
  intro u v h
  by_cases e : u = v
  · exact e
  · exfalso
    rcases Nat.lt_or_gt_of_ne (fun h' => e (Fin.ext h')) with hlt | hgt
    · exact chain_game_aux { W with laws := chain n } rfl u v hlt h
    · refine chain_game_aux { W with laws := chain n } rfl v u hgt ?_
      refine ⟨?_, ?_⟩
      · intro p hp
        have := h.1 p hp
        rw [sw_comm_fun u v] at this
        exact this
      · intro l hl
        have := h.2 l hl
        rw [sw_comm_fun u v] at this
        exact this

end Obs

#print axioms Obs.inv1_addLaw
#print axioms Obs.w0_game
#print axioms Obs.chain_game
