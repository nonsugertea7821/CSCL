/- 限界の確認 #136〜#140 の命題（証明）。 -/
namespace A43

-- #136
theorem agreement_on_three_not_four :
    ∃ enc asm : Nat → Nat, (∀ i, i < 3 → enc i = asm i) ∧ enc 3 ≠ asm 3 := by
  exact ⟨fun _ => 0, fun i => if i = 3 then 1 else 0, fun i hi => by simp; omega, by decide⟩

-- #137
/-- 状態 = （レジスタ、メモリ、フラグ） -/
structure St where
  regs : Nat → Nat
  mem : Nat → Nat
  flags : Bool

theorem register_view_loses_memory :
    ∃ f g : St → St, (∀ s, (f s).regs = (g s).regs) ∧ ∃ s, (f s).mem ≠ (g s).mem := by
  refine ⟨fun s => s, fun s => { s with mem := fun _ => 1 }, fun s => rfl, ⟨fun _ => 0, fun _ => 0, false⟩, ?_⟩
  intro h
  have := congrFun h 0
  simp at this

theorem register_view_loses_flags :
    ∃ f g : St → St, (∀ s, (f s).regs = (g s).regs) ∧ ∃ s, (f s).flags ≠ (g s).flags := by
  refine ⟨fun s => s, fun s => { s with flags := true }, fun s => rfl, ⟨fun _ => 0, fun _ => 0, false⟩, ?_⟩
  simp

-- #138
theorem bytes_match_meaning_differs :
    ∃ (enc asm : Nat → Nat) (sem1 sem2 : Nat → Nat → Nat),
      (∀ i, enc i = asm i) ∧ ∃ i s, sem1 i s ≠ sem2 i s := by
  exact ⟨fun i => i, fun i => i, fun _ s => s, fun _ s => s + 1, fun _ => rfl, 0, 0, by decide⟩

theorem meaning_match_bytes_differ :
    ∃ (enc asm : Nat → Nat) (sem1 sem2 : Nat → Nat → Nat),
      (∀ i s, sem1 i s = sem2 i s) ∧ ∃ i, enc i ≠ asm i := by
  exact ⟨fun i => i, fun i => i + 1, fun _ s => s, fun _ s => s, fun _ _ => rfl, 0, by decide⟩

-- #139: 構造 = （リテラル、参照の列）。名前つきの概念の列に対する one_structure
abbrev Concept := Nat × List Nat
def oneStructure (L : List (Nat × Concept)) : Prop :=
  ∀ p ∈ L, ∀ q ∈ L, p.2 = q.2 → p.1 = q.1

theorem same_structure_violates : ∃ L : List (Nat × Concept), ¬ oneStructure L := by
  refine ⟨[(0, (5, [])), (1, (5, []))], ?_⟩
  intro h
  have := h (0, (5, [])) (by simp) (1, (5, [])) (by simp) rfl
  simp at this

theorem different_structure_ok : ∃ L : List (Nat × Concept), oneStructure L ∧ L.length = 2 := by
  refine ⟨[(0, (5, [])), (1, (5, [7]))], ?_, rfl⟩
  intro p hp q hq h
  simp at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp_all

-- #140: 頭の層が違う規則
structure Rule where
  body : Bool
  heads : List (Nat × Nat)  -- （層、導く事実）

/-- 層ごとに「頭がすべてその層の規則」を当てる（`evaluate`） -/
def derPy (rs : List Rule) (k : Nat) : List Nat :=
  rs.flatMap fun r => if r.body && r.heads.all (fun h => h.1 == k) then r.heads.map (·.2) else []

/-- 頭ごとに層を見て当てる -/
def derHead (rs : List Rule) (k : Nat) : List Nat :=
  rs.flatMap fun r => if r.body then (r.heads.filter (fun h => h.1 == k)).map (·.2) else []

def Mixed (r : Rule) : Prop := ∃ h ∈ r.heads, ∃ h' ∈ r.heads, h.1 ≠ h'.1

theorem agree_when_no_mixed (rs : List Rule) (hn : ∀ r ∈ rs, ¬ Mixed r) (k f : Nat) :
    f ∈ derPy rs k ↔ f ∈ derHead rs k := by
  simp only [derPy, derHead, List.mem_flatMap]
  have key : ∀ r ∈ rs, (f ∈ (if (r.body && r.heads.all (fun h => h.1 == k)) = true then r.heads.map (·.2) else []) ↔
      f ∈ (if r.body = true then (r.heads.filter (fun h => h.1 == k)).map (·.2) else [])) := by
    intro r hr
    have hn' := hn r hr
    by_cases hb : r.body = true
    · by_cases ha : ∀ h ∈ r.heads, h.1 = k
      · have hall : (r.heads.all (fun h => h.1 == k)) = true := by simpa using ha
        have hfl : r.heads.filter (fun h => h.1 == k) = r.heads := List.filter_eq_self.mpr (by simpa using ha)
        simp [hb, hall, hfl]
      · have hall : ¬ (r.heads.all (fun h => h.1 == k)) = true := by simpa using ha
        obtain ⟨h, hh, hne⟩ : ∃ h ∈ r.heads, h.1 ≠ k := by
          apply Classical.byContradiction
          intro hc
          apply ha
          intro h hh
          apply Classical.byContradiction
          intro hne
          exact hc ⟨h, hh, hne⟩
        have hnil : r.heads.filter (fun h => h.1 == k) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro h' hh'
          have : h'.1 = h.1 := Classical.byContradiction fun hc => hn' ⟨h', hh', h, hh, hc⟩
          simp
          omega
        simp [hb, hall, hnil]
    · simp [hb]
  constructor
  · rintro ⟨r, hr, hf⟩
    exact ⟨r, hr, (key r hr).mp hf⟩
  · rintro ⟨r, hr, hf⟩
    exact ⟨r, hr, (key r hr).mpr hf⟩

theorem mixed_rule_ignored :
    ∃ (rs : List Rule) (k f : Nat), f ∈ derHead rs k ∧ f ∉ derPy rs k := by
  refine ⟨[⟨true, [(0, 10), (1, 11)]⟩], 0, 10, ?_, ?_⟩
  · simp [derHead]
  · simp [derPy]

end A43
