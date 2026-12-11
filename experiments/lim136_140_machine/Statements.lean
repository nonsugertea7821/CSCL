/- 限界の確認 #136〜#140 の命題（事前登録）。 -/
namespace A43

-- #136
theorem agreement_on_three_not_four :
    ∃ enc asm : Nat → Nat, (∀ i, i < 3 → enc i = asm i) ∧ enc 3 ≠ asm 3 := by
  sorry

-- #137
/-- 状態 = （レジスタ、メモリ、フラグ） -/
structure St where
  regs : Nat → Nat
  mem : Nat → Nat
  flags : Bool

theorem register_view_loses_memory :
    ∃ f g : St → St, (∀ s, (f s).regs = (g s).regs) ∧ ∃ s, (f s).mem ≠ (g s).mem := by
  sorry

theorem register_view_loses_flags :
    ∃ f g : St → St, (∀ s, (f s).regs = (g s).regs) ∧ ∃ s, (f s).flags ≠ (g s).flags := by
  sorry

-- #138
theorem bytes_match_meaning_differs :
    ∃ (enc asm : Nat → Nat) (sem1 sem2 : Nat → Nat → Nat),
      (∀ i, enc i = asm i) ∧ ∃ i s, sem1 i s ≠ sem2 i s := by
  sorry

theorem meaning_match_bytes_differ :
    ∃ (enc asm : Nat → Nat) (sem1 sem2 : Nat → Nat → Nat),
      (∀ i s, sem1 i s = sem2 i s) ∧ ∃ i, enc i ≠ asm i := by
  sorry

-- #139: 構造 = （リテラル、参照の列）。名前つきの概念の列に対する one_structure
abbrev Concept := Nat × List Nat
def oneStructure (L : List (Nat × Concept)) : Prop :=
  ∀ p ∈ L, ∀ q ∈ L, p.2 = q.2 → p.1 = q.1

theorem same_structure_violates : ∃ L : List (Nat × Concept), ¬ oneStructure L := by
  sorry

theorem different_structure_ok : ∃ L : List (Nat × Concept), oneStructure L ∧ L.length = 2 := by
  sorry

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
  sorry

theorem mixed_rule_ignored :
    ∃ (rs : List Rule) (k f : Nat), f ∈ derHead rs k ∧ f ∉ derPy rs k := by
  sorry

end A43
