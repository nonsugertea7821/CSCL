/-! #163 事前登録。概念の階層を、個体の述語と、下位の関係（extends の反射推移閉包）に抽象する。 -/
namespace Status

/-- 概念の階層。`sub c d` は c が d の下位（extends をたどって着く）。extends は is-a なので、下位の概念の個体は上位の概念の個体でもある。 -/
structure Hier (C I : Type) where
  inst : C → I → Prop
  sub : C → C → Prop
  sub_inst : ∀ c d i, sub c d → inst c i → inst d i

/-- 公理の概念 ax と定理の概念 th の個体が重ならないとき、ax の下位の概念の個体は、th の個体でない。 -/
theorem sub_of_axiom_is_axiom {C I : Type} (H : Hier C I) (ax th c : C)
    (hdisj : ∀ i, H.inst ax i → ¬ H.inst th i) (hc : H.sub c ax) :
    ∀ i, H.inst c i → ¬ H.inst th i := by
  intro i hi
  exact hdisj i (H.sub_inst c ax i hc hi)

/-- 同じく、定理の概念が個体を持つなら、th は ax の下位でない。 -/
theorem axiom_concept_not_below_theorem {C I : Type} (H : Hier C I) (ax th : C)
    (hdisj : ∀ i, H.inst ax i → ¬ H.inst th i) (hne : ∃ i, H.inst th i) :
    ¬ H.sub th ax := by
  intro h
  obtain ⟨i, hi⟩ := hne
  exact hdisj i (H.sub_inst th ax i h hi) hi

/-- 地位に中立な最上位 law の下に、ax・th を置き、個体が重ならない階層がある（3つの概念 0=law・1=ax・2=th、3つの個体）。 -/
theorem neutral_top_model :
    ∃ (H : Hier (Fin 3) (Fin 3)), (∀ i, H.inst 0 i) ∧ H.sub 1 0 ∧ H.sub 2 0 ∧
      (∃ i, H.inst 1 i) ∧ (∃ i, H.inst 2 i) ∧ (∀ i, H.inst 1 i → ¬ H.inst 2 i) := by
  -- 個体 0 は law だけ、個体 1 は law と ax、個体 2 は law と th
  refine ⟨⟨fun c i => c = 0 ∨ (c = 1 ∧ i = 1) ∨ (c = 2 ∧ i = 2), fun c d => c = d ∨ d = 0, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c d i h hi
    rcases h with rfl | rfl
    · exact hi
    · exact Or.inl rfl
  · intro i; exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact ⟨1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨2, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  · decide

#print axioms Status.sub_of_axiom_is_axiom
#print axioms Status.axiom_concept_not_below_theorem
#print axioms Status.neutral_top_model
