/-! 辞書の鍵（条件）を足すと語から概念が一意に引ける条件。
  C: 概念（識別子）、W: 語、K: 条件（領域・種類など）。
  display : C → W、cond : C → K。 -/
universe u v w

/-- 語だけで引き戻せる（左逆写像がある）なら display は単射。 -/
theorem leftInverse_injective {C : Type u} {W : Type v} (f : C → W) (g : W → C)
    (h : Function.LeftInverse g f) : Function.Injective f := h.injective

/-- 同じ語を持つ相異なる 2 概念があるとき、語だけで引き戻す関数は存在しない。 -/
theorem no_inverse_of_collision {C : Type u} {W : Type v} (f : C → W) (a b : C)
    (hne : a ≠ b) (hf : f a = f b) : ¬ ∃ g : W → C, Function.LeftInverse g f := by
  rintro ⟨g, hg⟩
  exact hne (hg.injective hf)

/-- 語と条件の組で単射なら、(語, 条件) から概念を引き戻せる。 -/
theorem inverse_of_pair_injective {C : Type u} {W : Type v} {K : Type w} [Nonempty C]
    (f : C → W) (k : C → K)
    (hinj : Function.Injective (fun c => (f c, k c))) :
    ∃ g : W × K → C, ∀ c, g (f c, k c) = c := by
  classical
  refine ⟨fun p => if h : ∃ c, (f c, k c) = p then Classical.choose h else Classical.choice inferInstance, fun c => ?_⟩
  have h : ∃ c', (f c', k c') = (f c, k c) := ⟨c, rfl⟩
  simp only [dif_pos h]
  exact hinj (Classical.choose_spec h)

/-- 実例の形: 概念 3 個（Fin 3）、語 2 個、0 と 1 が同じ語。条件は Fin 3 の値そのもの。
  語だけでは引き戻せないが、条件を足すと引き戻せる。 -/
example : ¬ ∃ g : Fin 2 → Fin 3, Function.LeftInverse g (fun c : Fin 3 => (if c = 2 then (1 : Fin 2) else 0)) :=
  no_inverse_of_collision _ 0 1 (by decide) (by decide)

example : Function.Injective (fun c : Fin 3 => ((if c = 2 then (1 : Fin 2) else 0), c)) := by
  intro a b h
  exact (Prod.mk.inj h).2

#print axioms leftInverse_injective
#print axioms no_inverse_of_collision
#print axioms inverse_of_pair_injective
