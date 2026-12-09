theorem mapL_append {N M : Type} (f : N → M) (xs ys : List (Expr N)) :
    Expr.mapL f (xs ++ ys) = Expr.mapL f xs ++ Expr.mapL f ys := by
  induction xs with
  | nil => rfl
  | cons x t ih => simp [Expr.mapL, ih]

theorem mapD_append {N M : Type} (f : N → M) (xs ys : List (Nat × Expr N)) :
    Expr.mapD f (xs ++ ys) = Expr.mapD f xs ++ Expr.mapD f ys := by
  induction xs with
  | nil => rfl
  | cons x t ih => obtain ⟨k, e⟩ := x; simp [Expr.mapD, ih]

mutual
theorem eqv_map_mono {N M : Type} (f : N → M) (r : N → N → Prop) (r' : M → M → Prop)
    (hr : ∀ x y, r x y → r' (f x) (f y)) :
    ∀ {e1 e2 : Expr N}, Eqv r e1 e2 → Eqv r' (e1.map f) (e2.map f)
  | _, _, .lit k => Eqv.lit k
  | _, _, .ref h => Eqv.ref (hr _ _ h)
  | _, _, .dict h => Eqv.dict (eqvD_map_mono f r r' hr h)
  | _, _, .lst h => Eqv.lst (eqvL_map_mono f r r' hr h)
theorem eqvL_map_mono {N M : Type} (f : N → M) (r : N → N → Prop) (r' : M → M → Prop)
    (hr : ∀ x y, r x y → r' (f x) (f y)) :
    ∀ {xs ys : List (Expr N)}, EqvL r xs ys → EqvL r' (Expr.mapL f xs) (Expr.mapL f ys)
  | _, _, .nil => EqvL.nil
  | _, _, @EqvL.pick _ _ x y xs ys1 ys2 h t => by
    have h1 := eqv_map_mono f r r' hr h
    have h2 := eqvL_map_mono f r r' hr t
    rw [mapL_append] at h2
    rw [mapL_append]
    exact EqvL.pick h1 h2
theorem eqvD_map_mono {N M : Type} (f : N → M) (r : N → N → Prop) (r' : M → M → Prop)
    (hr : ∀ x y, r x y → r' (f x) (f y)) :
    ∀ {xs ys : List (Nat × Expr N)}, EqvD r xs ys → EqvD r' (Expr.mapD f xs) (Expr.mapD f ys)
  | _, _, .nil => EqvD.nil
  | _, _, @EqvD.pick _ _ k x y xs ys1 ys2 h t => by
    have h1 := eqv_map_mono f r r' hr h
    have h2 := eqvD_map_mono f r r' hr t
    rw [mapD_append] at h2
    rw [mapD_append]
    exact EqvD.pick h1 h2
end

mutual
theorem map_map {N M : Type} (σ : N → M) (τ : M → N) (hστ : ∀ n, τ (σ n) = n) :
    ∀ e : Expr N, (e.map σ).map τ = e
  | .lit k => rfl
  | .ref n => by simp [Expr.map, hστ]
  | .dict kvs => by simp [Expr.map, mapD_mapD σ τ hστ kvs]
  | .lst es => by simp [Expr.map, mapL_mapL σ τ hστ es]
theorem mapD_mapD {N M : Type} (σ : N → M) (τ : M → N) (hστ : ∀ n, τ (σ n) = n) :
    ∀ kvs : List (Nat × Expr N), Expr.mapD τ (Expr.mapD σ kvs) = kvs
  | [] => rfl
  | (k, e) :: t => by simp [Expr.mapD, map_map σ τ hστ e, mapD_mapD σ τ hστ t]
theorem mapL_mapL {N M : Type} (σ : N → M) (τ : M → N) (hστ : ∀ n, τ (σ n) = n) :
    ∀ es : List (Expr N), Expr.mapL τ (Expr.mapL σ es) = es
  | [] => rfl
  | e :: t => by simp [Expr.mapL, map_map σ τ hστ e, mapL_mapL σ τ hστ t]
end
