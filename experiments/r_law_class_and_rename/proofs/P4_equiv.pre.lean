mutual
theorem eqv_refl {N : Type} (r : N → N → Prop) (h : ∀ a, r a a) : ∀ e : Expr N, Eqv r e e
  | .lit k => Eqv.lit k
  | .ref n => Eqv.ref (h n)
  | .dict kvs => Eqv.dict (eqvD_refl r h kvs)
  | .lst es => Eqv.lst (eqvL_refl r h es)
theorem eqvD_refl {N : Type} (r : N → N → Prop) (h : ∀ a, r a a) :
    ∀ kvs : List (Nat × Expr N), EqvD r kvs kvs
  | [] => EqvD.nil
  | (k, e) :: t => EqvD.pick (ys1 := []) (eqv_refl r h e) (eqvD_refl r h t)
theorem eqvL_refl {N : Type} (r : N → N → Prop) (h : ∀ a, r a a) :
    ∀ es : List (Expr N), EqvL r es es
  | [] => EqvL.nil
  | e :: t => EqvL.pick (ys1 := []) (eqv_refl r h e) (eqvL_refl r h t)
end

theorem eqvL_insert {N : Type} (r : N → N → Prop) :
    ∀ (ys1 : List (Expr N)) {xs ys2 : List (Expr N)} {x y : Expr N},
      Eqv r y x → EqvL r (ys1 ++ ys2) xs → EqvL r (ys1 ++ y :: ys2) (x :: xs)
  | [], _, _, _, _, hyx, t => EqvL.pick (ys1 := []) hyx t
  | a :: t0, xs, ys2, x, y, hyx, t => by
    cases t with
    | pick hab t' =>
      rename_i b zs1 zs2
      have ih := eqvL_insert r t0 (xs := zs1 ++ zs2) (ys2 := ys2) hyx t'
      exact EqvL.pick (ys1 := x :: zs1) hab ih

theorem eqvD_insert {N : Type} (r : N → N → Prop) :
    ∀ (ys1 : List (Nat × Expr N)) {xs ys2 : List (Nat × Expr N)} {k : Nat} {x y : Expr N},
      Eqv r y x → EqvD r (ys1 ++ ys2) xs → EqvD r (ys1 ++ (k, y) :: ys2) ((k, x) :: xs)
  | [], _, _, _, _, _, hyx, t => EqvD.pick (ys1 := []) hyx t
  | a :: t0, xs, ys2, k, x, y, hyx, t => by
    cases t with
    | pick hab t' =>
      rename_i k' b zs1 zs2
      have ih := eqvD_insert r t0 (xs := zs1 ++ zs2) (ys2 := ys2) (k := k) hyx t'
      exact EqvD.pick (ys1 := (k, x) :: zs1) hab ih

mutual
theorem eqv_symm {N : Type} (r : N → N → Prop) (hs : ∀ a b, r a b → r b a) :
    ∀ {e1 e2 : Expr N}, Eqv r e1 e2 → Eqv r e2 e1
  | _, _, .lit k => Eqv.lit k
  | _, _, .ref h => Eqv.ref (hs _ _ h)
  | _, _, .dict h => Eqv.dict (eqvD_symm r hs h)
  | _, _, .lst h => Eqv.lst (eqvL_symm r hs h)
theorem eqvL_symm {N : Type} (r : N → N → Prop) (hs : ∀ a b, r a b → r b a) :
    ∀ {xs ys : List (Expr N)}, EqvL r xs ys → EqvL r ys xs
  | _, _, .nil => EqvL.nil
  | _, _, @EqvL.pick _ _ x y xs ys1 ys2 h t => eqvL_insert r ys1 (eqv_symm r hs h) (eqvL_symm r hs t)
theorem eqvD_symm {N : Type} (r : N → N → Prop) (hs : ∀ a b, r a b → r b a) :
    ∀ {xs ys : List (Nat × Expr N)}, EqvD r xs ys → EqvD r ys xs
  | _, _, .nil => EqvD.nil
  | _, _, @EqvD.pick _ _ k x y xs ys1 ys2 h t => eqvD_insert r ys1 (eqv_symm r hs h) (eqvD_symm r hs t)
end

theorem eqvL_remove {N : Type} (r : N → N → Prop) :
    ∀ (ys1 : List (Expr N)) {ys2 : List (Expr N)} {y : Expr N} {zs : List (Expr N)},
      EqvL r (ys1 ++ y :: ys2) zs →
      ∃ zs1 z zs2, zs = zs1 ++ z :: zs2 ∧ Eqv r y z ∧ EqvL r (ys1 ++ ys2) (zs1 ++ zs2)
  | [], _, _, _, h => by
    cases h with
    | pick hyz t => exact ⟨_, _, _, rfl, hyz, t⟩
  | a :: t0, ys2, y, zs, h => by
    cases h with
    | pick hab t =>
      rename_i b w1 w2
      obtain ⟨u1, z, u2, hw, hyz, rm⟩ := eqvL_remove r t0 t
      rcases List.append_eq_append_iff.1 hw with ⟨a', hu1, hw2⟩ | ⟨c', hw1, hz⟩
      · subst hu1; subst hw2
        refine ⟨w1 ++ b :: a', z, u2, by simp, hyz, ?_⟩
        have := EqvL.pick (ys1 := w1) (ys2 := a' ++ u2) hab (by simpa [List.append_assoc] using rm)
        simpa [List.append_assoc] using this
      · cases c' with
        | nil =>
          simp at hw1 hz
          subst hw1; subst hz
          refine ⟨w1 ++ [b], z, u2, by simp, hyz, ?_⟩
          have := EqvL.pick (ys1 := w1) (ys2 := u2) hab rm
          simpa using this
        | cons z' c'' =>
          simp at hz
          obtain ⟨rfl, rfl⟩ := hz
          subst hw1
          refine ⟨u1, z, c'' ++ b :: w2, by simp, hyz, ?_⟩
          have := EqvL.pick (ys1 := u1 ++ c'') (ys2 := w2) hab (by simpa [List.append_assoc] using rm)
          simpa [List.append_assoc] using this

theorem eqvD_remove {N : Type} (r : N → N → Prop) :
    ∀ (ys1 : List (Nat × Expr N)) {ys2 : List (Nat × Expr N)} {k : Nat} {y : Expr N} {zs : List (Nat × Expr N)},
      EqvD r (ys1 ++ (k, y) :: ys2) zs →
      ∃ zs1 z zs2, zs = zs1 ++ (k, z) :: zs2 ∧ Eqv r y z ∧ EqvD r (ys1 ++ ys2) (zs1 ++ zs2)
  | [], _, _, _, _, h => by
    cases h with
    | pick hyz t => exact ⟨_, _, _, rfl, hyz, t⟩
  | (ka, a) :: t0, ys2, k, y, zs, h => by
    cases h with
    | pick hab t =>
      rename_i b w1 w2
      obtain ⟨u1, z, u2, hw, hyz, rm⟩ := eqvD_remove r t0 t
      rcases List.append_eq_append_iff.1 hw with ⟨a', hu1, hw2⟩ | ⟨c', hw1, hz⟩
      · subst hu1; subst hw2
        refine ⟨w1 ++ (ka, b) :: a', z, u2, by simp, hyz, ?_⟩
        have := EqvD.pick (k := ka) (ys1 := w1) (ys2 := a' ++ u2) hab (by simpa [List.append_assoc] using rm)
        simpa [List.append_assoc] using this
      · cases c' with
        | nil =>
          simp at hw1 hz
          subst hw1; subst hz
          refine ⟨w1 ++ [(ka, b)], z, u2, by simp, hyz, ?_⟩
          have := EqvD.pick (k := ka) (ys1 := w1) (ys2 := u2) hab rm
          simpa using this
        | cons z' c'' =>
          simp at hz
          obtain ⟨rfl, rfl⟩ := hz
          subst hw1
          refine ⟨u1, z, c'' ++ (ka, b) :: w2, by simp, hyz, ?_⟩
          have := EqvD.pick (k := ka) (ys1 := u1 ++ c'') (ys2 := w2) hab (by simpa [List.append_assoc] using rm)
          simpa [List.append_assoc] using this

mutual
theorem eqv_trans {N : Type} (r : N → N → Prop) (hs : ∀ a b, r a b → r b a) (ht : ∀ a b c, r a b → r b c → r a c) :
    ∀ {e1 e2 e3 : Expr N}, Eqv r e1 e2 → Eqv r e2 e3 → Eqv r e1 e3
  | _, _, _, .lit k, h2 => h2
  | _, _, _, .ref h, h2 => by
    cases h2 with
    | ref h' => exact Eqv.ref (ht _ _ _ h h')
  | _, _, _, .dict h, h2 => by
    cases h2 with
    | dict h' => exact Eqv.dict (eqvD_trans r hs ht h h')
  | _, _, _, .lst h, h2 => by
    cases h2 with
    | lst h' => exact Eqv.lst (eqvL_trans r hs ht h h')
theorem eqvL_trans {N : Type} (r : N → N → Prop) (hs : ∀ a b, r a b → r b a) (ht : ∀ a b c, r a b → r b c → r a c) :
    ∀ {xs ys zs : List (Expr N)}, EqvL r xs ys → EqvL r ys zs → EqvL r xs zs
  | _, _, _, .nil, h2 => h2
  | _, _, _, @EqvL.pick _ _ x y xs ys1 ys2 h t, h2 => by
    obtain ⟨zs1, z, zs2, rfl, hyz, rm⟩ := eqvL_remove r ys1 h2
    exact EqvL.pick (eqv_trans r hs ht h hyz) (eqvL_trans r hs ht t rm)
theorem eqvD_trans {N : Type} (r : N → N → Prop) (hs : ∀ a b, r a b → r b a) (ht : ∀ a b c, r a b → r b c → r a c) :
    ∀ {xs ys zs : List (Nat × Expr N)}, EqvD r xs ys → EqvD r ys zs → EqvD r xs zs
  | _, _, _, .nil, h2 => h2
  | _, _, _, @EqvD.pick _ _ k x y xs ys1 ys2 h t, h2 => by
    obtain ⟨zs1, z, zs2, rfl, hyz, rm⟩ := eqvD_remove r ys1 h2
    exact EqvD.pick (eqv_trans r hs ht h hyz) (eqvD_trans r hs ht t rm)
end
