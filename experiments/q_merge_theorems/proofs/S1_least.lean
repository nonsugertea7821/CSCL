:= by
  intro hRS hS x y h
  obtain ⟨x', y', h0, hx, hy⟩ := h
  exact hS x' x y' y (s.iseqv.symm hx) (s.iseqv.symm hy) (hRS x' y' h0)
