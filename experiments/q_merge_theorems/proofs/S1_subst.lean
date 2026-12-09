:= by
  intro x x' y y' hx hy h
  obtain ⟨x0, y0, h0, hx0, hy0⟩ := h
  exact ⟨x0, y0, h0, s.iseqv.trans (s.iseqv.symm hx) hx0, s.iseqv.trans (s.iseqv.symm hy) hy0⟩
