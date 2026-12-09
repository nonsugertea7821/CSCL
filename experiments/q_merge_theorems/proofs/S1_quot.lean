:= by
  constructor
  · rintro ⟨x0, y0, e1, e2, h⟩
    exact ⟨x0, y0, h, s.iseqv.symm (Quotient.exact e1), s.iseqv.symm (Quotient.exact e2)⟩
  · rintro ⟨x', y', h, hx, hy⟩
    exact ⟨x', y', Quotient.sound (s.iseqv.symm hx), Quotient.sound (s.iseqv.symm hy), h⟩
