:= by
  intro h
  apply List.all_eq_true.2
  intro l hl
  rcases h l hl with ⟨r, x, y, rfl⟩ | ⟨r, x, y, rfl⟩ <;> rfl
