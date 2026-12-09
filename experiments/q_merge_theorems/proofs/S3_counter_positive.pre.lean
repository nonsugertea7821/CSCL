/-- 反例で使う同値: 2で割った商が同じ。 -/
def halfSetoid : Setoid Nat := ⟨fun a b => a / 2 = b / 2, ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩⟩
