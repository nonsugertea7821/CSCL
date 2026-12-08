namespace M
def same (a b : Fin 2) : Bool := ([] : List (Nat × Nat)).contains (a.val, b.val)
def above (a b : Fin 2) : Bool := ([] : List (Nat × Nat)).contains (a.val, b.val)
def ex (a : Fin 2) : Bool := ([] : List Nat).contains a.val
def refer (a b : Fin 2) : Bool := ([] : List (Nat × Nat)).contains (a.val, b.val)
def depend (a b : Fin 2) : Bool := ([(0, 1), (1, 0)] : List (Nat × Nat)).contains (a.val, b.val)
def part (a b : Fin 2) : Bool := ([] : List (Nat × Nat)).contains (a.val, b.val)
def after (a b : Fin 2) : Bool := ([] : List (Nat × Nat)).contains (a.val, b.val)
def involve (a b : Fin 2) : Bool := ([] : List (Nat × Nat)).contains (a.val, b.val)
example : (∀ v_var1 : Fin 2, ((ex v_var1 = true)) → ((same v_var1 v_var1 = true))) := by decide
example : (∀ v_var1 : Fin 2, ((same v_var1 v_var1 = true)) → ((ex v_var1 = true))) := by decide
example : (∀ v_var1 v_var3 v_var2 : Fin 2, ((part v_var1 v_var3 = true) ∧ (part v_var3 v_var2 = true)) → ((part v_var1 v_var2 = true))) := by decide
example : (∀ v_var1 v_var3 v_var2 : Fin 2, ((after v_var1 v_var3 = true) ∧ (after v_var3 v_var2 = true)) → ((after v_var1 v_var2 = true))) := by decide
example : (∀ v_var1 v_var2 : Fin 2, ((part v_var1 v_var2 = true) ∧ (part v_var2 v_var1 = true)) → ((same v_var1 v_var2 = true))) := by decide
example : (∀ v_var1 v_var2 : Fin 2, ((after v_var1 v_var2 = true)) → ((¬ (after v_var2 v_var1 = true)))) := by decide
example : (∀ v_var1 v_var2 : Fin 2, ((ex v_var1 = true) ∧ (depend v_var1 v_var2 = true)) → ((ex v_var2 = true))) := by decide
example : (∀ v_var1 v_var2 : Fin 2, ((ex v_var1 = true) ∧ (involve v_var1 v_var2 = true)) → ((ex v_var2 = true))) := by decide
example : (∀ v_var1 v_var2 : Fin 2, ((above v_var1 v_var2 = true)) → ((¬ (above v_var2 v_var1 = true)))) := by decide
example : (∀ v_var1 v_var2 v_var3 : Fin 2, ((above v_var1 v_var2 = true) ∧ (above v_var2 v_var3 = true)) → ((above v_var1 v_var3 = true))) := by decide
example : ¬ (∀ v_a v_b v_c : Fin 2, ((depend v_a v_b = true) ∧ (depend v_b v_c = true)) → ((depend v_a v_c = true))) := by decide
end M
