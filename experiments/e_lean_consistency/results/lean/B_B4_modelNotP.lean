namespace M
def same (a b : Fin 1) : Bool := ([(0, 0)] : List (Nat × Nat)).contains (a.val, b.val)
def above (a b : Fin 1) : Bool := ([] : List (Nat × Nat)).contains (a.val, b.val)
def ex (a : Fin 1) : Bool := ([0] : List Nat).contains a.val
def refer (a b : Fin 1) : Bool := ([] : List (Nat × Nat)).contains (a.val, b.val)
def depend (a b : Fin 1) : Bool := ([(0, 0)] : List (Nat × Nat)).contains (a.val, b.val)
def part (a b : Fin 1) : Bool := ([(0, 0)] : List (Nat × Nat)).contains (a.val, b.val)
def after (a b : Fin 1) : Bool := ([] : List (Nat × Nat)).contains (a.val, b.val)
def involve (a b : Fin 1) : Bool := ([(0, 0)] : List (Nat × Nat)).contains (a.val, b.val)
example : (∀ v_var1 : Fin 1, ((ex v_var1 = true)) → ((same v_var1 v_var1 = true))) := by decide
example : (∀ v_var1 : Fin 1, ((same v_var1 v_var1 = true)) → ((ex v_var1 = true))) := by decide
example : (∀ v_var1 v_var3 v_var2 : Fin 1, ((part v_var1 v_var3 = true) ∧ (part v_var3 v_var2 = true)) → ((part v_var1 v_var2 = true))) := by decide
example : (∀ v_var1 v_var3 v_var2 : Fin 1, ((after v_var1 v_var3 = true) ∧ (after v_var3 v_var2 = true)) → ((after v_var1 v_var2 = true))) := by decide
example : (∀ v_var1 v_var2 : Fin 1, ((part v_var1 v_var2 = true) ∧ (part v_var2 v_var1 = true)) → ((same v_var1 v_var2 = true))) := by decide
example : (∀ v_var1 v_var2 : Fin 1, ((after v_var1 v_var2 = true)) → ((¬ (after v_var2 v_var1 = true)))) := by decide
example : (∀ v_var1 v_var2 : Fin 1, ((ex v_var1 = true) ∧ (depend v_var1 v_var2 = true)) → ((ex v_var2 = true))) := by decide
example : (∀ v_var1 v_var2 : Fin 1, ((ex v_var1 = true) ∧ (involve v_var1 v_var2 = true)) → ((ex v_var2 = true))) := by decide
example : (∀ v_var1 v_var2 : Fin 1, ((above v_var1 v_var2 = true)) → ((¬ (above v_var2 v_var1 = true)))) := by decide
example : (∀ v_var1 v_var2 v_var3 : Fin 1, ((above v_var1 v_var2 = true) ∧ (above v_var2 v_var3 = true)) → ((above v_var1 v_var3 = true))) := by decide
example : ¬ (∀ v_s v_c v_z : Fin 1, ((depend v_s v_c = true) ∧ (part v_z v_s = true) ∧ (part v_z v_c = true)) → (False)) := by decide
end M
