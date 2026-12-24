import Word

/-! From a concept to machine code by a dictionary. A concept says what holds between inputs and result;
an entry of the dictionary gives code and the proof that the code does it. The code is that of x86-64. -/

set_option autoImplicit false

namespace Cscl.Machine

abbrev W := BitVec 64

/-! ## Concepts: no word about how -/

@[word] def sum (x y r : BitVec 64) : Prop := r = x + y
@[word] def product (x y r : BitVec 64) : Prop := r = x * y
/-- The product of the sum and `y`: made of the two words by "there is" and "and". -/
@[word] def sum_product (x y r : BitVec 64) : Prop := ∃ m, sum x y m ∧ product m y r

/-! ## The machine: what its instructions do, and their bytes -/

inductive Reg where | rax | rdi | rsi
  deriving DecidableEq
inductive Op where
  | mov (to frm : Reg) | add (to frm : Reg) | mul (to frm : Reg)

structure State where
  (rax rdi rsi : W)

def State.get (s : State) : Reg → W | .rax => s.rax | .rdi => s.rdi | .rsi => s.rsi
def State.set (s : State) (r : Reg) (v : W) : State :=
  match r with | .rax => { s with rax := v } | .rdi => { s with rdi := v } | .rsi => { s with rsi := v }

def Op.run : Op → State → State
  | .mov a b, s => s.set a (s.get b)
  | .add a b, s => s.set a (s.get a + s.get b)
  | .mul a b, s => s.set a (s.get a * s.get b)

def exec (c : List Op) (s : State) : State := c.foldl (fun s o => o.run s) s

def Reg.num : Reg → Nat | .rax => 0 | .rdi => 7 | .rsi => 6
def Op.bytes : Op → List Nat
  | .mov a b => [0x48, 0x89, 0xC0 + 8 * b.num + a.num]
  | .add a b => [0x48, 0x01, 0xC0 + 8 * b.num + a.num]
  | .mul a b => [0x48, 0x0F, 0xAF, 0xC0 + 8 * a.num + b.num]
def bytes (c : List Op) : List Nat := c.flatMap Op.bytes ++ [0xC3]

/-! ## The dictionary -/

/-- Inputs in `rdi` and `rsi`, result in `rax`; `rsi` is kept, so that entries can be joined. -/
structure Entry (R : W → W → W → Prop) where
  code : List Op
  does : ∀ s, R s.rdi s.rsi (exec code s).rax
  keeps : ∀ s, (exec code s).rsi = s.rsi

def sum_entry : Entry sum := ⟨[.mov .rax .rdi, .add .rax .rsi], fun _ => rfl, fun _ => rfl⟩
def product_entry : Entry product := ⟨[.mov .rax .rdi, .mul .rax .rsi], fun _ => rfl, fun _ => rfl⟩

/-- "there is" and "and" between concepts become one code after the other. -/
def Entry.join {R Q : W → W → W → Prop} (e : Entry R) (f : Entry Q) :
    Entry fun x y r => ∃ m, R x y m ∧ Q m y r where
  code := e.code ++ .mov .rdi .rax :: f.code
  does s := by
    refine ⟨(exec e.code s).rax, e.does s, ?_⟩
    have := f.does ((Op.mov .rdi .rax).run (exec e.code s))
    have k := e.keeps s
    simp only [exec, Op.run, State.set, State.get] at this k
    simp only [k] at this
    simpa [exec, List.foldl_append, Op.run, State.set, State.get, k] using this
  keeps s := by
    have := f.keeps ((Op.mov .rdi .rax).run (exec e.code s))
    have k := e.keeps s
    simp only [exec, Op.run, State.set, State.get] at this k
    simp only [k] at this
    simpa [exec, List.foldl_append, Op.run, State.set, State.get, k] using this

/-- No code is written for the new word: it follows from its definition. -/
def sum_product_entry : Entry sum_product := sum_entry.join product_entry

/-- Code that does something else has no entry. -/
theorem wrong_code (e : Entry product) : e.code ≠ sum_entry.code := fun h => by
  have := e.does ⟨0, 1, 1⟩
  rw [h] at this
  exact absurd this (by unfold product; decide)

/-- One concept may have several codes: the dictionary has to choose. -/
def sum_entry' : Entry sum :=
  ⟨[.mov .rax .rsi, .add .rax .rdi], fun _ => BitVec.add_comm _ _, fun _ => rfl⟩

/-- A concept may allow no code at all: nothing is result here. -/
theorem no_entry (R : W → W → W → Prop) (x y : W) (h : ∀ r, ¬ R x y r) : Entry R → False :=
  fun e => h _ (e.does ⟨0, x, y⟩)

end Cscl.Machine
