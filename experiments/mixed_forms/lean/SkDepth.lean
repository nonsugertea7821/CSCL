/- #274 の限界: 橋渡しの規則の下で、導く項の入れ子の深さが 1 が限界であること。
   モデル: 項は定数か sk(関係の番号, 項, 項)。文は、元の関係の文 s r x y、事実の個体の文 fv f r・ff f x・ft f y、主張の文 st f。
   元の規則 SR は、頭の項を前提の項から取るだけで、新しい項を作らない（仮定 SR_keeps）。
   橋渡しの規則（Reach の rf・fr）と、F の主張（claim）は、experiments/mixed_forms/mixed.py と同じ形。 -/
namespace SkDepth

inductive Term
  | c : Nat → Term
  | sk : Nat → Term → Term → Term

def Term.depth : Term → Nat
  | .c _ => 0
  | .sk _ x y => 1 + max x.depth y.depth

inductive Fact
  | s : Nat → Term → Term → Fact
  | fv : Term → Nat → Fact
  | ff : Term → Term → Fact
  | ft : Term → Term → Fact
  | st : Term → Fact

section
variable (Base : Nat → Term → Term → Prop)            -- 世界の基の文
variable (SR : List (Nat × Term × Term) → Nat × Term × Term → Prop)   -- 元の規則（前提の並び → 頭）
variable (B : Nat → Prop)                              -- 橋渡しの宣言 bridged

/-- 導く文の集合（橋渡しの範囲は、元の関係の文だけ）。 -/
inductive Reach : Fact → Prop
  | base : Base r x y → Reach (.s r x y)
  | rule : SR ps (r, x, y) → (∀ p ∈ ps, Reach (.s p.1 p.2.1 p.2.2)) → Reach (.s r x y)
  | rfv : Reach (.s r x y) → B r → Reach (.fv (.sk r x y) r)
  | rff : Reach (.s r x y) → B r → Reach (.ff (.sk r x y) x)
  | rft : Reach (.s r x y) → B r → Reach (.ft (.sk r x y) y)
  | fr : Reach (.fv f r) → Reach (.ff f x) → Reach (.ft f y) → B r → Reach (.s r x y)
  | claim : Reach (.fv f r) → Reach (.st f)

def Inv : Fact → Prop
  | .s _ x y => x.depth = 0 ∧ y.depth = 0
  | .fv f _ => f.depth ≤ 1
  | .ff f x => f.depth ≤ 1 ∧ x.depth = 0
  | .ft f y => f.depth ≤ 1 ∧ y.depth = 0
  | .st f => f.depth ≤ 1

/-- 元の規則は、新しい項を作らない（頭の項は、前提のどれかの項）。 -/
def Keeps : Prop := ∀ ps r x y, SR ps (r, x, y) → (∀ p ∈ ps, p.2.1.depth = 0 ∧ p.2.2.depth = 0) → x.depth = 0 ∧ y.depth = 0

/-- 橋渡しの範囲を元の関係の文に絞ると、導く項の深さは 1 以下。 -/
theorem depth_le_one (hBase : ∀ r x y, Base r x y → x.depth = 0 ∧ y.depth = 0) (hSR : Keeps SR) :
    ∀ f, Reach Base SR B f → Inv f := by
  intro f h
  induction h with
  | base hb => exact hBase _ _ _ hb
  | rule hr hp ih =>
      exact hSR _ _ _ _ hr (fun p hp' => ih p hp')
  | rfv h' _ ih =>
      obtain ⟨hx, hy⟩ := ih
      simp [Inv, Term.depth, hx, hy]
  | rff h' _ ih =>
      obtain ⟨hx, hy⟩ := ih
      simp [Inv, Term.depth, hx, hy]
  | rft h' _ ih =>
      obtain ⟨hx, hy⟩ := ih
      simp [Inv, Term.depth, hx, hy]
  | fr _ h2 h3 _ _ ih2 ih3 => exact ⟨ih2.2, ih3.2⟩
  | claim _ ih => exact ih
end

/-- 橋渡しの範囲を、主張の文 st にも広げた体系（橋渡しの範囲が、事実の個体を引数に取る関係を含む）。 -/
inductive Reach2 (Base : Nat → Term → Term → Prop) : Fact → Prop
  | base : Base r x y → Reach2 Base (.s r x y)
  | rfv : Reach2 Base (.s r x y) → Reach2 Base (.fv (.sk r x y) r)
  | claim : Reach2 Base (.fv f r) → Reach2 Base (.st f)
  | lift : Reach2 Base (.st f) → Reach2 Base (.fv (.sk 0 f f) 0)

/-- 範囲を広げると、導く項の深さに上限がない（どの n にも、深さ n の項を持つ文がある）。 -/
theorem unbounded (Base : Nat → Term → Term → Prop) (h0 : Base 0 (.c 0) (.c 0)) :
    ∀ n, ∃ f, Reach2 Base (.st f) ∧ f.depth = n + 1 := by
  intro n
  induction n with
  | zero => exact ⟨.sk 0 (.c 0) (.c 0), .claim (.rfv (.base h0)), by simp [Term.depth]⟩
  | succ n ih =>
      obtain ⟨f, hf, hd⟩ := ih
      exact ⟨.sk 0 f f, .claim (.lift hf), by simp [Term.depth, hd]; omega⟩

#print axioms depth_le_one
#print axioms unbounded
end SkDepth
