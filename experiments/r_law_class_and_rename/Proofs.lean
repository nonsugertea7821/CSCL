/- 実験Q 事前登録: 証明する命題（形式化した文）。証明はまだ書かない（sorry）。
   結果を見たあとで、命題の文を変えるときは、理由を commit のメッセージに書き、元の文は消さない。
   Mathlib は使わない（Lean の標準ライブラリのみ）。 -/

universe u

/-- 関係の名前の型 ι、要素の型 α 上の解釈（2項の関係）。 -/
abbrev Model (α : Type u) (ι : Type) := ι → α → α → Prop

/-- 同値 s の下で、関係 R を各引数で閉じたもの（実験P の eq_R）。 -/
def eqView {α : Type u} (s : Setoid α) (R : α → α → Prop) : α → α → Prop :=
  fun x y => ∃ x' y', R x' y' ∧ s.r x x' ∧ s.r y y'

/-- 置換可能性: 同値な要素を、各引数で入れ替えても、関係が変わらない。 -/
def Subst {α : Type u} (s : Setoid α) (R : α → α → Prop) : Prop :=
  ∀ x x' y y', s.r x x' → s.r y y' → R x y → R x' y'

/-- 併合した世界: 要素を同値類にし、類の間の関係は、代表のどれかが関係すること。 -/
def quotModel {α : Type u} {ι : Type} (s : Setoid α) (M : Model α ι) : Model (Quotient s) ι :=
  fun r a b => ∃ x y, Quotient.mk s x = a ∧ Quotient.mk s y = b ∧ M r x y

/-- 規則の言語の断片。変数は番号。原子は2項。 -/
inductive Lit (ι : Type) where
  | pos (r : ι) (x y : Nat)          -- r(x,y)
  | neg (r : ι) (x y : Nat)          -- ¬r(x,y)（書かれていない）
  | neq (x y : Nat)                  -- same の否定（x ≠ y）
  | cntLe (r : ι) (x : Nat) (n : Nat) -- r(x,·) を満たす相手が n 個以下

structure Rule (ι : Type) where
  body : List (Lit ι)
  head : List (ι × Nat × Nat)        -- 導く（または求める）文。肯定のみ

def Lit.holds {α : Type u} {ι : Type} (M : Model α ι) (v : Nat → α) : Lit ι → Prop
  | .pos r x y => M r (v x) (v y)
  | .neg r x y => ¬ M r (v x) (v y)
  | .neq x y => v x ≠ v y
  | .cntLe r x n => ¬ ∃ l : List α, l.Nodup ∧ l.length = n + 1 ∧ ∀ y ∈ l, M r (v x) y

/-- 規則が成り立つ: 前提を満たす束縛では、頭の文がすべて成り立つ。 -/
def Rule.holds {α : Type u} {ι : Type} (M : Model α ι) (ρ : Rule ι) : Prop :=
  ∀ v : Nat → α, (∀ l ∈ ρ.body, l.holds M v) → ∀ h ∈ ρ.head, M h.1 (v h.2.1) (v h.2.2)

/-- 否定・≠・個数の限定を使わない、肯定の前提だけの規則。 -/
def Rule.positive {ι : Type} (ρ : Rule ι) : Prop := ∀ l ∈ ρ.body, ∃ r x y, l = Lit.pos r x y

/-- 原子の否定までを許す規則（個数の限定と ≠ を使わない）。 -/
def Rule.atomic {ι : Type} (ρ : Rule ι) : Prop :=
  ∀ l ∈ ρ.body, (∃ r x y, l = Lit.pos r x y) ∨ (∃ r x y, l = Lit.neg r x y)

/-- S1a: 元の関係は、eqView に含まれる。 -/
theorem S1_extends {α : Type u} (s : Setoid α) (R : α → α → Prop) :
    ∀ x y, R x y → eqView s R x y := by
  intro x y h
  exact ⟨x, y, h, s.iseqv.refl x, s.iseqv.refl y⟩

/-- S1b: eqView は置換可能性を満たす。 -/
theorem S1_subst {α : Type u} (s : Setoid α) (R : α → α → Prop) : Subst s (eqView s R) := by
  intro x x' y y' hx hy h
  obtain ⟨x0, y0, h0, hx0, hy0⟩ := h
  exact ⟨x0, y0, h0, s.iseqv.trans (s.iseqv.symm hx) hx0, s.iseqv.trans (s.iseqv.symm hy) hy0⟩

/-- S1c: eqView は、R を含み置換可能性を満たす関係のうち、最小である。 -/
theorem S1_least {α : Type u} (s : Setoid α) (R S : α → α → Prop) :
    (∀ x y, R x y → S x y) → Subst s S → ∀ x y, eqView s R x y → S x y := by
  intro hRS hS x y h
  obtain ⟨x', y', h0, hx, hy⟩ := h
  exact hS x' x y' y (s.iseqv.symm hx) (s.iseqv.symm hy) (hRS x' y' h0)

/-- S1d: 併合した世界の関係は、eqView を類に落としたもの。 -/
theorem S1_quot {α : Type u} {ι : Type} (s : Setoid α) (M : Model α ι) (r : ι) (x y : α) :
    quotModel s M r (Quotient.mk s x) (Quotient.mk s y) ↔ eqView s (M r) x y := by
  constructor
  · rintro ⟨x0, y0, e1, e2, h⟩
    exact ⟨x0, y0, h, s.iseqv.symm (Quotient.exact e1), s.iseqv.symm (Quotient.exact e2)⟩
  · rintro ⟨x', y', h, hx, hy⟩
    exact ⟨x', y', Quotient.sound (s.iseqv.symm hx), Quotient.sound (s.iseqv.symm hy), h⟩

theorem eqView_iff_of_subst {α : Type u} (s : Setoid α) (R : α → α → Prop) (h : Subst s R) (x y : α) :
    eqView s R x y ↔ R x y := by
  constructor
  · rintro ⟨x', y', h0, hx, hy⟩
    exact h x' x y' y (s.iseqv.symm hx) (s.iseqv.symm hy) h0
  · intro h0
    exact ⟨x, y, h0, s.iseqv.refl x, s.iseqv.refl y⟩

theorem quot_iff_of_subst {α : Type u} {ι : Type} (s : Setoid α) (M : Model α ι) (hsub : ∀ r, Subst s (M r)) (r : ι) (x y : α) :
    quotModel s M r (Quotient.mk s x) (Quotient.mk s y) ↔ M r x y := by
  constructor
  · rintro ⟨x0, y0, e1, e2, h⟩
    exact hsub r x0 x y0 y (Quotient.exact e1) (Quotient.exact e2) h
  · intro h
    exact ⟨x, y, rfl, rfl, h⟩

theorem lit_iff {α : Type u} {ι : Type} (s : Setoid α) (M : Model α ι) (hsub : ∀ r, Subst s (M r))
    (v : Nat → α) (w : Nat → Quotient s) (hv : ∀ n, w n = Quotient.mk s (v n)) (l : Lit ι)
    (hl : (∃ r x y, l = Lit.pos r x y) ∨ (∃ r x y, l = Lit.neg r x y)) :
    l.holds (quotModel s M) w ↔ l.holds M v := by
  rcases hl with ⟨r, x, y, rfl⟩ | ⟨r, x, y, rfl⟩
  · simp only [Lit.holds, hv]; exact quot_iff_of_subst s M hsub r _ _
  · simp only [Lit.holds, hv]; exact not_congr (quot_iff_of_subst s M hsub r _ _)

/-- S2: すべての関係が置換可能性を満たす世界では、原子の否定までを使う規則は、併合の前後で成り立ちが変わらない。 -/
theorem S2_preserved {α : Type u} {ι : Type} (s : Setoid α) (M : Model α ι)
    (hsub : ∀ r, Subst s (M r)) (ρ : Rule ι) (hρ : ρ.atomic) :
    ρ.holds M ↔ ρ.holds (quotModel s M) := by
  have hat : ∀ l ∈ ρ.body, (∃ r x y, l = Lit.pos r x y) ∨ (∃ r x y, l = Lit.neg r x y) := hρ
  constructor
  · intro h w hw hh hm
    have hex : ∀ n, ∃ x, Quotient.mk s x = w n := fun n => Quotient.exists_rep (w n)
    let v : Nat → α := fun n => (hex n).choose
    have hv : ∀ n, w n = Quotient.mk s (v n) := fun n => ((hex n).choose_spec).symm
    have hb : ∀ l ∈ ρ.body, l.holds M v := fun l hl => (lit_iff s M hsub v w hv l (hat l hl)).1 (hw l hl)
    have := h v hb _ hm
    simp only [hv]
    exact (quot_iff_of_subst s M hsub _ _ _).2 this
  · intro h v hb hh hm
    have hb' : ∀ l ∈ ρ.body, l.holds (quotModel s M) (fun n => Quotient.mk s (v n)) :=
      fun l hl => (lit_iff s M hsub v _ (fun _ => rfl) l (hat l hl)).2 (hb l hl)
    have := h _ hb' _ hm
    exact (quot_iff_of_subst s M hsub _ _ _).1 this

/-- 反例で使う同値: 2で割った商が同じ。 -/
def halfSetoid : Setoid Nat := ⟨fun a b => a / 2 = b / 2, ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩⟩

/-- S3: 置換可能性の仮定がないと、肯定の前提だけの規則でも、併合で成り立たなくなる例がある。 -/
theorem S3_counter_positive :
    ∃ (s : Setoid Nat) (M : Model Nat Nat) (ρ : Rule Nat),
      ρ.positive ∧ ρ.holds M ∧ ¬ ρ.holds (quotModel s M) := by
  let M : Model Nat Nat := fun r a b => match r with
    | 0 => a = 0 ∧ b = 2
    | 1 => a = 3 ∧ b = 4
    | _ => False
  let ρ : Rule Nat := ⟨[Lit.pos 0 0 1, Lit.pos 1 1 2], [(2, 0, 2)]⟩
  refine ⟨halfSetoid, M, ρ, ?_, ?_, ?_⟩
  · intro l hl
    simp only [ρ, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact ⟨0, 0, 1, rfl⟩
    · exact ⟨1, 1, 2, rfl⟩
  · intro v hb hh hm
    have h1 := hb (Lit.pos 0 0 1) (by simp [ρ])
    have h2 := hb (Lit.pos 1 1 2) (by simp [ρ])
    simp only [Lit.holds, M] at h1 h2
    omega
  · intro h
    have key := h (fun n => Quotient.mk halfSetoid (if n = 0 then 0 else if n = 1 then 2 else 4))
    have := key (by
      intro l hl
      simp only [ρ, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact ⟨0, 2, by simp, by simp, by simp [M]⟩
      · refine ⟨3, 4, ?_, by simp, by simp [M]⟩
        exact Quotient.sound (show (3:Nat) / 2 = 2 / 2 by decide)) (2, 0, 2) (by simp [ρ])
    obtain ⟨x, y, _, _, hM⟩ := this
    simp [M] at hM

/-- S4a: 置換可能性を満たす世界でも、≠ を使う規則は、併合の前後で成り立ちが変わりうる。 -/
theorem S4_counter_neq :
    ∃ (s : Setoid Nat) (M : Model Nat Nat) (ρ : Rule Nat),
      (∀ r, Subst s (M r)) ∧ (¬ (ρ.holds M ↔ ρ.holds (quotModel s M))) ∧ (∀ l ∈ ρ.body, (∃ r x y, l = Lit.pos r x y) ∨ (∃ x y, l = Lit.neq x y)) := by
  let M : Model Nat Nat := fun r a b => match r with
    | 0 => a / 2 = 0 ∧ b / 2 = 0
    | _ => False
  let ρ : Rule Nat := ⟨[Lit.pos 0 0 1, Lit.neq 0 1], [(1, 0, 1)]⟩
  have hsub : ∀ r, Subst halfSetoid (M r) := by
    intro r x x' y y' hx hy h
    cases r with
    | zero =>
      have hx' : x / 2 = x' / 2 := hx
      have hy' : y / 2 = y' / 2 := hy
      simp only [M] at h ⊢
      omega
    | succ n => simp [M] at h
  have hM : ¬ ρ.holds M := by
    intro h
    have := h (fun n => if n = 0 then 0 else 1) (by
      intro l hl
      simp only [ρ, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · simp [Lit.holds, M]
      · simp [Lit.holds]) (1, 0, 1) (by simp [ρ])
    simp [M] at this
  have hQ : ρ.holds (quotModel halfSetoid M) := by
    intro w hb hh hm
    have h1 := hb (Lit.pos 0 0 1) (by simp [ρ])
    have h2 := hb (Lit.neq 0 1) (by simp [ρ])
    simp only [Lit.holds] at h1 h2
    obtain ⟨x, y, e1, e2, hxy⟩ := h1
    simp only [M] at hxy
    exfalso
    apply h2
    rw [← e1, ← e2]
    exact Quotient.sound (show x / 2 = y / 2 by omega)
  refine ⟨halfSetoid, M, ρ, hsub, ?_, ?_⟩
  · intro h
    exact hM (h.2 hQ)
  · intro l hl
    simp only [ρ, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact Or.inl ⟨0, 0, 1, rfl⟩
    · exact Or.inr ⟨0, 1, rfl⟩

/-- S4b: 置換可能性を満たす世界でも、個数の限定を使う規則は、併合の前後で成り立ちが変わりうる。 -/
theorem S4_counter_count :
    ∃ (s : Setoid Nat) (M : Model Nat Nat) (ρ : Rule Nat),
      (∀ r, Subst s (M r)) ∧ (¬ (ρ.holds M ↔ ρ.holds (quotModel s M))) ∧ (∀ l ∈ ρ.body, (∃ r x y, l = Lit.pos r x y) ∨ (∃ r x n, l = Lit.cntLe r x n)) := by
  let M : Model Nat Nat := fun r a b => match r with
    | 0 => a / 2 = 0 ∧ b / 2 = 0
    | _ => False
  let ρ : Rule Nat := ⟨[Lit.pos 0 0 1, Lit.cntLe 0 0 1], [(1, 0, 0)]⟩
  have hsub : ∀ r, Subst halfSetoid (M r) := by
    intro r x x' y y' hx hy h
    cases r with
    | zero =>
      have hx' : x / 2 = x' / 2 := hx
      have hy' : y / 2 = y' / 2 := hy
      simp only [M] at h ⊢
      omega
    | succ n => simp [M] at h
  have hM : ρ.holds M := by
    intro v hb hh hm
    have h1 := hb (Lit.pos 0 0 1) (by simp [ρ])
    have h2 := hb (Lit.cntLe 0 0 1) (by simp [ρ])
    simp only [Lit.holds, M] at h1 h2
    exfalso
    apply h2
    refine ⟨[0, 1], by simp, by simp, ?_⟩
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> simp [M] <;> omega
  have hQ : ¬ ρ.holds (quotModel halfSetoid M) := by
    intro h
    have := h (fun _ => Quotient.mk halfSetoid 0) (by
      intro l hl
      simp only [ρ, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact ⟨0, 0, rfl, rfl, by simp [M]⟩
      · rintro ⟨l, hnd, hlen, hall⟩
        match l, hlen, hnd, hall with
        | [a, b], _, hnd, hall =>
          have ha := hall a (by simp)
          have hb := hall b (by simp)
          obtain ⟨x1, y1, e11, e12, h1⟩ := ha
          obtain ⟨x2, y2, e21, e22, h2⟩ := hb
          simp only [M] at h1 h2
          have : a = b := by
            rw [← e12, ← e22]
            exact Quotient.sound (show y1 / 2 = y2 / 2 by omega)
          subst this
          simp at hnd) (1, 0, 0) (by simp [ρ])
    obtain ⟨x, y, _, _, hh⟩ := this
    simp [M] at hh
  refine ⟨halfSetoid, M, ρ, hsub, ?_, ?_⟩
  · intro h
    exact hQ (h.1 hM)
  · intro l hl
    simp only [ρ, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact Or.inl ⟨0, 0, 1, rfl⟩
    · exact Or.inr ⟨0, 0, 1, rfl⟩

/- ===== ここから実験R の命題（事前登録。証明は sorry）===== -/

/-! ### P7: 法則の種類の判定 -/

/-- 原子（pos・neg）だけを前提とするかの判定（真偽値）。 -/
def Lit.isAtomic {ι : Type} : Lit ι → Bool
  | .pos .. => true
  | .neg .. => true
  | .neq .. => false
  | .cntLe .. => false

def Rule.atomicB {ι : Type} (ρ : Rule ι) : Bool := ρ.body.all Lit.isAtomic

/-- P7a: 判定が真なら、`Rule.atomic`（Q の定義）が成り立つ。 -/
theorem P7_sound {ι : Type} (ρ : Rule ι) : ρ.atomicB = true → ρ.atomic := by
  intro h l hl
  have h1 : Lit.isAtomic l = true := List.all_eq_true.1 h l hl
  cases l with
  | pos r x y => exact Or.inl ⟨r, x, y, rfl⟩
  | neg r x y => exact Or.inr ⟨r, x, y, rfl⟩
  | neq x y => simp [Lit.isAtomic] at h1
  | cntLe r x n => simp [Lit.isAtomic] at h1

/-- P7b: `Rule.atomic` が成り立てば、判定は真。 -/
theorem P7_complete {ι : Type} (ρ : Rule ι) : ρ.atomic → ρ.atomicB = true := by
  intro h
  apply List.all_eq_true.2
  intro l hl
  rcases h l hl with ⟨r, x, y, rfl⟩ | ⟨r, x, y, rfl⟩ <;> rfl

/-- P7c: 判定が真の規則は、置換可能な世界で、併合の前後で成り立ちが変わらない（S2 の言い換え）。 -/
theorem P7_merge_safe {α : Type u} {ι : Type} (s : Setoid α) (M : Model α ι)
    (hsub : ∀ r, Subst s (M r)) (ρ : Rule ι) (h : ρ.atomicB = true) :
    ρ.holds M ↔ ρ.holds (quotModel s M) := S2_preserved s M hsub ρ (P7_sound ρ h)

/-! ### P4: 構造の類は、名前の付け替えで変わらない -/

/-- 式の言語（辞書、リスト、リテラル、ノードへの参照）。辞書の鍵とリテラルは自然数で表す。 -/
inductive Expr (N : Type) where
  | lit (k : Nat)
  | ref (n : N)
  | dict (kvs : List (Nat × Expr N))
  | lst (es : List (Expr N))

/- 式の中の参照を付け替える。 -/
mutual
def Expr.map {N M : Type} (f : N → M) : Expr N → Expr M
  | .lit k => .lit k
  | .ref n => .ref (f n)
  | .dict kvs => .dict (Expr.mapD f kvs)
  | .lst es => .lst (Expr.mapL f es)
def Expr.mapD {N M : Type} (f : N → M) : List (Nat × Expr N) → List (Nat × Expr M)
  | [] => []
  | (k, e) :: t => (k, Expr.map f e) :: Expr.mapD f t
def Expr.mapL {N M : Type} (f : N → M) : List (Expr N) → List (Expr M)
  | [] => []
  | e :: t => Expr.map f e :: Expr.mapL f t
end

/- 式の同値。参照どうしは r で比べる。リストと辞書は、順序を問わず（並べ替えて）要素ごとに比べる。 -/
mutual
inductive Eqv {N : Type} (r : N → N → Prop) : Expr N → Expr N → Prop
  | lit (k : Nat) : Eqv r (.lit k) (.lit k)
  | ref {a b : N} : r a b → Eqv r (.ref a) (.ref b)
  | dict {xs ys : List (Nat × Expr N)} : EqvD r xs ys → Eqv r (.dict xs) (.dict ys)
  | lst {xs ys : List (Expr N)} : EqvL r xs ys → Eqv r (.lst xs) (.lst ys)
inductive EqvL {N : Type} (r : N → N → Prop) : List (Expr N) → List (Expr N) → Prop
  | nil : EqvL r [] []
  | pick {x y : Expr N} {xs ys1 ys2 : List (Expr N)} :
      Eqv r x y → EqvL r xs (ys1 ++ ys2) → EqvL r (x :: xs) (ys1 ++ y :: ys2)
inductive EqvD {N : Type} (r : N → N → Prop) : List (Nat × Expr N) → List (Nat × Expr N) → Prop
  | nil : EqvD r [] []
  | pick {k : Nat} {x y : Expr N} {xs ys1 ys2 : List (Nat × Expr N)} :
      Eqv r x y → EqvD r xs (ys1 ++ ys2) → EqvD r ((k, x) :: xs) (ys1 ++ (k, y) :: ys2)
end

/-- 構造の類の細分（分割の細分）。k 回目の同値: 前の同値で同じで、かつ、式が前の同値の下で同値。 -/
def refine {N : Type} (df : N → Expr N) : Nat → N → N → Prop
  | 0 => fun _ _ => True
  | k + 1 => fun a b => refine df k a b ∧ Eqv (refine df k) (df a) (df b)

theorem mapL_append {N M : Type} (f : N → M) (xs ys : List (Expr N)) :
    Expr.mapL f (xs ++ ys) = Expr.mapL f xs ++ Expr.mapL f ys := by
  induction xs with
  | nil => rfl
  | cons x t ih => simp [Expr.mapL, ih]

theorem mapD_append {N M : Type} (f : N → M) (xs ys : List (Nat × Expr N)) :
    Expr.mapD f (xs ++ ys) = Expr.mapD f xs ++ Expr.mapD f ys := by
  induction xs with
  | nil => rfl
  | cons x t ih => obtain ⟨k, e⟩ := x; simp [Expr.mapD, ih]

mutual
theorem eqv_map_mono {N M : Type} (f : N → M) (r : N → N → Prop) (r' : M → M → Prop)
    (hr : ∀ x y, r x y → r' (f x) (f y)) :
    ∀ {e1 e2 : Expr N}, Eqv r e1 e2 → Eqv r' (e1.map f) (e2.map f)
  | _, _, .lit k => Eqv.lit k
  | _, _, .ref h => Eqv.ref (hr _ _ h)
  | _, _, .dict h => Eqv.dict (eqvD_map_mono f r r' hr h)
  | _, _, .lst h => Eqv.lst (eqvL_map_mono f r r' hr h)
theorem eqvL_map_mono {N M : Type} (f : N → M) (r : N → N → Prop) (r' : M → M → Prop)
    (hr : ∀ x y, r x y → r' (f x) (f y)) :
    ∀ {xs ys : List (Expr N)}, EqvL r xs ys → EqvL r' (Expr.mapL f xs) (Expr.mapL f ys)
  | _, _, .nil => EqvL.nil
  | _, _, @EqvL.pick _ _ x y xs ys1 ys2 h t => by
    have h1 := eqv_map_mono f r r' hr h
    have h2 := eqvL_map_mono f r r' hr t
    rw [mapL_append] at h2
    rw [mapL_append]
    exact EqvL.pick h1 h2
theorem eqvD_map_mono {N M : Type} (f : N → M) (r : N → N → Prop) (r' : M → M → Prop)
    (hr : ∀ x y, r x y → r' (f x) (f y)) :
    ∀ {xs ys : List (Nat × Expr N)}, EqvD r xs ys → EqvD r' (Expr.mapD f xs) (Expr.mapD f ys)
  | _, _, .nil => EqvD.nil
  | _, _, @EqvD.pick _ _ k x y xs ys1 ys2 h t => by
    have h1 := eqv_map_mono f r r' hr h
    have h2 := eqvD_map_mono f r r' hr t
    rw [mapD_append] at h2
    rw [mapD_append]
    exact EqvD.pick h1 h2
end

mutual
theorem map_map {N M : Type} (σ : N → M) (τ : M → N) (hστ : ∀ n, τ (σ n) = n) :
    ∀ e : Expr N, (e.map σ).map τ = e
  | .lit k => rfl
  | .ref n => by simp [Expr.map, hστ]
  | .dict kvs => by simp [Expr.map, mapD_mapD σ τ hστ kvs]
  | .lst es => by simp [Expr.map, mapL_mapL σ τ hστ es]
theorem mapD_mapD {N M : Type} (σ : N → M) (τ : M → N) (hστ : ∀ n, τ (σ n) = n) :
    ∀ kvs : List (Nat × Expr N), Expr.mapD τ (Expr.mapD σ kvs) = kvs
  | [] => rfl
  | (k, e) :: t => by simp [Expr.mapD, map_map σ τ hστ e, mapD_mapD σ τ hστ t]
theorem mapL_mapL {N M : Type} (σ : N → M) (τ : M → N) (hστ : ∀ n, τ (σ n) = n) :
    ∀ es : List (Expr N), Expr.mapL τ (Expr.mapL σ es) = es
  | [] => rfl
  | e :: t => by simp [Expr.mapL, map_map σ τ hστ e, mapL_mapL σ τ hστ t]
end

/-- P4: ノードの名前を一対一に付け替えても（σ と τ が互いに逆。式の中の参照も付け替える）、k 回目の同値は変わらない。 -/
theorem P4_rename {N N' : Type} (σ : N → N') (τ : N' → N) (hστ : ∀ n, τ (σ n) = n) (hτσ : ∀ n, σ (τ n) = n)
    (df : N → Expr N) (df' : N' → Expr N')
    (h : ∀ n, df' (σ n) = (df n).map σ) (k : Nat) (a b : N) :
    refine df' k (σ a) (σ b) ↔ refine df k a b := by
  induction k generalizing a b with
  | zero => exact Iff.rfl
  | succ k ih =>
    show (refine df' k (σ a) (σ b) ∧ Eqv (refine df' k) (df' (σ a)) (df' (σ b))) ↔
      (refine df k a b ∧ Eqv (refine df k) (df a) (df b))
    rw [h a, h b]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(ih a b).1 h1, ?_⟩
      have h3 := eqv_map_mono τ (refine df' k) (refine df k) (fun x' y' hxy => by
        have := (ih (τ x') (τ y')).1
        rw [hτσ, hτσ] at this
        exact this hxy) h2
      rw [map_map σ τ hστ, map_map σ τ hστ] at h3
      exact h3
    · rintro ⟨h1, h2⟩
      exact ⟨(ih a b).2 h1, eqv_map_mono σ (refine df k) (refine df' k) (fun x y hxy => (ih x y).2 hxy) h2⟩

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

/-- P4b: 各 k で、`refine` は同値関係（反射・対称・推移）である。 -/
theorem P4_equiv {N : Type} (df : N → Expr N) (k : Nat) : Equivalence (refine df k) := by
  induction k with
  | zero => exact ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  | succ k ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro a
      exact ⟨ih.refl a, eqv_refl (refine df k) ih.refl _⟩
    · intro a b ⟨h1, h2⟩
      exact ⟨ih.symm h1, eqv_symm (refine df k) (fun _ _ => ih.symm) h2⟩
    · intro a b c ⟨h1, h2⟩ ⟨h3, h4⟩
      exact ⟨ih.trans h1 h3, eqv_trans (refine df k) (fun _ _ => ih.symm) (fun _ _ _ => ih.trans) h2 h4⟩
