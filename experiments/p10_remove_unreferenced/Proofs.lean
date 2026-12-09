/- 実験 P10 事前登録: 証明する命題。証明を書いたもの。命題の文は Statements.lean と同じ。
   実験Q・R と同じ `Lit`・`Rule`・`Rule.holds`（規則を含意として読んだ成り立ち）を使う。Mathlib は使わない。
   結果を見たあとで命題の文を変えるときは、理由を commit のメッセージに書き、元の文は消さない。 -/

universe u

abbrev Model (α : Type u) (ι : Type) := ι → α → α → Prop

inductive Lit (ι : Type) where
  | pos (r : ι) (x y : Nat)
  | neg (r : ι) (x y : Nat)
  | neq (x y : Nat)
  | cntLe (r : ι) (x : Nat) (n : Nat)

structure Rule (ι : Type) where
  body : List (Lit ι)
  head : List (ι × Nat × Nat)

def Lit.holds {α : Type u} {ι : Type} (M : Model α ι) (v : Nat → α) : Lit ι → Prop
  | .pos r x y => M r (v x) (v y)
  | .neg r x y => ¬ M r (v x) (v y)
  | .neq x y => v x ≠ v y
  | .cntLe r x n => ¬ ∃ l : List α, l.Nodup ∧ l.length = n + 1 ∧ ∀ y ∈ l, M r (v x) y

def Rule.holds {α : Type u} {ι : Type} (M : Model α ι) (ρ : Rule ι) : Prop :=
  ∀ v : Nat → α, (∀ l ∈ ρ.body, l.holds M v) → ∀ h ∈ ρ.head, M h.1 (v h.2.1) (v h.2.2)

/-- 文が mention する変数（個数の限定の n は数なので、変数は x だけ）。 -/
def Lit.mentions {ι : Type} : Lit ι → Nat → Prop
  | .pos _ x y, n => n = x ∨ n = y
  | .neg _ x y, n => n = x ∨ n = y
  | .neq x y, n => n = x ∨ n = y
  | .cntLe _ x _, n => n = x

/-- 規則に現れる変数（前提と頭）。 -/
def Rule.vars {ι : Type} (ρ : Rule ι) (n : Nat) : Prop :=
  (∃ l ∈ ρ.body, l.mentions n) ∨ ∃ h ∈ ρ.head, n = h.2.1 ∨ n = h.2.2

/-- 変数の範囲が肯定の前提で限られている規則（range-restricted）:
    規則に現れる各変数が、肯定の原子の前提のどれかに現れる。 -/
def Rule.safe {ι : Type} (ρ : Rule ι) : Prop :=
  ∀ n, ρ.vars n → ∃ r x y, Lit.pos r x y ∈ ρ.body ∧ (n = x ∨ n = y)

/-- 参照されない要素: どの関係の文にも、始点にも終点にも現れない。 -/
def Unref {α : Type u} {ι : Type} (M : Model α ι) (e : α) : Prop :=
  ∀ r x, ¬ M r e x ∧ ¬ M r x e

/-- 要素 e を消した世界。 -/
def restrict {α : Type u} {ι : Type} (M : Model α ι) (e : α) : Model {x : α // x ≠ e} ι :=
  fun r a b => M r a.1 b.1

/-- e でない要素の並びを、部分型の並びに持ち上げる。 -/
def liftNe {α : Type u} (e : α) : (l : List α) → (∀ y ∈ l, y ≠ e) → List {x : α // x ≠ e}
  | [], _ => []
  | y :: l, h => ⟨y, h y (List.mem_cons_self ..)⟩ ::
      liftNe e l (fun z hz => h z (List.mem_cons_of_mem _ hz))

theorem liftNe_map {α : Type u} (e : α) :
    ∀ (l : List α) (h : ∀ y ∈ l, y ≠ e), (liftNe e l h).map Subtype.val = l := by
  intro l
  induction l with
  | nil => intro h; rfl
  | cons y l ih => intro h; simp [liftNe, ih]

theorem cnt_restrict {α : Type u} {ι : Type} (M : Model α ι) (e : α) (hu : Unref M e) (r : ι)
    (a : {x : α // x ≠ e}) (n : Nat) :
    (∃ l : List {x : α // x ≠ e}, l.Nodup ∧ l.length = n + 1 ∧ ∀ y ∈ l, restrict M e r a y) ↔
    (∃ l : List α, l.Nodup ∧ l.length = n + 1 ∧ ∀ y ∈ l, M r a.1 y) := by
  constructor
  · rintro ⟨l, hn, hl, hy⟩
    refine ⟨l.map Subtype.val, ?_, by simpa using hl, ?_⟩
    · exact List.Pairwise.map Subtype.val (fun a b h h' => h (Subtype.ext h')) hn
    · intro y hy'
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy'
      exact hy z hz
  · rintro ⟨l, hn, hl, hy⟩
    have hne : ∀ y ∈ l, y ≠ e := by
      intro y hy' heq
      subst heq
      exact (hu r a.1).2 (hy _ hy')
    have hm := liftNe_map e l hne
    refine ⟨liftNe e l hne, ?_, ?_, ?_⟩
    · have key : ∀ a b : {x : α // x ≠ e}, a.1 ≠ b.1 → a ≠ b := fun a b h h' => h (congrArg Subtype.val h')
      have hn' : List.Pairwise (fun a b : α => a ≠ b) ((liftNe e l hne).map Subtype.val) := by
        rw [hm]; exact hn
      exact List.Pairwise.of_map Subtype.val key hn'
    · have := congrArg List.length hm
      rw [List.length_map] at this
      rw [this]; exact hl
    · intro y hy'
      have : y.1 ∈ l := by rw [← hm]; exact List.mem_map.mpr ⟨y, hy', rfl⟩
      exact hy y.1 this

theorem lit_iff {α : Type u} {ι : Type} (M : Model α ι) (e : α) (hu : Unref M e)
    (v' : Nat → {x : α // x ≠ e}) (l : Lit ι) :
    l.holds (restrict M e) v' ↔ l.holds M (fun n => (v' n).1) := by
  cases l with
  | pos r x y => exact Iff.rfl
  | neg r x y => exact Iff.rfl
  | neq x y => exact ⟨fun h h' => h (Subtype.ext h'), fun h h' => h (congrArg Subtype.val h')⟩
  | cntLe r x n =>
    show ¬ _ ↔ ¬ _
    exact not_congr (cnt_restrict M e hu r (v' x) n)

theorem lit_congr {α : Type u} {ι : Type} (M : Model α ι) (v w : Nat → α) (l : Lit ι)
    (h : ∀ n, l.mentions n → v n = w n) : l.holds M v ↔ l.holds M w := by
  cases l with
  | pos r x y =>
    have hx := h x (Or.inl rfl); have hy := h y (Or.inr rfl)
    simp only [Lit.holds, hx, hy]
  | neg r x y =>
    have hx := h x (Or.inl rfl); have hy := h y (Or.inr rfl)
    simp only [Lit.holds, hx, hy]
  | neq x y =>
    have hx := h x (Or.inl rfl); have hy := h y (Or.inr rfl)
    simp only [Lit.holds, hx, hy]
  | cntLe r x n =>
    have hx := h x rfl
    simp only [Lit.holds, hx]

/-- P10: 参照されない要素を消しても、変数の範囲が肯定の前提で限られている規則の成り立ちは変わらない。
    否定・≠・個数の限定の前提をもつ規則でも成り立つ（変数の範囲の条件だけを使う）。 -/
theorem P10_remove {α : Type u} {ι : Type} (M : Model α ι) (e : α) (hu : Unref M e)
    (ρ : Rule ι) (hs : ρ.safe) : ρ.holds M ↔ ρ.holds (restrict M e) := by
  constructor
  · intro hM v' hb h hh
    exact hM (fun n => (v' n).1) (fun l hl => (lit_iff M e hu v' l).mp (hb l hl)) h hh
  · intro hM' v hb h hh
    have A : ∀ n, ρ.vars n → v n ≠ e := by
      intro n hn
      obtain ⟨r, x, y, hp, hnx⟩ := hs n hn
      have hbp : M r (v x) (v y) := hb _ hp
      rcases hnx with rfl | rfl
      · intro heq; rw [heq] at hbp; exact (hu r _).1 hbp
      · intro heq; rw [heq] at hbp; exact (hu r _).2 hbp
    by_cases hne : Nonempty {x : α // x ≠ e}
    · obtain ⟨d⟩ := hne
      classical
      let v' : Nat → {x : α // x ≠ e} := fun n => if hv : v n = e then d else ⟨v n, hv⟩
      have hval : ∀ n, ρ.vars n → (v' n).1 = v n := by
        intro n hn
        simp [v', A n hn]
      have hb' : ∀ l ∈ ρ.body, l.holds (restrict M e) v' := by
        intro l hl
        refine (lit_iff M e hu v' l).mpr ?_
        exact (lit_congr M v (fun n => (v' n).1) l
          (fun n hmn => (hval n (Or.inl ⟨l, hl, hmn⟩)).symm)).mp (hb l hl)
      have := hM' v' hb' h hh
      change M h.1 (v' h.2.1).1 (v' h.2.2).1 at this
      rw [hval h.2.1 (Or.inr ⟨h, hh, Or.inl rfl⟩), hval h.2.2 (Or.inr ⟨h, hh, Or.inr rfl⟩)] at this
      exact this
    · exfalso
      exact hne ⟨⟨v h.2.1, A _ (Or.inr ⟨h, hh, Or.inl rfl⟩)⟩⟩

/-- P10b: 条件を外せない。変数の範囲が肯定の前提で限られていない規則（前提が否定だけ）では、
    参照されない要素を消すと、成り立ちが変わりうる。 -/
theorem P10b_needs_safe :
    ∃ (M : Model Bool Bool) (e : Bool) (ρ : Rule Bool), Unref M e ∧ ¬ ρ.safe ∧
      ¬ ρ.holds M ∧ ρ.holds (restrict M e) := by
  refine ⟨fun r a b => r = true ∧ a = false ∧ b = false, true,
    ⟨[Lit.neg false 0 0], [(true, 0, 0)]⟩, ?_, ?_, ?_, ?_⟩
  · intro r x
    constructor
    · rintro ⟨_, h, _⟩; exact absurd h (by decide)
    · rintro ⟨_, _, h⟩; exact absurd h (by decide)
  · intro hs
    obtain ⟨r, x, y, hp, _⟩ := hs 0 (Or.inl ⟨Lit.neg false 0 0, by simp, Or.inl rfl⟩)
    simp at hp
  · intro hM
    have := hM (fun _ => true) (by intro l hl; simp at hl; subst hl; simp [Lit.holds])
      (true, 0, 0) (by simp)
    exact absurd this.2.1 (by decide)
  · intro v hb h hh
    simp at hh
    subst hh
    have h0 := (v 0).2
    have : (v 0).1 = false := by
      cases hv : (v 0).1 with
      | false => rfl
      | true => exact absurd hv h0
    exact ⟨rfl, this, this⟩
