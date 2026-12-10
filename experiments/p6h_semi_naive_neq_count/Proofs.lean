/- 実験 P6h-c の証明。命題の文は Statements.lean と同じ。Mathlib は使わない。 -/


universe u

/-- 関係の名前の型 ι、要素の型 α 上の解釈（2項の関係）。 -/
abbrev Model (α : Type u) (ι : Type) := ι → α → α → Prop

/-- 前提の文。肯定の原子、原子の否定、名前が違う（≠）、個数が n 個以下（実験Q の `Lit` と同じ意味）。 -/
inductive ALit (ι : Type) where
  | pos (r : ι) (x y : Nat)
  | neg (r : ι) (x y : Nat)
  | neq (x y : Nat)
  | cnt (r : ι) (x : Nat) (n : Nat)

structure ARule (ι : Type) where
  body : List (ALit ι)
  head : List (ι × Nat × Nat)

structure Prog (α : Type u) (ι : Type) where
  rules : List (ARule ι)
  facts : Model α ι

/-- 述語 R を満たす相手が n 個以下（相異なる n+1 個を取れない）。 -/
def CntLe {β : Type u} (R : β → Prop) (n : Nat) : Prop :=
  ¬ ∃ l : List β, l.Nodup ∧ l.length = n + 1 ∧ ∀ y ∈ l, R y

/-- M を否定・個数の判定に使い、肯定の前提は導出で積み上げる導出。 -/
inductive Der {α : Type u} {ι : Type} (M : Model α ι) (P : Prog α ι) : Model α ι
  | base {r a b} : P.facts r a b → Der M P r a b
  | rule (ρ : ARule ι) (hρ : ρ ∈ P.rules) (v : Nat → α)
      (hpos : ∀ r x y, ALit.pos r x y ∈ ρ.body → Der M P r (v x) (v y))
      (hneg : ∀ r x y, ALit.neg r x y ∈ ρ.body → ¬ M r (v x) (v y))
      (hneq : ∀ x y, ALit.neq x y ∈ ρ.body → v x ≠ v y)
      (hcnt : ∀ r x n, ALit.cnt r x n ∈ ρ.body → CntLe (fun y => M r (v x) y) n)
      (h : ι × Nat × Nat) (hh : h ∈ ρ.head) : Der M P h.1 (v h.2.1) (v h.2.2)

def Stable {α : Type u} {ι : Type} (P : Prog α ι) (M : Model α ι) : Prop :=
  ∀ r a b, M r a b ↔ Der M P r a b

/-- 層の割り当て: 導く関係は、肯定の前提の関係以上、否定・個数の前提の関係より後の層。 -/
def Strat {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) : Prop :=
  ∀ ρ ∈ P.rules, ∀ h ∈ ρ.head,
    (∀ r x y, ALit.pos r x y ∈ ρ.body → st r ≤ st h.1) ∧
    (∀ r x y, ALit.neg r x y ∈ ρ.body → st r < st h.1) ∧
    (∀ r x n, ALit.cnt r x n ∈ ρ.body → st r < st h.1)

def Bounded {ι : Type} (st : ι → Nat) (K : Nat) : Prop := ∀ r, st r ≤ K

inductive DerL {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) (k : Nat) (Lo : Model α ι) :
    Model α ι
  | base {r a b} : P.facts r a b → st r = k → DerL P st k Lo r a b
  | rule (ρ : ARule ι) (hρ : ρ ∈ P.rules) (v : Nat → α)
      (hposLo : ∀ r x y, ALit.pos r x y ∈ ρ.body → st r < k → Lo r (v x) (v y))
      (hposK : ∀ r x y, ALit.pos r x y ∈ ρ.body → st r = k → DerL P st k Lo r (v x) (v y))
      (hneg : ∀ r x y, ALit.neg r x y ∈ ρ.body → ¬ Lo r (v x) (v y))
      (hneq : ∀ x y, ALit.neq x y ∈ ρ.body → v x ≠ v y)
      (hcnt : ∀ r x n, ALit.cnt r x n ∈ ρ.body → CntLe (fun y => Lo r (v x) y) n)
      (h : ι × Nat × Nat) (hh : h ∈ ρ.head) (hk : st h.1 = k) :
      DerL P st k Lo h.1 (v h.2.1) (v h.2.2)

def lvl {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) : Nat → Model α ι
  | 0 => DerL P st 0 (fun _ _ _ => False)
  | k + 1 => fun r a b => lvl P st k r a b ∨ DerL P st (k + 1) (lvl P st k) r a b

/-- 第 k 層の1段: 頭の層が k の規則を、今の F に当てて、頭の文を足す。 -/
def stepK {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) (k : Nat) (F : Model α ι) :
    Model α ι :=
  fun r a b => F r a b ∨
    ∃ ρ ∈ P.rules, ∃ v : Nat → α,
      (∀ r' x y, ALit.pos r' x y ∈ ρ.body → F r' (v x) (v y)) ∧
      (∀ r' x y, ALit.neg r' x y ∈ ρ.body → ¬ F r' (v x) (v y)) ∧
      (∀ x y, ALit.neq x y ∈ ρ.body → v x ≠ v y) ∧
      (∀ r' x n, ALit.cnt r' x n ∈ ρ.body → CntLe (fun y => F r' (v x) y) n) ∧
      ∃ h ∈ ρ.head, st h.1 = k ∧ r = h.1 ∧ a = v h.2.1 ∧ b = v h.2.2

/-- f を n 回適用する（標準ライブラリに無いので定義する）。 -/
def iter {β : Type u} (f : β → β) : Nat → β → β
  | 0, x => x
  | n + 1, x => iter f n (f x)

/-- 増えなくなるまで繰り返した極限（有限回で止まるとは限らないので、n 段目の和集合で定義）。 -/
def closeK {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) (k : Nat) (F : Model α ι) :
    Model α ι :=
  fun r a b => ∃ n, iter (stepK P st k) n F r a b

/-- 評価器: 最初の事実から、層 0, 1, …, K の順に閉じる。 -/
def evalLvl {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) : Nat → Model α ι
  | 0 => closeK P st 0 P.facts
  | k + 1 => closeK P st (k + 1) (evalLvl P st k)




/-- 規則の前提を G に当てて得られる、頭の層が k の文。肯定・否定に加えて、≠（neq）・個数の限定（cnt）も G で判定する。 -/
def headOf {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) (k : Nat) (G : Model α ι) :
    Model α ι :=
  fun r a b =>
    ∃ ρ ∈ P.rules, ∃ v : Nat → α,
      (∀ r' x y, ALit.pos r' x y ∈ ρ.body → G r' (v x) (v y)) ∧
      (∀ r' x y, ALit.neg r' x y ∈ ρ.body → ¬ G r' (v x) (v y)) ∧
      (∀ x y, ALit.neq x y ∈ ρ.body → v x ≠ v y) ∧
      (∀ r' x n, ALit.cnt r' x n ∈ ρ.body → CntLe (fun y => G r' (v x) y) n) ∧
      ∃ h ∈ ρ.head, st h.1 = k ∧ r = h.1 ∧ a = v h.2.1 ∧ b = v h.2.2

/-- 上に加えて、肯定の前提のうち少なくとも1つが、増えた文 Δ に当たるもの（半素朴評価）。 -/
def headOfΔ {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) (k : Nat) (G Δ : Model α ι) :
    Model α ι :=
  fun r a b =>
    ∃ ρ ∈ P.rules, ∃ v : Nat → α,
      (∀ r' x y, ALit.pos r' x y ∈ ρ.body → G r' (v x) (v y)) ∧
      (∀ r' x y, ALit.neg r' x y ∈ ρ.body → ¬ G r' (v x) (v y)) ∧
      (∀ x y, ALit.neq x y ∈ ρ.body → v x ≠ v y) ∧
      (∀ r' x n, ALit.cnt r' x n ∈ ρ.body → CntLe (fun y => G r' (v x) y) n) ∧
      (∃ r' x y, ALit.pos r' x y ∈ ρ.body ∧ Δ r' (v x) (v y)) ∧
      ∃ h ∈ ρ.head, st h.1 = k ∧ r = h.1 ∧ a = v h.2.1 ∧ b = v h.2.2

/-- 半素朴評価の状態（F, Δ）。P6e と同じ。 -/
def sn {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) (k : Nat) (F0 : Model α ι) :
    Nat → Model α ι × Model α ι
  | 0 => (F0, fun r a b => ¬ F0 r a b ∧ headOf P st k F0 r a b)
  | n + 1 =>
    let F' : Model α ι := fun r a b => (sn P st k F0 n).1 r a b ∨ (sn P st k F0 n).2 r a b
    (F', fun r a b => ¬ F' r a b ∧ headOfΔ P st k F' (sn P st k F0 n).2 r a b)

theorem iter_succ' {β : Type u} (f : β → β) (n : Nat) (x : β) : iter f (n + 1) x = f (iter f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [show iter f (n + 1 + 1) x = iter f (n + 1) (f x) from rfl, ih]; rfl

theorem G_mono {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) (k : Nat) (F : Model α ι)
    {n m : Nat} (h : n ≤ m) {r : ι} {a b : α}
    (hn : iter (stepK P st k) n F r a b) : iter (stepK P st k) m F r a b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact hn
  | succ d ih => rw [← Nat.add_assoc, iter_succ']; exact Or.inl (ih (Nat.le_add_right _ _))

/-- 個数の限定は、集まりが小さいほど成り立ちやすい（反単調）。 -/
theorem CntLe_anti {β : Type u} {R R' : β → Prop} (hsub : ∀ y, R y → R' y) {n : Nat}
    (h : CntLe R' n) : CntLe R n := by
  rintro ⟨l, hnd, hlen, hall⟩
  exact h ⟨l, hnd, hlen, fun y hy => hsub y (hall y hy)⟩

theorem CntLe_congr {β : Type u} {R R' : β → Prop} (hiff : ∀ y, R y ↔ R' y) {n : Nat} :
    CntLe R n ↔ CntLe R' n :=
  ⟨CntLe_anti (fun y h => (hiff y).mpr h), CntLe_anti (fun y h => (hiff y).mp h)⟩

theorem G_succ {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) (k : Nat) (F0 : Model α ι)
    (n : Nat) (r : ι) (a b : α) :
    iter (stepK P st k) (n + 1) F0 r a b ↔
      (iter (stepK P st k) n F0 r a b ∨ headOf P st k (iter (stepK P st k) n F0) r a b) := by
  rw [iter_succ']; exact Iff.rfl


theorem P6h_semi_naive {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) (k : Nat)
    (F0 : Model α ι) : ∀ n,
    (∀ r a b, (sn P st k F0 n).1 r a b ↔ iter (stepK P st k) n F0 r a b) ∧
    (∀ r a b, (sn P st k F0 n).2 r a b ↔
      (iter (stepK P st k) (n + 1) F0 r a b ∧ ¬ iter (stepK P st k) n F0 r a b)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun r a b => Iff.rfl, fun r a b => ?_⟩
    show (¬ F0 r a b ∧ headOf P st k F0 r a b) ↔ _
    rw [G_succ]
    constructor
    · rintro ⟨hn, hh⟩; exact ⟨Or.inr hh, hn⟩
    · rintro ⟨h | h, hn⟩
      · exact absurd h hn
      · exact ⟨hn, h⟩
  | succ n ih =>
    obtain ⟨ihF, ihΔ⟩ := ih
    have hF' : ∀ r a b, ((sn P st k F0 n).1 r a b ∨ (sn P st k F0 n).2 r a b) ↔
        iter (stepK P st k) (n + 1) F0 r a b := by
      intro r a b
      constructor
      · rintro (h | h)
        · exact G_mono P st k F0 (Nat.le_succ n) ((ihF r a b).mp h)
        · exact ((ihΔ r a b).mp h).1
      · intro h
        by_cases hn : iter (stepK P st k) n F0 r a b
        · exact Or.inl ((ihF r a b).mpr hn)
        · exact Or.inr ((ihΔ r a b).mpr ⟨h, hn⟩)
    refine ⟨fun r a b => hF' r a b, fun r a b => ?_⟩
    show (¬ ((sn P st k F0 n).1 r a b ∨ (sn P st k F0 n).2 r a b) ∧
      headOfΔ P st k (fun r a b => (sn P st k F0 n).1 r a b ∨ (sn P st k F0 n).2 r a b)
        (sn P st k F0 n).2 r a b) ↔ _
    rw [G_succ P st k F0 (n + 1) r a b]
    constructor
    · rintro ⟨hn, ρ, hρ, v, hp, hneg, hneq, hcnt, _, hd, hh, hk, hr, ha, hb⟩
      refine ⟨Or.inr ⟨ρ, hρ, v, fun r' x y hm => (hF' _ _ _).mp (hp r' x y hm),
        fun r' x y hm hq => hneg r' x y hm ((hF' _ _ _).mpr hq), hneq,
        fun r' x m hm => (CntLe_congr (fun y => (hF' r' (v x) y).symm)).mpr (hcnt r' x m hm),
        hd, hh, hk, hr, ha, hb⟩,
        fun g => hn ((hF' _ _ _).mpr g)⟩
    · rintro ⟨hG2 | hG2, hnG1⟩
      · exact absurd hG2 hnG1
      · obtain ⟨ρ, hρ, v, hp, hneg, hneq, hcnt, hd, hh, hk, hr, ha, hb⟩ := hG2
        have hn : ¬ ((sn P st k F0 n).1 r a b ∨ (sn P st k F0 n).2 r a b) :=
          fun h => hnG1 ((hF' _ _ _).mp h)
        by_cases hex : ∃ r' x y, ALit.pos r' x y ∈ ρ.body ∧ (sn P st k F0 n).2 r' (v x) (v y)
        · exact ⟨hn, ρ, hρ, v, fun r' x y hm => (hF' _ _ _).mpr (hp r' x y hm),
            fun r' x y hm hq => hneg r' x y hm ((hF' _ _ _).mp hq), hneq,
            fun r' x m hm => (CntLe_congr (fun y => hF' r' (v x) y)).mpr (hcnt r' x m hm),
            hex, hd, hh, hk, hr, ha, hb⟩
        · exfalso
          apply hnG1
          rw [G_succ P st k F0 n]
          refine Or.inr ⟨ρ, hρ, v, ?_, ?_, hneq, ?_, hd, hh, hk, hr, ha, hb⟩
          · intro r' x y hm
            by_cases hG : iter (stepK P st k) n F0 r' (v x) (v y)
            · exact hG
            · exact absurd ⟨r', x, y, hm, (ihΔ _ _ _).mpr ⟨hp r' x y hm, hG⟩⟩ hex
          · intro r' x y hm hG
            exact hneg r' x y hm (G_mono P st k F0 (Nat.le_succ n) hG)
          · intro r' x m hm
            exact CntLe_anti (fun y hy => G_mono P st k F0 (Nat.le_succ n) hy) (hcnt r' x m hm)

theorem P6h_semi_naive_limit {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) (k : Nat)
    (F0 : Model α ι) (r : ι) (a b : α) :
    closeK P st k F0 r a b ↔ ∃ n, (sn P st k F0 n).1 r a b :=
  ⟨fun ⟨n, h⟩ => ⟨n, ((P6h_semi_naive P st k F0 n).1 r a b).mpr h⟩,
   fun ⟨n, h⟩ => ⟨n, ((P6h_semi_naive P st k F0 n).1 r a b).mp h⟩⟩

#print axioms P6h_semi_naive
#print axioms P6h_semi_naive_limit
