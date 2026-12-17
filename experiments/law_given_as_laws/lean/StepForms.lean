/-! #259（README 追加 15）: 案 A と案 B・C の step・frame が、同じ状態を導くことの定理。
状態は文の集合（閉世界）。pre・post は肯否つきの文の並び。
仕様（私が置いた。根拠: runtime.py の step・pre_rule、laws_bc.py・laws_a.py の規則）:
  Applicable: pre の肯定の文は S に属し、否定の文は属さない。
  NextSpec: σ が post の肯定の文にある、または、S に属して post の否定の文にない。-/
open Classical

namespace StepForms

inductive Sent
  | s2 (R x y : Nat)
  | s1 (R x : Nat)

structure Atom where
  pos : Bool
  sent : Sent

def Applicable (S : Sent → Prop) (pre : List Atom) : Prop :=
  ∀ a ∈ pre, (a.pos = true → S a.sent) ∧ (a.pos = false → ¬ S a.sent)

def NextSpec (S : Sent → Prop) (post : List Atom) (σ : Sent) : Prop :=
  (∃ a ∈ post, a.pos = true ∧ a.sent = σ) ∨ (S σ ∧ ¬ ∃ a ∈ post, a.pos = false ∧ a.sent = σ)

/-! 案 A: 文の個体を作らず、holds(s, R, x, y) を直接導く。規則は laws_bc の群 2・3 と laws_a の群 4A・5A。 -/

inductive PfA (S : Sent → Prop) (pre : List Atom) : Prop
  | pos (a : Atom) (h : a ∈ pre) (hp : a.pos = true) (hn : ¬ S a.sent) : PfA S pre
  | neg (a : Atom) (h : a ∈ pre) (hp : a.pos = false) (hs : S a.sent) : PfA S pre

def AppA (S : Sent → Prop) (pre : List Atom) : Prop := ¬ PfA S pre

inductive KilledA (post : List Atom) : Sent → Prop
  | mk (a : Atom) (h : a ∈ post) (hp : a.pos = false) : KilledA post a.sent

inductive HoldsA (S : Sent → Prop) (post : List Atom) : Sent → Prop
  | add (a : Atom) (h : a ∈ post) (hp : a.pos = true) : HoldsA S post a.sent
  | frame (σ : Sent) (hs : S σ) (hk : ¬ KilledA post σ) : HoldsA S post σ

def StepA (S : Sent → Prop) (pre post : List Atom) (σ : Sent) : Prop := AppA S pre ∧ HoldsA S post σ

theorem appA_iff (S : Sent → Prop) (pre : List Atom) : AppA S pre ↔ Applicable S pre := by
  constructor
  · intro h a ha
    refine ⟨fun hp => ?_, fun hp hs => ?_⟩
    · exact Classical.byContradiction fun hn => h (PfA.pos a ha hp hn)
    · exact h (PfA.neg a ha hp hs)
  · intro h hpf
    cases hpf with
    | pos a ha hp hn => exact hn ((h a ha).1 hp)
    | neg a ha hp hs => exact (h a ha).2 hp hs

theorem holdsA_iff (S : Sent → Prop) (post : List Atom) (σ : Sent) : HoldsA S post σ ↔ NextSpec S post σ := by
  constructor
  · intro h
    cases h with
    | add a ha hp => exact Or.inl ⟨a, ha, hp, rfl⟩
    | frame σ hs hk =>
      refine Or.inr ⟨hs, ?_⟩
      rintro ⟨a, ha, hp, he⟩
      subst he
      exact hk (KilledA.mk a ha hp)
  · intro h
    rcases h with ⟨a, ha, hp, he⟩ | ⟨hs, hk⟩
    · subst he; exact HoldsA.add a ha hp
    · exact HoldsA.frame σ hs fun hk' => by
        cases hk' with
        | mk a ha hp => exact hk ⟨a, ha, hp, rfl⟩

theorem stepA_iff (S : Sent → Prop) (pre post : List Atom) (σ : Sent) :
    StepA S pre post σ ↔ Applicable S pre ∧ NextSpec S post σ :=
  ⟨fun ⟨h1, h2⟩ => ⟨(appA_iff S pre).1 h1, (holdsA_iff S post σ).1 h2⟩,
   fun ⟨h1, h2⟩ => ⟨(appA_iff S pre).2 h1, (holdsA_iff S post σ).2 h2⟩⟩

/-! 案 B・C: 文を個体にする（laws_bc の sk に当たる）。状態は個体の述語。 -/

structure Ind where
  ar : Nat
  R : Nat
  x : Nat
  y : Nat

def sk : Sent → Ind
  | .s2 R x y => ⟨2, R, x, y⟩
  | .s1 R x => ⟨1, R, x, 0⟩

theorem sk_inj {σ τ : Sent} (h : sk σ = sk τ) : σ = τ := by
  cases σ <;> cases τ <;> simp [sk] at h <;> simp [h]

/-- 状態 S の個体による表現。 -/
def initB (S : Sent → Prop) : Ind → Prop := fun f => ∃ σ, f = sk σ ∧ S σ

theorem initB_sk (S : Sent → Prop) (σ : Sent) : initB S (sk σ) ↔ S σ :=
  ⟨fun ⟨τ, h, hs⟩ => by rw [sk_inj h]; exact hs, fun hs => ⟨σ, rfl, hs⟩⟩

/-- 個体 f が、文 τ の 3 つの文（関係・端）と同じ。 -/
def matchesB (f : Ind) : Sent → Prop
  | .s2 R x y => f.ar = 2 ∧ f.R = R ∧ f.x = x ∧ f.y = y
  | .s1 R x => f.ar = 1 ∧ f.R = R ∧ f.x = x

theorem matchesB_sk (σ τ : Sent) : matchesB (sk σ) τ ↔ σ = τ := by
  cases σ <;> cases τ <;> simp [sk, matchesB] <;> omega

inductive PfB (St : Ind → Prop) (pre : List Atom) : Prop
  | pos (a : Atom) (h : a ∈ pre) (hp : a.pos = true) (hn : ¬ St (sk a.sent)) : PfB St pre
  | neg (a : Atom) (h : a ∈ pre) (hp : a.pos = false) (hs : St (sk a.sent)) : PfB St pre

def AppB (St : Ind → Prop) (pre : List Atom) : Prop := ¬ PfB St pre

inductive KilledB (post : List Atom) : Ind → Prop
  | mk (a : Atom) (f : Ind) (h : a ∈ post) (hp : a.pos = false) (hm : matchesB f a.sent) : KilledB post f

inductive StB (St : Ind → Prop) (post : List Atom) : Ind → Prop
  | add (a : Atom) (f : Ind) (h : a ∈ post) (hp : a.pos = true) (hf : f = sk a.sent) : StB St post f
  | frame (f : Ind) (hs : St f) (hk : ¬ KilledB post f) : StB St post f

def StepB (St : Ind → Prop) (pre post : List Atom) (f : Ind) : Prop := AppB St pre ∧ StB St post f

theorem appB_iff (S : Sent → Prop) (pre : List Atom) : AppB (initB S) pre ↔ Applicable S pre := by
  rw [← appA_iff]
  constructor
  · intro h hpf
    cases hpf with
    | pos a ha hp hn => exact h (PfB.pos a ha hp (fun hh => hn ((initB_sk S a.sent).1 hh)))
    | neg a ha hp hs => exact h (PfB.neg a ha hp ((initB_sk S a.sent).2 hs))
  · intro h hpf
    cases hpf with
    | pos a ha hp hn => exact h (PfA.pos a ha hp (fun hh => hn ((initB_sk S a.sent).2 hh)))
    | neg a ha hp hs => exact h (PfA.neg a ha hp ((initB_sk S a.sent).1 hs))

theorem stB_iff (S : Sent → Prop) (post : List Atom) (σ : Sent) : StB (initB S) post (sk σ) ↔ NextSpec S post σ := by
  constructor
  · intro h
    cases h with
    | add a f ha hp hf => exact Or.inl ⟨a, ha, hp, (sk_inj hf).symm⟩
    | frame f hs hk =>
      refine Or.inr ⟨(initB_sk S σ).1 hs, ?_⟩
      rintro ⟨a, ha, hp, he⟩
      exact hk (KilledB.mk a _ ha hp ((matchesB_sk σ a.sent).2 he.symm))
  · intro h
    rcases h with ⟨a, ha, hp, he⟩ | ⟨hs, hk⟩
    · exact StB.add a _ ha hp (by rw [he])
    · refine StB.frame _ ((initB_sk S σ).2 hs) fun hk' => ?_
      cases hk' with
      | mk a f h hp hm => exact hk ⟨a, h, hp, ((matchesB_sk σ a.sent).1 hm).symm⟩

theorem stepB_iff (S : Sent → Prop) (pre post : List Atom) (σ : Sent) :
    StepB (initB S) pre post (sk σ) ↔ Applicable S pre ∧ NextSpec S post σ :=
  ⟨fun ⟨h1, h2⟩ => ⟨(appB_iff S pre).1 h1, (stB_iff S post σ).1 h2⟩,
   fun ⟨h1, h2⟩ => ⟨(appB_iff S pre).2 h1, (stB_iff S post σ).2 h2⟩⟩

/-- 案 A と案 B・C は、同じ状態を導く。 -/
theorem A_iff_B (S : Sent → Prop) (pre post : List Atom) (σ : Sent) :
    StepA S pre post σ ↔ StepB (initB S) pre post (sk σ) :=
  (stepA_iff S pre post σ).trans (stepB_iff S pre post σ).symm

#print axioms StepForms.A_iff_B

/-! runtime.py の step の更新（post を順に読み、肯定は真にし、否定は取り消す）との対応。 -/

def upd (S : Sent → Prop) (a : Atom) : Sent → Prop := fun σ => if σ = a.sent then a.pos = true else S σ

def runPost (S : Sent → Prop) (post : List Atom) : Sent → Prop := post.foldl upd S

/-- post に、同じ文の追加と取り消しがない。 -/
def NoClash (post : List Atom) : Prop := ∀ a ∈ post, ∀ b ∈ post, a.pos = true → b.pos = false → a.sent ≠ b.sent

theorem run_iff : ∀ (post : List Atom) (S : Sent → Prop) (σ : Sent), NoClash post → (runPost S post σ ↔ NextSpec S post σ)
  | [], S, σ, _ => by simp [runPost, NextSpec]
  | a :: rest, S, σ, h => by
    have hrest : NoClash rest := fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    have ih := run_iff rest (upd S a) σ hrest
    have e : runPost S (a :: rest) σ = runPost (upd S a) rest σ := rfl
    rw [e, ih]
    by_cases hs : σ = a.sent
    · subst hs
      by_cases hp : a.pos = true
      · -- a は追加。rest に同じ文の取り消しはない（NoClash）
        have hnk : ¬ ∃ b ∈ rest, b.pos = false ∧ b.sent = a.sent := fun ⟨b, hb, hbp, hbs⟩ =>
          h a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb) hp hbp hbs.symm
        constructor
        · intro _; exact Or.inl ⟨a, List.mem_cons_self .., hp, rfl⟩
        · intro _; exact Or.inr ⟨by simp [upd, hp], hnk⟩
      · have hp' : a.pos = false := by cases h' : a.pos <;> simp_all
        constructor
        · rintro (⟨b, hb, hbp, hbs⟩ | ⟨hu, _⟩)
          · exact Or.inl ⟨b, List.mem_cons_of_mem _ hb, hbp, hbs⟩
          · simp [upd, hp] at hu
        · rintro (⟨b, hb, hbp, hbs⟩ | ⟨_, hk⟩)
          · rcases List.mem_cons.1 hb with rfl | hb'
            · rw [hp'] at hbp; cases hbp
            · exact Or.inl ⟨b, hb', hbp, hbs⟩
          · exact absurd ⟨a, List.mem_cons_self .., hp', rfl⟩ hk
    · have hu : upd S a σ = S σ := by simp [upd, hs]
      unfold NextSpec
      rw [hu]
      constructor
      · rintro (⟨b, hb, hbp, hbs⟩ | ⟨hS, hk⟩)
        · exact Or.inl ⟨b, List.mem_cons_of_mem _ hb, hbp, hbs⟩
        · refine Or.inr ⟨hS, ?_⟩
          rintro ⟨b, hb, hbp, hbs⟩
          rcases List.mem_cons.1 hb with rfl | hb'
          · exact hs hbs.symm
          · exact hk ⟨b, hb', hbp, hbs⟩
      · rintro (⟨b, hb, hbp, hbs⟩ | ⟨hS, hk⟩)
        · rcases List.mem_cons.1 hb with rfl | hb'
          · exact absurd hbs.symm hs
          · exact Or.inl ⟨b, hb', hbp, hbs⟩
        · exact Or.inr ⟨hS, fun ⟨b, hb, hbp, hbs⟩ => hk ⟨b, List.mem_cons_of_mem _ hb, hbp, hbs⟩⟩

/-- 同じ文の追加と取り消しが post にあるとき、逐次の更新（あとの原子が勝つ）と NextSpec（追加が勝つ）は違う。 -/
theorem clash_differs : ∃ (S : Sent → Prop) (post : List Atom) (σ : Sent), ¬ (runPost S post σ ↔ NextSpec S post σ) := by
  refine ⟨fun _ => False, [⟨true, .s1 0 0⟩, ⟨false, .s1 0 0⟩], .s1 0 0, ?_⟩
  intro h
  have h2 : NextSpec (fun _ => False) [⟨true, .s1 0 0⟩, ⟨false, .s1 0 0⟩] (.s1 0 0) :=
    Or.inl ⟨⟨true, .s1 0 0⟩, by simp, rfl, rfl⟩
  have h3 := h.2 h2
  simp [runPost, upd, List.foldl] at h3

#print axioms StepForms.run_iff
#print axioms StepForms.clash_differs

end StepForms
