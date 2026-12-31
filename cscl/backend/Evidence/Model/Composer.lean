import Evidence.Model.Decider

/-! What is asked of a thing of a model hangs only on the lines that are read for it. So a model that is made of parts is never laid out as a whole: each part is
run alone, and what holds in it of a thing holds in all of them together, as long as no other part has a line more at what is read. -/

set_option autoImplicit false

namespace Cscl.Decide

/-- Of a way out of a thing: is it one that may be read? What comes next to a number is in no model. -/
def Rel.readsOnly (see : Nat → Nat → Prop) (r : Rel) (u : Bool) (x : Nat) : Prop := match r with | .line r => see x (way r u) | _ => True

/-- All that is read to tell whether `x` falls under it is of what may be read. -/
def Cond.readsOnly (m : Model) (see : Nat → Nat → Prop) : Cond → List Nat → Nat → Prop
  | .top, _, _ | .kind _, _, _ => True
  | .both a b, o, x => a.readsOnly m see o x ∧ b.readsOnly m see o x
  | .least _ r u c, o, x | .most _ r u c, o, x => r.readsOnly see u x ∧ ∀ y ∈ (m.ends r u x).list, c.readsOnly m see (x :: o) y
  | .beside _ _ r u s v k c, o, x => r.readsOnly see u x ∧ ∀ z, (x :: o)[k]? = some z → s.readsOnly see (choose v false true) z ∧
      ∀ y ∈ (m.ends s (choose v false true) z).list, c.readsOnly m see (x :: o) y
  | .tie _ r u _, _, x | .lit _ r u _, _, x => r.readsOnly see u x

attribute [local instance] Classical.propDecidable
/-- The parts together: there is a line where one of them has it. It is only spoken of, never run. -/
noncomputable def together {P : Type} (part : P → Model) : World where
  U := Nat
  kind x := if number x = true then none else if ∃ p, (part p).known x then some (kindIn x) else some 0
  num n := 2 * n + 1
  line r x y := ∃ p, y ∈ ((part p).near x (way r false)).list

variable {P : Type} {part : P → Model} (s : ∀ p, (part p).wellFormed = true)
  {see : P → Nat → Nat → Prop} (all : ∀ p x k, see p x k → ∀ q, ∀ y ∈ ((part q).near x k).list, y ∈ ((part p).near x k).list)
include s all

/-- What may be read in a part is there as it is in all of them together. -/
theorem holds_together (p : P) (r : Rel) (u : Bool) (x y : Nat) (h : r.readsOnly (see p) u x) :
    (part p).world.holds r u x y ↔ (together part).holds r u x y := by
  cases r with
  | next | below => exact Iff.rfl
  | line r => cases u with
    | false => exact ⟨fun g => ⟨p, g⟩, fun ⟨q, g⟩ => all p x _ h q y g⟩
    | true => exact ⟨fun g => ⟨p, g⟩, fun ⟨q, g⟩ => (back (s p) r x y).1 (all p x _ h q y ((back (s q) r x y).2 g))⟩

omit s all in
theorem kind_together (p : P) (x : Nat) (w : (part p).known x) : (part p).world.kind x = (together part).kind x := by
  change (if number x = true then none else if (part p).known x then some (kindIn x) else some 0) =
    (if number x = true then none else if ∃ p, (part p).known x then some (kindIn x) else some 0)
  rw [ite_eq_left (c := (part p).known x) w, ite_eq_left (c := ∃ p, (part p).known x) ⟨p, w⟩]

omit s all in
theorem list_alike {A : Type} (n : Nat) {a b : A → Prop} (h : ∀ y, a y ↔ b y) :
    (∃ l : List A, l.length = n ∧ l.Nodup ∧ ∀ y ∈ l, a y) ↔ ∃ l : List A, l.length = n ∧ l.Nodup ∧ ∀ y ∈ l, b y := by
  rw [show a = b from funext fun y => propext (h y)]

theorem cond_together (p : P) : ∀ (c : Cond), c.fit = true → ∀ (o : List Nat) (x : Nat), (part p).known x → c.readsOnly (part p) (see p) o x →
    (c.holds (part p).world o x ↔ c.holds (together part) o x)
  | .top, _, _, _, _, _ => Iff.rfl
  | .kind k, _, _, x, w, _ => by
    change (part p).world.kind x = k ↔ (together part).kind x = k
    rw [kind_together p x w]
  | .both a b, f, o, x, w, h => by
    simp only [Cond.fit, Bool.and_eq_true] at f
    exact and_congr (cond_together p a f.1 o x w h.1) (cond_together p b f.2 o x w h.2)
  | .least n r u c, f, o, x, w, h => by
    simp only [Cond.fit, Bool.and_eq_true] at f
    exact list_alike n fun y => (and_congr_right fun g => cond_together p c f.2 (x :: o) y (ends_known (s p) r u x y g)
      (h.2 y ((ends_iff (s p) r f.1 u x y).2 g))).trans (and_congr_left fun _ => holds_together s all p r u x y h.1)
  | .most n r u c, f, o, x, w, h => by
    simp only [Cond.fit, Bool.and_eq_true] at f
    exact not_congr (list_alike (n + 1) fun y => (and_congr_right fun g => cond_together p c f.2 (x :: o) y (ends_known (s p) r u x y g)
      (h.2 y ((ends_iff (s p) r f.1 u x y).2 g))).trans (and_congr_left fun _ => holds_together s all p r u x y h.1))
  | .beside few n r u q v k c, f, o, x, w, h => by
    simp only [Cond.fit, Bool.and_eq_true] at f
    have turned (W : World) (a b : W.U) : W.holds q v a b ↔ W.holds q (choose v false true) b a := by cases v <;> exact Iff.rfl
    have key (n : Nat) := list_alike n (a := fun y : Nat => (∃ z, (x :: o)[k]? = some z ∧ (part p).world.holds q v y z) ∧ (part p).world.holds r u x y ∧ c.holds (part p).world (x :: o) y)
      (b := fun y : Nat => (∃ z, (x :: o)[k]? = some z ∧ (together part).holds q v y z) ∧ (together part).holds r u x y ∧ c.holds (together part) (x :: o) y) fun y => by
        have there : (∃ z, (x :: o)[k]? = some z ∧ (part p).world.holds q v y z) ↔ ∃ z, (x :: o)[k]? = some z ∧ (together part).holds q v y z :=
          exists_congr fun z => and_congr_right fun e => (turned (part p).world y z).trans ((holds_together s all p q _ z y (h.2 z e).1).trans (turned (together part) y z).symm)
        rw [← there, ← holds_together s all p r u x y h.1]
        exact and_congr_right fun ⟨z, e, g⟩ => and_congr_right fun g' => cond_together p c f.2 (x :: o) y (ends_known (s p) r u x y g')
          ((h.2 z e).2 y ((ends_iff (s p) q f.1 _ z y).2 ((turned (part p).world y z).1 g)))
    cases few with
    | false => exact key n
    | true => exact not_congr (key (n + 1))
  | .tie yes r u k, _, o, x, _, h => exists_congr fun y => and_congr_right fun _ => iff_congr (holds_together s all p r u x y h) Iff.rfl
  | .lit yes r u n, _, _, x, _, h => iff_congr (holds_together s all p r u x (2 * n + 1) h) Iff.rfl

/-- A law holds of all the parts together, if each thing that falls under it is looked at in one of them, where all that is read for it is as in all of them. -/
theorem law_together (l : Law) (fit : l.fit = true) (kind : Option Nat)
    (each : ∀ x, (together part).kind x = kind → l.subject.holds (together part) [] x → ∃ p, (part p).known x ∧ l.subject.readsOnly (part p) (see p) [] x ∧
      (l.subject.check (part p) [] x = true → l.says.readsOnly (part p) (see p) [] x ∧ l.says.check (part p) [] x = true)) :
    ∀ x, (together part).kind x = kind → l.subject.holds (together part) [] x → l.says.holds (together part) [] x := by
  simp only [Law.fit, Bool.and_eq_true] at fit
  intro x k h
  obtain ⟨p, w, a, b⟩ := each x k h
  obtain ⟨c, d⟩ := b ((check_iff (s p) _ fit.1 [] x w).2 ((cond_together s all p _ fit.1 [] x w a).2 h))
  exact (cond_together s all p _ fit.2 [] x w c).1 ((check_iff (s p) _ fit.2 [] x w).1 d)

end Cscl.Decide
