import Evidence.Model.Decider

/-! What is asked of a thing of a model hangs only on the lines that are looked at for it: where two models have these alike, the answer is the same. So a model
that is made of parts need not be laid out as a whole: each thing is looked at in a part that has all its lines. -/

set_option autoImplicit false

namespace Cscl.Decide

/-- Of a way out of a thing: is it one that is looked up in the model? -/
def Rel.readsOnly (see : Nat → Nat → Prop) (r : Rel) (u : Bool) (x : Nat) : Prop := match r with | .line r => see x (way r u) | _ => True

/-- All that is looked up in the model, to tell whether `x` falls under it, is of what may be seen. -/
def Cond.readsOnly (m : Model) (see : Nat → Nat → Prop) : Cond → List Nat → Nat → Prop
  | .top, _, _ | .kind _, _, _ => True
  | .both a b, o, x => a.readsOnly m see o x ∧ b.readsOnly m see o x
  | .least _ r u c, o, x | .most _ r u c, o, x => r.readsOnly see u x ∧ ∀ y ∈ (m.ends r u x).list, c.readsOnly m see (x :: o) y
  | .beside _ _ r u s v k c, o, x => r.readsOnly see u x ∧ ∀ z, nth (x :: o) k = some z → s.readsOnly see (choose v false true) z ∧
      ∀ y ∈ (m.ends s (choose v false true) z).list, c.readsOnly m see (x :: o) y
  | .tie _ r u _, _, x | .lit _ r u _, _, x => r.readsOnly see u x

variable {m n : Model} {see : Nat → Nat → Prop} (alike : ∀ x k, see x k → m.near x k = n.near x k)
include alike

theorem ends_alike (r : Rel) (u : Bool) (x : Nat) (h : r.readsOnly see u x) : m.ends r u x = n.ends r u x := by
  cases r with
  | line r => exact alike x _ h
  | next | below => rfl
theorem on_alike (r : Rel) (u : Bool) (x y : Nat) (h : r.readsOnly see u x) : m.on r u x y = n.on r u x y := by
  cases r with
  | line r => change (m.near x (way r u)).has y = (n.near x (way r u)).has y; rw [alike x _ h]
  | next | below => rfl

omit alike in
theorem count_alike (p q : Nat → Bool) (t : Row) (h : ∀ y ∈ t.list, p y = q y) : t.count p = t.count q := by
  rw [Row.count_filter, Row.count_filter, List.filter_congr h]

theorem check_alike : ∀ (c : Cond) (o : List Nat) (x : Nat), c.readsOnly m see o x → c.check m o x = c.check n o x
  | .top, _, _, _ | .kind _, _, _, _ => rfl
  | .both a b, o, x, h => by
    change andb (a.check m o x) (b.check m o x) = andb (a.check n o x) (b.check n o x)
    rw [check_alike a o x h.1, check_alike b o x h.2]
  | .least k r u c, o, x, h => by
    change Nat.ble k ((m.ends r u x).count (c.check m (x :: o))) = Nat.ble k ((n.ends r u x).count (c.check n (x :: o)))
    rw [count_alike _ _ _ fun y hy => check_alike c (x :: o) y (h.2 y hy), ends_alike alike r u x h.1]
  | .most k r u c, o, x, h => by
    change Nat.ble ((m.ends r u x).count (c.check m (x :: o))) k = Nat.ble ((n.ends r u x).count (c.check n (x :: o))) k
    rw [count_alike _ _ _ fun y hy => check_alike c (x :: o) y (h.2 y hy), ends_alike alike r u x h.1]
  | .beside few k r u s v j c, o, x, h => by
    have found : (Option.rec 0 (fun z => (m.ends s (choose v false true) z).count (fun y => andb (m.on r u x y) (c.check m (x :: o) y))) (nth (x :: o) j) : Nat) =
        Option.rec 0 (fun z => (n.ends s (choose v false true) z).count (fun y => andb (n.on r u x y) (c.check n (x :: o) y))) (nth (x :: o) j) := by
      cases e : nth (x :: o) j with
      | none => rfl
      | some z =>
        have h' := h.2 z e
        change (m.ends s _ z).count _ = (n.ends s _ z).count _
        rw [← ends_alike alike s _ z h'.1]
        exact count_alike _ _ _ fun y hy => by rw [on_alike alike r u x y h.1, check_alike c (x :: o) y (h'.2 y hy)]
    exact congrArg (fun found => choose few (Nat.ble found k) (Nat.ble k found)) found
  | .tie yes r u k, o, x, h => by
    change (Option.rec false (fun y => same yes (m.on r u x y)) (nth (x :: o) k) : Bool) = Option.rec false (fun y => same yes (n.on r u x y)) (nth (x :: o) k)
    cases nth (x :: o) k with
    | none => rfl
    | some y => change same yes _ = same yes _; rw [on_alike alike r u x y h]
  | .lit yes r u k, _, x, h => by change same yes _ = same yes _; rw [on_alike alike r u x _ h]
omit alike

/-- A law holds of the whole, if each thing of the whole that falls under it is looked at in some part, with all that is looked up there as it is in the whole.
The whole itself is not run: only the parts are. -/
theorem holds_of_parts {P : Type} {whole : Model} (s : whole.wellFormed = true) (part : P → Model) (see : P → Nat → Nat → Prop)
    (alike : ∀ p x k, see p x k → (part p).near x k = whole.near x k) (l : Law) (fit : l.fit = true) (kind : Option Nat)
    (each : ∀ x, whole.known x → whole.world.kind x = kind → ∃ p, l.subject.readsOnly (part p) (see p) [] x ∧
      (l.subject.check (part p) [] x = true → l.says.readsOnly (part p) (see p) [] x ∧ l.says.check (part p) [] x = true))
    (x : Nat) (known : whole.known x) (k : whole.world.kind x = kind) (h : l.subject.holds whole.world [] x) : l.says.holds whole.world [] x := by
  simp only [Law.fit, Bool.and_eq_true] at fit
  obtain ⟨p, a, b⟩ := each x known k
  rw [check_alike (alike p) _ _ _ a] at b
  obtain ⟨c, d⟩ := b ((check_iff s _ fit.1 [] x known).2 h)
  rw [check_alike (alike p) _ _ _ c] at d
  exact (check_iff s _ fit.2 [] x known).1 d

end Cscl.Decide
