import Evidence.Model.Decider

/-! What is asked of a thing of a model hangs only on the lines that are read for it. So a model that is made of parts is never laid out as a whole: each part is
run alone, and what holds in it of a thing holds in all of them together. That there is something is told by one part; only for that there is nothing, or no more,
must no other part have a line more at what is read. -/

set_option autoImplicit false

namespace Cscl.Decide

/-- Of a way out of a thing: is it one of which all may be read? What comes next to a number is in no model. -/
def Rel.whole (see : Nat → Nat → Prop) (r : Rel) (u : Bool) (x : Nat) : Prop := match r with | .line r => see x (way r u) | _ => True
/-- Whether there is a line between two is told from either end. -/
def Rel.settled (see : Nat → Nat → Prop) (r : Rel) (u : Bool) (x y : Nat) : Prop := r.whole see u x ∨ r.whole see (choose u false true) y

attribute [local instance] Classical.propDecidable
/-- The parts together: there is a line where one of them has it. It is only spoken of, never run. -/
noncomputable def together {P : Type} (part : P → Model) : World where
  U := Nat
  kind x := if number x = true then none else if ∃ p, (part p).known x then some (kindIn x) else some 0
  num n := 2 * n + 1
  line r x y := ∃ p, y ∈ ((part p).near x (way r false)).list

theorem kind_joined {P : Type} (part : P → Model) (x : Nat) :
    (together part).kind x = if number x = true then none else if ∃ p, (part p).known x then some (kindIn x) else some 0 := rfl

noncomputable section
def Rel.wholly (see : Nat → Nat → Bool) (r : Rel) (u : Bool) (x : Nat) : Bool := Rel.rec (fun r => see x (way r u)) true true r
def Rel.settles (see : Nat → Nat → Bool) (r : Rel) (u : Bool) (x y : Nat) : Bool := choose (r.wholly see u x) true (r.wholly see (choose u false true) y)
/-- What is so of all the parts together, as far as a part can tell: with `yes`, that it holds; without, that it does not. It is looked at once, and no more of it than tells. -/
def Cond.sure (m : Model) (see : Nat → Nat → Bool) (c : Cond) : Bool → List Nat → Nat → Bool :=
  Cond.rec (motive := fun _ => Bool → List Nat → Nat → Bool)
    (fun yes _ _ => yes)
    (fun k yes _ x => same yes (Option.rec (number x) (fun a => choose (number x) false (Nat.beq (kindIn x) a)) k))
    (fun _ _ a b yes o x => choose yes (andb (a true o x) (b true o x)) (choose (a false o x) true (b false o x)))
    (fun n r u _ c yes o x => choose yes (Nat.ble n ((m.ends r u x).count (c true (x :: o))))
      (andb (Nat.ble (Nat.succ ((m.ends r u x).count fun y => choose (c false (x :: o) y) false true)) n) (r.wholly see u x)))
    (fun n r u _ c yes o x => choose yes (andb (Nat.ble ((m.ends r u x).count fun y => choose (c false (x :: o) y) false true) n) (r.wholly see u x))
      (Nat.ble (Nat.succ n) ((m.ends r u x).count (c true (x :: o)))))
    (fun few n r u s v k _ c yes o x => Option.rec false (fun z =>
      choose (same yes few)
        (andb (Nat.ble (choose few (id ((m.ends s (choose v false true) z).count fun y => choose (choose (m.on r u x y) (c false (x :: o) y) (r.settles see u x y)) false true))
            (Nat.succ ((m.ends s (choose v false true) z).count fun y => choose (choose (m.on r u x y) (c false (x :: o) y) (r.settles see u x y)) false true))) n) (s.wholly see (choose v false true) z))
        (Nat.ble (choose few (Nat.succ n) n) ((m.ends s (choose v false true) z).count fun y => andb (m.on r u x y) (c true (x :: o) y)))) (nth (x :: o) k))
    (fun yes r u k up o x => Option.rec false (fun y => choose (same up yes) (m.on r u x y) (choose (m.on r u x y) false (r.settles see u x y))) (nth (x :: o) k))
    (fun yes r u n up _ x => choose (same up yes) (m.on r u x (Nat.succ (Nat.mul 2 n))) (choose (m.on r u x (Nat.succ (Nat.mul 2 n))) false (r.settles see u x (Nat.succ (Nat.mul 2 n))))) c
end
theorem wholly_whole {see : Nat → Nat → Bool} {r : Rel} {u : Bool} {x : Nat} (h : r.wholly see u x = true) : r.whole (fun x k => see x k = true) u x := by
  cases r with
  | line r => exact h
  | next | below => trivial
theorem settles_settled {see : Nat → Nat → Bool} {r : Rel} {u : Bool} {x y : Nat} (h : r.settles see u x y = true) : r.settled (fun x k => see x k = true) u x y := by
  unfold Rel.settles at h
  cases e : r.wholly see u x with
  | true => exact .inl (wholly_whole e)
  | false => rw [e] at h; exact .inr (wholly_whole h)
theorem same_eq (a b : Bool) : same a b = true ↔ a = b := by cases a <;> cases b <;> decide
theorem chosen {a b : Bool} (h : choose a b true = true) (g : a = true) : b = true := by rw [g] at h; exact h
theorem at_least {p : Nat → Bool} {Q : Nat → Prop} {t : Row} {n : Nat} (d : t.list.Nodup) (h : Nat.ble n (t.count p) = true) (q : ∀ y ∈ t.list, p y = true → Q y) :
    ∃ l : List Nat, l.length = n ∧ l.Nodup ∧ ∀ y ∈ l, Q y := by
  rw [Row.count_filter, Nat.ble_eq] at h
  refine ⟨(t.list.filter p).take n, by rw [List.length_take]; omega, (d.filter _).sublist (List.take_sublist _ _), fun y hy => ?_⟩
  have := List.mem_filter.1 (List.mem_of_mem_take hy)
  exact q y this.1 this.2
theorem at_most {p : Nat → Bool} {Q : Nat → Prop} {t : Row} {n : Nat} (h : Nat.ble (t.count p) n = true) (q : ∀ y, Q y → y ∈ t.list ∧ p y = true) :
    ¬ ∃ l : List Nat, l.length = n + 1 ∧ l.Nodup ∧ ∀ y ∈ l, Q y := fun ⟨l, e, d, g⟩ => by
  rw [Row.count_filter, Nat.ble_eq] at h
  have := short l (t.list.filter p) d fun y hy => List.mem_filter.2 (q y (g y hy))
  omega
theorem fewer {p : Nat → Bool} {Q : Nat → Prop} {t : Row} {n : Nat} (h : Nat.ble (Nat.succ (t.count p)) n = true) (q : ∀ y, Q y → y ∈ t.list ∧ p y = true) :
    ¬ ∃ l : List Nat, l.length = n ∧ l.Nodup ∧ ∀ y ∈ l, Q y := by
  cases n with
  | zero => cases h
  | succ n => exact at_most (p := p) h q
theorem open_to {a : Bool} (h : a ≠ true) : choose a false true = true := by cases a with | true => exact absurd rfl h | false => rfl

section
variable {P : Type} {part : P → Model} (s : ∀ p, (part p).wellFormed = true)
  {see : P → Nat → Nat → Bool} (all : ∀ p x k, see p x k = true → ∀ q, ∀ y ∈ ((part q).near x k).list, y ∈ ((part p).near x k).list)
include s all

omit s all in
theorem holds_up (p : P) (r : Rel) (u : Bool) (x y : Nat) (h : (part p).world.holds r u x y) : (together part).holds r u x y := by
  cases r with
  | next | below => exact h
  | line r => cases u <;> exact ⟨p, h⟩
theorem holds_down (p : P) (r : Rel) (u : Bool) (x y : Nat) (h : r.whole (fun x k => see p x k = true) u x) (g : (together part).holds r u x y) : (part p).world.holds r u x y := by
  cases r with
  | next | below => exact g
  | line r => cases u with
    | false => obtain ⟨q, g⟩ := g; exact all p x _ h q y g
    | true => obtain ⟨q, g⟩ := g; exact (back (s p) r x y).1 (all p x _ h q y ((back (s q) r x y).2 g))
omit s all in
theorem turned (W : World) (r : Rel) (u : Bool) (a b : W.U) : W.holds r u a b ↔ W.holds r (choose u false true) b a := by cases u <;> exact Iff.rfl
theorem settled_down (p : P) (r : Rel) (u : Bool) (x y : Nat) (h : r.settled (fun x k => see p x k = true) u x y) (g : (together part).holds r u x y) : (part p).world.holds r u x y := by
  rcases h with h | h
  · exact holds_down s all p r u x y h g
  · exact (turned (part p).world r u x y).2 (holds_down s all p r _ y x h ((turned (together part) r u x y).1 g))

omit s all in
theorem kind_together (p : P) (x : Nat) (w : (part p).known x) : (part p).world.kind x = (together part).kind x := by
  change (if number x = true then none else if (part p).known x then some (kindIn x) else some 0) =
    (if number x = true then none else if ∃ p, (part p).known x then some (kindIn x) else some 0)
  rw [ite_eq_left (c := (part p).known x) w, ite_eq_left (c := ∃ p, (part p).known x) ⟨p, w⟩]

theorem not_there (p : P) (r : Rel) (u : Bool) (x y : Nat) (h : choose ((part p).on r u x y) false (r.settles (see p) u x y) = true) : ¬ (together part).holds r u x y := fun g => by
  cases e : (part p).on r u x y with
  | true => rw [e] at h; cases h
  | false =>
    rw [e] at h
    have := settled_down s all p r u x y (settles_settled h) g
    rw [(on_iff (s p) r u x y).2 this] at e; cases e
omit all in
theorem there_too (p : P) (r : Rel) (u : Bool) (x y : Nat) (h : (part p).on r u x y = true) : (together part).holds r u x y := holds_up p r u x y ((on_iff (s p) r u x y).1 h)
theorem sure_together (p : P) : ∀ (c : Cond), c.fit = true → ∀ (o : List Nat) (x : Nat), (part p).known x →
    (c.sure (part p) (see p) true o x = true → c.holds (together part) o x) ∧ (c.sure (part p) (see p) false o x = true → ¬ c.holds (together part) o x)
  | .top, _, _, _, _ => ⟨fun _ => trivial, fun h => nomatch h⟩
  | .kind k, f, o, x, w => by
    have i := check_iff (s p) (.kind k) f o x w
    have k' : (Cond.kind k).holds (part p).world o x ↔ (Cond.kind k).holds (together part) o x := by
      change (part p).world.kind x = k ↔ (together part).kind x = k; rw [kind_together p x w]
    constructor
    · intro h; change same true ((Cond.kind k).check (part p) o x) = true at h; exact k'.1 (i.1 ((same_eq _ _).1 h).symm)
    · intro h g; change same false ((Cond.kind k).check (part p) o x) = true at h; have := i.2 (k'.2 g); have h := (same_eq _ _).1 h; exact nomatch h.trans this
  | .both a b, f, o, x, w => by
    simp only [Cond.fit, Bool.and_eq_true] at f
    have a' := sure_together p a f.1 o x w
    have b' := sure_together p b f.2 o x w
    constructor
    · intro h; have h := (andb_iff _ _).1 h; exact ⟨a'.1 h.1, b'.1 h.2⟩
    · intro h g
      change choose (a.sure (part p) (see p) false o x) true _ = true at h
      cases e : a.sure (part p) (see p) false o x with
      | true => exact a'.2 e g.1
      | false => rw [e] at h; exact b'.2 h g.2
  | .least n r u c, f, o, x, w => by
    simp only [Cond.fit, Bool.and_eq_true] at f
    have c' (y : Nat) (g : (part p).world.holds r u x y) := sure_together p c f.2 (x :: o) y (ends_known (s p) r u x y g)
    constructor
    · intro h
      exact at_least (ends_apart (s p) r u x).1 h fun y hy k => have g := (ends_iff (s p) r f.1 u x y).1 hy; ⟨holds_up p r u x y g, (c' y g).1 k⟩
    · intro h
      have h := (andb_iff _ _).1 h
      exact fewer h.1 fun y g => have g' := holds_down s all p r u x y (wholly_whole h.2) g.1
        ⟨(ends_iff (s p) r f.1 u x y).2 g', open_to fun k => (c' y g').2 k g.2⟩
  | .most n r u c, f, o, x, w => by
    simp only [Cond.fit, Bool.and_eq_true] at f
    have c' (y : Nat) (g : (part p).world.holds r u x y) := sure_together p c f.2 (x :: o) y (ends_known (s p) r u x y g)
    constructor
    · intro h
      have h := (andb_iff _ _).1 h
      exact at_most h.1 fun y g => have g' := holds_down s all p r u x y (wholly_whole h.2) g.1
        ⟨(ends_iff (s p) r f.1 u x y).2 g', open_to fun k => (c' y g').2 k g.2⟩
    · intro h g
      exact g (at_least (ends_apart (s p) r u x).1 h fun y hy k => have g := (ends_iff (s p) r f.1 u x y).1 hy; ⟨holds_up p r u x y g, (c' y g).1 k⟩)
  | .beside few n r u q v k c, f, o, x, w => by
    simp only [Cond.fit, Bool.and_eq_true] at f
    have c' (y : Nat) (g : (part p).world.holds r u x y) := sure_together p c f.2 (x :: o) y (ends_known (s p) r u x y g)
    have there (y z : Nat) (g : (part p).world.holds q v y z) := (ends_iff (s p) q f.1 _ z y).2 ((turned (part p).world q v y z).1 g)
    let Q := fun y : Nat => (∃ z, (x :: o)[k]? = some z ∧ (together part).holds q v y z) ∧ (together part).holds r u x y ∧ c.holds (together part) (x :: o) y
    cases e : (x :: o)[k]? with
    | none => constructor <;> (intro h; change (Option.rec false _ (nth (x :: o) k) : Bool) = true at h; rw [nth_get, e] at h; cases h)
    | some z =>
      have many {n : Nat} (h : Nat.ble n (((part p).ends q (choose v false true) z).count fun y => andb ((part p).on r u x y) (c.sure (part p) (see p) true (x :: o) y)) = true) :
          ∃ l : List Nat, l.length = n ∧ l.Nodup ∧ ∀ y ∈ l, Q y := at_least (ends_apart (s p) q _ z).1 h fun y hy k => by
        have k := (andb_iff _ _).1 k
        have g := (on_iff (s p) r u x y).1 k.1
        exact ⟨⟨z, e, holds_up p q v y z ((turned (part p).world q v y z).2 ((ends_iff (s p) q f.1 _ z y).1 hy))⟩, holds_up p r u x y g, (c' y g).1 k.2⟩
      have those (h : q.wholly (see p) (choose v false true) z = true) (y : Nat) (g : Q y) : y ∈ ((part p).ends q (choose v false true) z).list ∧
          choose (choose ((part p).on r u x y) (c.sure (part p) (see p) false (x :: o) y) (r.settles (see p) u x y)) false true = true := by
        obtain ⟨⟨z', e', a⟩, b, d⟩ := g
        rw [e] at e'; cases e'
        have a' := holds_down s all p q _ z y (wholly_whole h) ((turned (together part) q v y z).1 a)
        refine ⟨there y z ((turned (part p).world q v y z).2 a'), open_to fun k => ?_⟩
        cases i : (part p).on r u x y with
        | true => rw [i] at k; exact (c' y ((on_iff (s p) r u x y).1 i)).2 k d
        | false => rw [i] at k; exact not_there s all p r u x y (by rw [i]; exact k) b
      constructor
      · intro h
        change (Option.rec false _ (nth (x :: o) k) : Bool) = true at h
        rw [nth_get, e] at h
        cases few with
        | true => have h := (andb_iff _ _).1 h; exact at_most h.1 (those h.2)
        | false => exact many h
      · intro h
        change (Option.rec false _ (nth (x :: o) k) : Bool) = true at h
        rw [nth_get, e] at h
        cases few with
        | true => exact fun g => g (many h)
        | false => have h := (andb_iff _ _).1 h; exact fewer h.1 (those h.2)
  | .tie yes r u k, _, o, x, _ => by
    cases e : (x :: o)[k]? with
    | none => constructor <;> (intro h; change (Option.rec false _ (nth (x :: o) k) : Bool) = true at h; rw [nth_get, e] at h; cases h)
    | some y =>
      constructor
      · intro h
        change (Option.rec false _ (nth (x :: o) k) : Bool) = true at h
        rw [nth_get, e] at h
        refine ⟨y, e, ?_⟩
        cases yes with
        | true => exact iff_of_true (there_too s p r u x y h) rfl
        | false => exact iff_of_false (not_there s all p r u x y h) (by decide)
      · intro h ⟨y', e', g⟩
        change (Option.rec false _ (nth (x :: o) k) : Bool) = true at h
        rw [nth_get, e] at h
        cases Option.some.inj (e.symm.trans e')
        cases yes with
        | true => exact not_there s all p r u x y h (g.2 rfl)
        | false => exact absurd (g.1 (there_too s p r u x y h)) (by decide)
  | .lit yes r u n, _, _, x, _ => by
    constructor
    · intro h
      cases yes with
      | true => exact iff_of_true (there_too s p r u x _ h) rfl
      | false => exact iff_of_false (not_there s all p r u x _ h) (by decide)
    · intro h g
      cases yes with
      | true => exact not_there s all p r u x _ h (g.2 rfl)
      | false => exact absurd (g.1 (there_too s p r u x _ h)) (by decide)

/-- A law holds of all the parts together, if each thing that falls under it is looked at in one of them, where all that is read for it is as in all of them. -/
theorem law_together (l : Law) (fit : l.fit = true) (kind : Option Nat)
    (each : ∀ x, (together part).kind x = kind → l.subject.holds (together part) [] x → ∃ p, (part p).known x ∧
      choose (l.subject.sure (part p) (see p) false [] x) true (l.says.sure (part p) (see p) true [] x) = true) :
    ∀ x, (together part).kind x = kind → l.subject.holds (together part) [] x → l.says.holds (together part) [] x := by
  simp only [Law.fit, Bool.and_eq_true] at fit
  intro x k h
  obtain ⟨p, w, a⟩ := each x k h
  cases e : l.subject.sure (part p) (see p) false [] x with
  | true => exact absurd h ((sure_together s all p _ fit.1 [] x w).2 e)
  | false => rw [e] at a; exact (sure_together s all p _ fit.2 [] x w).1 a

end

noncomputable section
/-- The part that a thing is of: the lowest digits of its number, above those of its kind, so that the things of one part stand near each other in its model. `width` is how
many parts there can be. -/
def partIn (width : Nat) (x : Nat) : Nat := Nat.mod (Nat.div x 131072) width
/-- A thing has one part of its own; a number has none. -/
def owns (width : Nat) (p x : Nat) : Bool := choose (number x) false (Nat.beq (partIn width x) p)
/-- Is each line of one node in the other model too, and the thing itself? -/
def covers (m : Model) (c : Nat) (out : List (Prod Nat Row)) : Bool :=
  andb (m.there c) (List.rec true (fun w _ rest => andb (Prod.rec (fun k t => t.all fun y => (m.near c k).has y) w) rest) out)
/-- What a part tells of a thing of another part, that part lends. -/
def borrows (width : Nat) (m : Model) (p : Nat) (lent : List Model) : Bool :=
  m.all (fun _ v => Node.rec (fun c out => choose (number c) true (choose (owns width p c) true (List.rec false (fun l _ rest => choose (covers l c out) true rest) lent))) v) 1 0
/-- What a part lends is its own, and it tells the same. -/
def lends (width : Nat) (m : Model) (p : Nat) (lent : Model) : Bool :=
  lent.all (fun _ v => Node.rec (fun c out => andb (owns width p c) (covers m c out)) v) 1 0
/-- The way out of a thing, where it is written down: that it is and leads nowhere is not the same as that it is not told. -/
def Model.written (m : Model) (x k : Nat) : Option Row :=
  Option.rec none (fun v => Node.rec (fun c out => choose (Nat.beq c x) (List.rec none (fun w _ rest => Prod.rec (fun a t => choose (Nat.beq a k) (some t) rest) w) out) none) v) (m.get (place x))
/-- What a part shows is its own, and there are no more lines there than it shows. -/
def shows (width : Nat) (m : Model) (p : Nat) (shown : Model) : Bool :=
  shown.all (fun _ v => Node.rec (fun c out => andb (owns width p c) (List.rec true (fun w _ rest => andb (Prod.rec (fun k t => (m.near c k).all fun y => t.has y) w) rest) out)) v) 1 0
/-- What may be read in a part: what is its own, and what another shows, if all of that is there. -/
def readable (width : Nat) (m : Model) (p : Nat) (shown : List Model) (x k : Nat) : Bool :=
  choose (owns width p x) true (List.rec false (fun l _ rest => choose (Option.rec false (fun t => t.all fun y => (m.near x k).has y) (l.written x k)) true rest) shown)
end
variable {width : Nat}
theorem owns_one {p q x : Nat} (h : owns width p x = true) (g : owns width q x = true) : p = q := by
  unfold owns at h g
  cases e : number x with
  | true => rw [e] at h; cases h
  | false => rw [e] at h g; exact (Nat.eq_of_beq_eq_true h).symm.trans (Nat.eq_of_beq_eq_true g)
theorem covers_told {m : Model} {c : Nat} {out : List (Nat × Row)} (h : covers m c out = true) : m.there c = true ∧ ∀ w ∈ out, ∀ y ∈ w.2.list, (m.near c w.1).has y = true := by
  have each : ∀ (l : List (Nat × Row)), List.rec (motive := fun _ => Bool) true (fun w _ rest => andb (Prod.rec (fun k t => t.all fun y => (m.near c k).has y) w) rest) l = true →
      ∀ w ∈ l, ∀ y ∈ w.2.list, (m.near c w.1).has y = true := by
    intro l
    induction l with
    | nil => intro _ w hw; exact absurd hw List.not_mem_nil
    | cons a l ih =>
      intro h w hw
      have h := (andb_iff _ _).1 h
      rcases List.mem_cons.1 hw with rfl | hw
      · exact (Row.all_iff _ _).1 h.1
      · exact ih h.2 w hw
  exact ⟨((andb_iff _ _).1 h).1, each out ((andb_iff _ _).1 h).2⟩
theorem has_mem {t : Row} {y : Nat} : t.has y = true → y ∈ t.list := by
  induction t with
  | leaf => intro h; cases h
  | node l v r il ir =>
    intro h
    change choose (Nat.beq y v) true (choose (Nat.ble y v) (l.has y) (r.has y)) = true at h
    simp only [Row.list, List.mem_append, List.mem_cons]
    cases e : Nat.beq y v with
    | true => exact .inr (.inl (Nat.eq_of_beq_eq_true e))
    | false =>
      rw [e] at h
      cases g : Nat.ble y v with
      | true => rw [g] at h; exact .inl (il h)
      | false => rw [g] at h; exact .inr (.inr (ir h))
theorem shown_whole {m shown : Model} {p x k : Nat} {t : Row} (h : shows width m p shown = true) (w : shown.written x k = some t) :
    owns width p x = true ∧ ∀ y ∈ (m.near x k).list, t.has y = true := by
  unfold Model.written at w
  cases g : shown.get (place x) with
  | none => rw [g] at w; cases w
  | some v =>
    obtain ⟨c, out⟩ := v
    rw [g] at w
    change choose (Nat.beq c x) (List.rec none (fun w _ rest => Prod.rec (fun a t => choose (Nat.beq a k) (some t) rest) w) out : Option Row) none = some t at w
    cases e : Nat.beq c x with
    | false => rw [e] at w; cases w
    | true =>
      rw [e] at w
      cases Nat.eq_of_beq_eq_true e
      have a := (andb_iff _ _).1 (Trie.all_at h g)
      refine ⟨a.1, ?_⟩
      have each : ∀ (l : List (Nat × Row)), List.rec (motive := fun _ => Bool) true (fun w _ rest => andb (Prod.rec (fun k t => (m.near x k).all fun y => t.has y) w) rest) l = true →
          (List.rec none (fun w _ rest => Prod.rec (fun a t => choose (Nat.beq a k) (some t) rest) w) l : Option Row) = some t → ∀ y ∈ (m.near x k).list, t.has y = true := by
        intro l
        induction l with
        | nil => intro _ h; cases h
        | cons b l ih =>
          intro h f
          have h := (andb_iff _ _).1 h
          obtain ⟨j, t'⟩ := b
          change choose (Nat.beq j k) (some t') _ = some t at f
          cases e : Nat.beq j k with
          | true => rw [e] at f; cases f; cases Nat.eq_of_beq_eq_true e; exact (Row.all_iff _ _).1 h.1
          | false => rw [e] at f; exact ih h.2 f
      exact each out a.2 w
theorem near_covered {m n : Model} {x k y : Nat} {v : Node} (g : m.get (place x) = some v) (e : v.code = x)
    (h : covers n v.code v.out = true) (hy : y ∈ (m.near x k).list) : y ∈ (n.near x k).list := by
  obtain ⟨v', g', _, l⟩ := mem_known hy
  rw [g] at g'; cases g'
  rw [l] at hy
  rcases look_mem v.out k with n' | n'
  · rw [n'] at hy; exact absurd hy List.not_mem_nil
  · have := (covers_told h).2 _ n' y hy
    rw [e] at this
    exact has_mem this

section
variable {many : Nat} {part : Fin many → Model} (s : ∀ p, (part p).wellFormed = true) (lent : Fin many → Model)
  (shown : Fin many → Model) (hs : ∀ p, shows width (part p) p (shown p) = true)
  (of : Fin many → List (Fin many)) (hb : ∀ p, borrows width (part p) p ((of p).map lent) = true) (hl : ∀ p, lends width (part p) p (lent p) = true)
include s hb hl

omit s in
/-- What any part tells of a thing, the one that owns it tells too; and there is one. -/
theorem owner_tells {q : Fin many} {x : Nat} (odd : number x = false) (w : (part q).known x) : ∃ p : Fin many, owns width p x = true ∧
    (part p).known x ∧ ∀ k, ∀ y ∈ ((part q).near x k).list, y ∈ ((part p).near x k).list := by
  rcases w with w | ⟨v, g, e⟩
  · rw [odd] at w; cases w
  have b := Trie.all_at (hb q) g
  obtain ⟨c, out⟩ := v
  simp only at e; subst e
  simp only [odd, choose] at b
  cases o : owns width q c with
  | true => exact ⟨q, o, .inr ⟨_, g, rfl⟩, fun _ _ h => h⟩
  | false =>
    rw [o] at b
    have found : ∀ (l : List (Fin many)), (List.rec false (fun l _ rest => choose (covers l c out) true rest) (l.map lent) : Bool) = true → ∃ r, covers (lent r) c out = true := by
      intro l
      induction l with
      | nil => intro h; cases h
      | cons a l ih =>
        intro h
        change choose (covers (lent a) c out) true _ = true at h
        cases e : covers (lent a) c out with
        | true => exact ⟨a, e⟩
        | false => rw [e] at h; exact ih h
    obtain ⟨r, h⟩ := found _ b
    rcases there_known (covers_told h).1 with w | ⟨u, g', e'⟩
    · rw [odd] at w; cases w
    have l := (andb_iff _ _).1 (Trie.all_at (hl r) g')
    obtain ⟨d, out'⟩ := u
    simp only at e'; subst e'
    exact ⟨r, l.1, there_known (covers_told l.2).1, fun k y hy => near_covered g' rfl l.2 (near_covered g rfl h hy)⟩

noncomputable section
/-- Does each law hold of `x`, by what may be read? -/
def ruleIn (m : Model) (see : Nat → Nat → Bool) (x : Nat) (l : List Law) : Bool :=
  List.rec true (fun a _ rest => andb (Law.rec (fun s t _ => choose (s.sure m see false [] x) true (t.sure m see true [] x)) a) rest) l
/-- Each thing of the part itself by the laws of its kind: the others are run where they are at home. -/
def passesIn (width : Nat) (m : Model) (p : Nat) (shown : List Model) (kinds : Trie (List Law)) : Bool :=
  m.all (fun _ v => Node.rec (fun x _ => choose (owns width p x) (Option.rec true (ruleIn m (readable width m p shown) x) (kinds.get (kindIn x))) true) v) 1 0
end
omit s hb hl in
theorem rule_in {m : Model} {see : Nat → Nat → Bool} {x : Nat} : ∀ {l : List Law}, ruleIn m see x l = true → ∀ a ∈ l,
    choose (a.subject.sure m see false [] x) true (a.says.sure m see true [] x) = true
  | [], _, a, h => absurd h List.not_mem_nil
  | b :: l, r, a, h => by
    have r := (andb_iff _ _).1 r
    rcases List.mem_cons.1 h with rfl | h
    · exact r.1
    · exact rule_in r.2 a h

include hs in
theorem readable_whole {p : Fin many} {x k : Nat} (h : readable width (part p) p ((of p).map shown) x k = true) (q : Fin many) (y : Nat)
    (hy : y ∈ ((part q).near x k).list) : y ∈ ((part p).near x k).list := by
  obtain ⟨v, g, e, _⟩ := mem_known hy
  have odd : number x = false → ∃ r : Fin many, owns width r x = true ∧ y ∈ ((part r).near x k).list := fun odd =>
    have ⟨r, o, _, t⟩ := owner_tells lent of hb hl odd (.inr ⟨v, g, e⟩); ⟨r, o, t k y hy⟩
  have plain {r : Nat} (o : owns width r x = true) : number x = false := by cases e : number x with | false => rfl | true => unfold owns at o; rw [e] at o; cases o
  unfold readable at h
  cases o : owns width p x with
  | true =>
    obtain ⟨r, o', t⟩ := odd (plain o)
    cases Fin.ext (owns_one o o'); exact t
  | false =>
    rw [o] at h
    have found : ∀ (l : List (Fin many)), (List.rec false (fun l _ rest => choose (Option.rec false (fun t => t.all fun y => ((part p).near x k).has y) (l.written x k)) true rest) (l.map shown) : Bool) = true →
        ∃ r t, (shown r).written x k = some t ∧ t.all (fun y => ((part p).near x k).has y) = true := by
      intro l
      induction l with
      | nil => intro h; cases h
      | cons a l ih =>
        intro h
        change choose (Option.rec false (fun t => t.all fun y => ((part p).near x k).has y) ((shown a).written x k)) true _ = true at h
        cases w : (shown a).written x k with
        | none => rw [w] at h; exact ih h
        | some t =>
          rw [w] at h
          cases e : t.all (fun y => ((part p).near x k).has y) with
          | true => exact ⟨a, t, w, e⟩
          | false => simp only [e] at h; exact ih h
    obtain ⟨r, t, w, e⟩ := found _ h
    obtain ⟨o, all⟩ := shown_whole (hs r) w
    obtain ⟨r', o', there⟩ := odd (plain o)
    cases Fin.ext (owns_one o o')
    exact ((near_ordered (s p) x k).2 y).1 ((Row.all_iff _ _).1 e y (has_mem (all y there)))

include hs in
/-- Each part is run alone, by the kernel; what is so then is so of all of them together, of which no model is there. -/
theorem parts_told {kinds : Trie (List Law)} (fit : kinds.all (fun k l => andb (Nat.ble 1 k) (l.all Law.fit)) 1 0 = true)
    (h : ∀ p : Fin many, passesIn width (part p) p ((of p).map shown) kinds = true) {k : Nat} {l : List Law} (g : kinds.get k = some l) (a : Law) (ha : a ∈ l) :
    ∀ x, (together part).kind x = some k → a.subject.holds (together part) [] x → a.says.holds (together part) [] x := by
  have fk := (andb_iff _ _).1 (Trie.all_at fit g)
  refine law_together s (see := fun p => readable width (part p) p ((of p).map shown)) (fun _ _ _ h => readable_whole s lent shown hs of hb hl h) a (List.all_eq_true.1 fk.2 a ha) (some k) fun x e _ => ?_
  replace e := (kind_joined part x).symm.trans e
  split at e
  · cases e
  next odd =>
  have odd : number x = false := by cases o : number x with | false => rfl | true => exact absurd o odd
  split at e
  · next w =>
    obtain ⟨q, w⟩ := w
    obtain ⟨p, o, w, _⟩ := owner_tells lent of hb hl odd w
    rcases w with w | ⟨v, gx, c⟩
    · rw [odd] at w; cases w
    have r := Trie.all_at (h p) gx
    obtain ⟨y, out⟩ := v
    simp only at c; subst c
    simp only [Option.some.injEq] at e
    simp only [o, e, g, choose] at r
    exact ⟨p, .inr ⟨_, gx, rfl⟩, rule_in r a ha⟩
  · simp only [Option.some.injEq] at e
    have := (Nat.ble_eq).mp fk.1
    omega

include hs in
/-- That there is one is told by the part in which it is. -/
theorem case_told {p : Fin many} {k x : Nat} {c : Cond} (fit : c.fit = true) (there : (part p).there x = true) (kind : Model.ofKind k x = true)
    (h : c.sure (part p) (readable width (part p) p ((of p).map shown)) true [] x = true) :
    ∃ x, (together part).kind x = some k ∧ c.holds (together part) [] x := by
  have w := there_known there
  have odd : number x = false := by cases e : number x with | false => rfl | true => unfold Model.ofKind at kind; rw [e] at kind; cases kind
  unfold Model.ofKind at kind
  rw [odd] at kind
  refine ⟨x, ?_, (sure_together s (see := fun p => readable width (part p) p ((of p).map shown)) (fun _ _ _ h => readable_whole s lent shown hs of hb hl h)
    p c fit [] x w).1 h⟩
  rw [← kind_together p x w, kind_known w odd, Nat.eq_of_beq_eq_true kind]

noncomputable section
/-- Where many parts have a line each to one thing, each part counts its own: that there are at most so many of them. -/
def countsIn (width : Nat) (m : Model) (p : Nat) (see : Nat → Nat → Bool) (k : Nat) (r : Nat) (u : Bool) (c : Cond) (most : Nat) : Bool :=
  m.all (fun _ v => Node.rec (fun x _ => choose (Model.ofKind k x) (andb
    ((m.near x (way r u)).all fun y => choose (number y) false true)
    (Nat.ble ((m.near x (way r u)).count fun y => choose (owns width p y) (choose (c.sure m see false [x] y) false true) false) most)) true) v) 1 0
end
omit s hb hl in
theorem sum_more {A : Type} (f g : A → Nat) : ∀ (l : List A), (∀ a ∈ l, f a ≤ g a) → (l.map f).sum ≤ (l.map g).sum ∧ ((∃ a ∈ l, f a + 1 ≤ g a) → (l.map f).sum + 1 ≤ (l.map g).sum)
  | [], _ => ⟨Nat.le_refl _, fun ⟨_, h, _⟩ => absurd h List.not_mem_nil⟩
  | a :: l, h => by
    have a' := h a List.mem_cons_self
    have ⟨i, j⟩ := sum_more f g l fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons, List.sum_cons]
    refine ⟨by omega, fun ⟨b, hb, e⟩ => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · omega
    · have := j ⟨b, hb, e⟩; omega
omit s hb hl in
/-- If each falls to some of them, there are no more than fall to one and to another together. -/
theorem shared_out {A P : Type} (q : P → A → Bool) (ps : List P) : ∀ (l : List A), (∀ a ∈ l, ∃ p ∈ ps, q p a = true) → l.length ≤ (ps.map fun p => (l.filter (q p)).length).sum
  | [], _ => Nat.zero_le _
  | a :: l, h => by
    have i := shared_out q ps l fun b hb => h b (List.mem_cons_of_mem _ hb)
    obtain ⟨p, hp, e⟩ := h a List.mem_cons_self
    have := (sum_more (fun p => (l.filter (q p)).length) (fun p => ((a :: l).filter (q p)).length) ps fun p _ => by
      simp only [List.filter_cons]; split <;> simp).2 ⟨p, hp, by simp [e]⟩
    simp only [List.length_cons]
    omega

include hs in
/-- There are at most so many of all, if those that each part counts of its own are together no more. -/
theorem counts_told {k r : Nat} {u : Bool} {c : Cond} (fit : c.fit = true) (some' : 1 ≤ k) (most : Fin many → Nat) {n : Nat} (few : ((List.finRange many).map most).sum ≤ n)
    (h : ∀ p, countsIn width (part p) p (readable width (part p) p ((of p).map shown)) k r u c (most p) = true) :
    ∀ x, (together part).kind x = some k → (Cond.most n (.line r) u c).holds (together part) [] x := by
  intro x kind ⟨l, size, once, all⟩
  replace kind := (kind_joined part x).symm.trans kind
  split at kind
  · cases kind
  next odd =>
  have odd : number x = false := by cases o : number x with | false => rfl | true => exact absurd o odd
  split at kind
  case isFalse => simp only [Option.some.injEq] at kind; omega
  simp only [Option.some.injEq] at kind
  have whole := fun p x k (h : readable width (part p) p ((of p).map shown) x k = true) => readable_whole s lent shown hs of hb hl h
  have ofKind : Model.ofKind k x = true := by unfold Model.ofKind; rw [odd, kind]; exact Nat.beq_refl k
  -- What a part has at `x`, it has counted.
  have counted (p : Fin many) (y : Nat) (hy : y ∈ ((part p).near x (way r u)).list) : number y = false ∧
      ((part p).near x (way r u)).count (fun y => choose (owns width p y) (choose (c.sure (part p) (readable width (part p) p ((of p).map shown)) false [x] y) false true) false) ≤ most p := by
    obtain ⟨v, g, e, _⟩ := mem_known hy
    have a := Trie.all_at (h p) g
    obtain ⟨d, out⟩ := v
    simp only at e; subst e
    simp only [ofKind, choose, andb_iff, Nat.ble_eq] at a
    have b := (Row.all_iff _ _).1 a.1 y hy
    cases o : number y with
    | true => rw [o] at b; cases b
    | false => exact ⟨rfl, a.2⟩
  -- Each of them is in the part that owns it, and counted there.
  have home (y : Nat) (hy : y ∈ l) : ∃ p : Fin many, owns width p y = true ∧ y ∈ ((part p).near x (way r u)).list ∧
      choose (c.sure (part p) (readable width (part p) p ((of p).map shown)) false [x] y) false true = true := by
    obtain ⟨line, holds⟩ := all y hy
    have : ∃ q, y ∈ ((part q).near x (way r u)).list := by
      cases u with
      | false => exact line
      | true => obtain ⟨q, g⟩ := line; exact ⟨q, (back (s q) r x y).2 g⟩
    obtain ⟨q, g⟩ := this
    have plain := (counted q y g).1
    have b := near_back (s q) g
    obtain ⟨v, gy, e, _⟩ := mem_known b
    obtain ⟨p, o, w, t⟩ := owner_tells lent of hb hl plain (.inr ⟨v, gy, e⟩)
    have there : y ∈ ((part p).near x (way r u)).list := by
      have b := near_back (s p) (t _ x b)
      have : turn (turn (way r u)) = way r u := by
        cases u with
        | false => change turn (turn (2 * r)) = 2 * r; rw [turn_even, turn_odd]
        | true => change turn (turn (2 * r + 1)) = 2 * r + 1; rw [turn_odd, turn_even]
      rwa [this] at b
    exact ⟨p, o, there, open_to fun k => (sure_together s (see := fun p => readable width (part p) p ((of p).map shown)) whole p c fit [x] y w).2 k holds⟩
  have total := shared_out (fun (p : Fin many) y => owns width p y) (List.finRange many) l fun y hy => have ⟨p, o, _⟩ := home y hy; ⟨p, List.mem_finRange p, o⟩
  have each := (sum_more (fun p : Fin many => (l.filter fun y => owns width p y).length) most (List.finRange many) fun p _ => by
    change (l.filter fun y => owns width p y).length ≤ most p
    cases e : l.filter fun y => owns width p y with
    | nil => exact Nat.zero_le _
    | cons y t =>
      rw [← e]
      have here (y : Nat) (hy : y ∈ l.filter fun y => owns width p y) : y ∈ ((part p).near x (way r u)).list ∧
          choose (c.sure (part p) (readable width (part p) p ((of p).map shown)) false [x] y) false true = true := by
        obtain ⟨a, b⟩ := List.mem_filter.1 hy
        obtain ⟨q, o, g⟩ := home y a
        cases Fin.ext (owns_one b o); exact g
      have first := here y (by rw [e]; exact List.mem_cons_self)
      refine Nat.le_trans ?_ (counted p y first.1).2
      rw [Row.count_filter]
      exact short _ _ (once.filter _) fun y hy => List.mem_filter.2 ⟨(here y hy).1, by simp only [(List.mem_filter.1 hy).2]; exact (here y hy).2⟩).1
  replace size : @List.length Nat l = n + 1 := size
  rw [size] at total
  omega

noncomputable section
/-- Does each line have at its two ends what it is to have? Where a line starts at a thing of another part, it is looked at there. -/
def typedIn (width : Nat) (m : Model) (p : Nat) (see : Nat → Nat → Bool) (ends : Trie (Prod Cond Cond)) : Bool :=
  m.all (fun _ v => Node.rec (fun x out => choose (choose (number x) true (owns width p x)) (List.rec true (fun w _ rest => andb
    (Prod.rec (fun k t => choose (Nat.beq (Nat.mod k 2) 0) (Option.rec false (fun e => andb (e.1.sure m see true [] x) (t.all (e.2.sure m see true []))) (ends.get (Nat.div k 2))) true) w) rest) out) true) v) 1 0
end
include hs in
/-- What stands at the two ends of a line is told by the part that has the line. -/
theorem ends_together {ends : Trie (Cond × Cond)} (fit : ends.all (fun _ e => andb e.1.fit e.2.fit) 1 0 = true) (h : ∀ p, typedIn width (part p) p (readable width (part p) p ((of p).map shown)) ends = true)
    (r x y : Nat) (l : (together part).line r x y) : ∃ a b, ends.get r = some (a, b) ∧ a.holds (together part) [] x ∧ b.holds (together part) [] y := by
  have : ∃ p : Fin many, choose (number x) true (owns width p x) = true ∧ y ∈ ((part p).near x (way r false)).list := by
    obtain ⟨p, l⟩ := l
    cases e : number x with
    | true => exact ⟨p, rfl, l⟩
    | false =>
      obtain ⟨v, g, e', _⟩ := mem_known l
      obtain ⟨p, o, _, t⟩ := owner_tells lent of hb hl e (.inr ⟨v, g, e'⟩)
      exact ⟨p, o, t _ y l⟩
  obtain ⟨p, mine, l⟩ := this
  have whole := fun p x k (h : readable width (part p) p ((of p).map shown) x k = true) => readable_whole s lent shown hs of hb hl h
  obtain ⟨v, g, c, e⟩ := mem_known l
  have l' := l
  rw [e] at l'
  rcases look_mem v.out (way r false) with n | n
  · rw [n] at l'; exact absurd l' List.not_mem_nil
  have k := Trie.all_at (h p) g
  obtain ⟨z, out⟩ := v
  simp only at c n l'
  subst c
  simp only [mine] at k
  have each : ∀ (l : List (Nat × Row)), List.rec (motive := fun _ => Bool) true (fun w _ rest => andb
      (Prod.rec (fun k t => choose (Nat.beq (Nat.mod k 2) 0) (Option.rec false (fun e => andb (e.1.sure (part p) (readable width (part p) p ((of p).map shown)) true [] z)
        (t.all (e.2.sure (part p) (readable width (part p) p ((of p).map shown)) true []))) (ends.get (Nat.div k 2))) true) w) rest) l = true →
      ∀ w ∈ l, choose (Nat.beq (Nat.mod w.1 2) 0) (Option.rec false (fun e => andb (e.1.sure (part p) (readable width (part p) p ((of p).map shown)) true [] z)
        (w.2.all (e.2.sure (part p) (readable width (part p) p ((of p).map shown)) true []))) (ends.get (Nat.div w.1 2)) : Bool) true = true := by
    intro l
    induction l with
    | nil => intro _ _ h; exact absurd h List.not_mem_nil
    | cons a l ih =>
      intro h w hw
      have h := (andb_iff _ _).1 h
      rcases List.mem_cons.1 hw with rfl | hw
      · exact h.1
      · exact ih h.2 w hw
  have k := each out k _ n
  have even : Nat.beq (Nat.mod (way r false) 2) 0 = true := by
    change Nat.beq ((2 * r) % 2) 0 = true; rw [show (2 * r) % 2 = 0 by omega]; rfl
  have half : Nat.div (way r false) 2 = r := by change 2 * r / 2 = r; omega
  simp only [even, half, choose] at k
  cases f : ends.get r with
  | none => rw [f] at k; cases k
  | some e =>
    obtain ⟨a, b⟩ := e
    rw [f] at k
    simp only [andb_iff, Row.all_iff] at k
    have fit := Trie.all_at fit f
    simp only [andb_iff] at fit
    exact ⟨a, b, rfl, (sure_together s (see := fun p => readable width (part p) p ((of p).map shown)) whole p a fit.1 [] z (.inr ⟨_, g, rfl⟩)).1 k.1,
      (sure_together s (see := fun p => readable width (part p) p ((of p).map shown)) whole p b fit.2 [] y (ends_known (s p) (.line r) false z y l)).1 (k.2 y l')⟩

noncomputable section
/-- A numeral as it stands in a part, where all that leads from it may be read. -/
def Model.standsIn (m : Model) (see : Nat → Nat → Bool) (rests sets width : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun x v => andb (see x (way sets false)) (Nat.beq v (digit (m.near x (way sets false)))))
    (fun _ more x v => andb (see x (way sets false)) (andb (Nat.beq (Nat.mod v 2) (digit (m.near x (way sets false)))) ((m.near x (way rests false)).only fun y => more y (Nat.div v 2)))) width
/-- The bytes that a part owns, from the place at which they begin. -/
def ByteLayout.eachIn (c : ByteLayout) (width : Nat) (m : Model) (p : Nat) (see : Nat → Nat → Bool) (its : Row) (l : List (Prod Nat Nat)) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun a _ rest i => Prod.rec (fun x v => andb (andb (owns width p x) (its.has x))
    (andb (andb (see x (way c.at' false)) ((m.near x (way c.at' false)).only fun p => m.standsIn see c.placeRests c.placeSets 15 p i))
      (andb (andb (see x (way c.worth false)) ((m.near x (way c.worth false)).only fun p => m.standsIn see c.worthRests c.worthSets 7 p v)) (rest (Nat.succ i))))) a) l
def bytesIn (width : Nat) (m : Model) (p : Nat) (see : Nat → Nat → Bool) (c : ByteLayout) (file : Nat) (l : List (Prod Nat Nat)) (start : Nat) : Bool :=
  andb (Nat.beq ((m.near file (way c.within true)).count fun x => owns width p x) l.length)
    (andb ((m.near file (way c.within true)).all fun x => choose (number x) false true) (c.eachIn width m p see (m.near file (way c.within true)) l start))
end
omit s hb hl in
theorem bare_of {t : Row} (h : t.list = []) : t.bare = true := by cases t with | leaf => rfl | node l v r => simp [Row.list] at h
omit s hb hl in
theorem only_of {p : Nat → Bool} {t : Row} {v : Nat} (h : t.list = [v]) (k : p v = true) : t.only p = true := by
  cases t with
  | leaf => simp [Row.list] at h
  | node l w r =>
    simp only [Row.list] at h
    have : l.list = [] ∧ w = v ∧ r.list = [] := by cases e : l.list <;> simp_all
    exact (andb_iff _ _).2 ⟨bare_of this.1, (andb_iff _ _).2 ⟨bare_of this.2.2, by rw [this.2.1]; exact k⟩⟩
omit s hb hl in
theorem sublist_flat {A P : Type} (f : P → List A) {p : P} : ∀ {ps : List P}, p ∈ ps → (f p).Sublist (ps.flatMap f)
  | q :: ps, h => by
    rw [List.flatMap_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact List.sublist_append_left _ _
    · exact (sublist_flat f h).trans (List.sublist_append_right _ _)
omit s hb hl in
theorem stands_in {p : Fin many} {see : Nat → Nat → Bool} (whole : ∀ x k, see x k = true → ∀ (q : Fin many) (y : Nat), y ∈ ((part q).near x k).list → y ∈ ((part p).near x k).list)
    (rests sets : Nat) : ∀ (width x v : Nat), (part p).standsIn see rests sets width x v = true → (part p).stands rests sets width x v = true ∧ (together part).stands rests sets width x v
  | 0, x, v, h => by
    have h := (andb_iff _ _).1 h
    refine ⟨h.2, ?_⟩
    have e : v = digit ((part p).near x (way sets false)) := Nat.eq_of_beq_eq_true h.2
    rcases digit_or ((part p).near x (way sets false)) with ⟨a, y, b⟩ | ⟨a, b⟩
    · exact .inl ⟨⟨y, p, b⟩, e.trans a⟩
    · exact .inr ⟨fun ⟨y, q, l⟩ => b ⟨y, whole _ _ h.1 q y l⟩, e.trans a⟩
  | n + 1, x, v, h => by
    have ⟨h1, h2⟩ := (andb_iff _ _).1 h
    have ⟨h2, h3⟩ := (andb_iff _ _).1 h2
    have e := Nat.eq_of_beq_eq_true h2
    obtain ⟨y, l, k⟩ := only_one h3
    obtain ⟨a', b'⟩ := stands_in whole rests sets n y _ k
    have e : v % 2 = digit ((part p).near x (way sets false)) := e
    refine ⟨(andb_iff _ _).2 ⟨h2, only_of l a'⟩, y, v / 2, ⟨p, ?_⟩, b', ?_⟩
    · rw [l]; exact List.mem_cons_self
    · rcases digit_or ((part p).near x (way sets false)) with ⟨a, y, b⟩ | ⟨a, b⟩
      · exact .inl ⟨⟨y, p, b⟩, by omega⟩
      · exact .inr ⟨fun ⟨y, q, l⟩ => b ⟨y, whole _ _ h1 q y l⟩, by omega⟩
omit s hb hl in
theorem each_in {m : Model} {p : Nat} {see : Nat → Nat → Bool} (c : ByteLayout) (its : Row) : ∀ (l : List (Nat × Nat)) (n : Nat), c.eachIn width m p see its l n = true → ∀ (i x v : Nat), l[i]? = some (x, v) →
    (owns width p x = true ∧ its.has x = true) ∧ (see x (way c.at' false) = true ∧ ∃ p, (m.near x (way c.at' false)).list = [p] ∧ m.standsIn see c.placeRests c.placeSets 15 p (n + i) = true) ∧
      see x (way c.worth false) = true ∧ ∃ p, (m.near x (way c.worth false)).list = [p] ∧ m.standsIn see c.worthRests c.worthSets 7 p v = true
  | [], _, _, _, _, _, h => by simp at h
  | (y, w) :: l, n, h, i, x, v, g => by
    have ⟨h1, h⟩ := (andb_iff _ _).1 h
    have ⟨h2, h⟩ := (andb_iff _ _).1 h
    have ⟨h3, h⟩ := (andb_iff _ _).1 h
    cases i with
    | zero =>
      simp at g; obtain ⟨rfl, rfl⟩ := g
      have h2 := (andb_iff _ _).1 h2
      have h3 := (andb_iff _ _).1 h3
      exact ⟨(andb_iff _ _).1 h1, ⟨h2.1, only_one h2.2⟩, h3.1, only_one h3.2⟩
    | succ i =>
      have := each_in c its l (n + 1) h i x v (by simpa using g)
      rwa [Nat.add_right_comm, Nat.add_assoc] at this
omit s hb hl in
/-- Where in one of the lists that which stands at a place of them all is. -/
theorem at_flat {A P : Type} (f : P → List A) (a : A) : ∀ (ps : List P) (i : Nat), (ps.flatMap f)[i]? = some a →
    ∃ k p j, ps[k]? = some p ∧ (f p)[j]? = some a ∧ i = ((ps.take k).map fun p => (f p).length).sum + j
  | [], i, h => by simp at h
  | p :: ps, i, h => by
    rw [List.flatMap_cons, List.getElem?_append] at h
    split at h
    · exact ⟨0, p, i, rfl, h, by simp⟩
    next o =>
      obtain ⟨k, q, j, a, b, e⟩ := at_flat f a ps _ h
      exact ⟨k + 1, q, j, a, b, by simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; omega⟩

include hs in
/-- Each part tells its own bytes and where they begin; one after the other, they are all of the file. -/
theorem bytes_told {c : ByteLayout} {file : Nat} (l : Fin many → List (Nat × Nat)) (start : Fin many → Nat) (first : ∀ p : Fin many, p.1 = 0 → start p = 0)
    (next : ∀ p q : Fin many, q.1 = p.1 + 1 → start q = start p + (l p).length)
    (h : ∀ p, bytesIn width (part p) p (readable width (part p) p ((of p).map shown)) c file (l p) (start p) = true) :
    c.told (together part) file (((List.finRange many).flatMap l).map (·.2)) := by
  have whole := fun (p : Fin many) x k (h : readable width (part p) p ((of p).map shown) x k = true) => readable_whole s lent shown hs of hb hl h
  have parts (p : Fin many) := (andb_iff _ _).1 (h p)
  have each (p : Fin many) := each_in c _ (l p) _ ((andb_iff _ _).1 (parts p).2).2
  have pick {A : Type} {f : Nat × Nat → A} {l : List (Nat × Nat)} {i : Nat} {x : A} (h : (l.map f)[i]? = some x) : ∃ a, l[i]? = some a ∧ f a = x := by
    rw [List.getElem?_map] at h
    cases g : l[i]? with
    | none => rw [g] at h; cases h
    | some a => rw [g] at h; cases h; exact ⟨a, rfl, rfl⟩
  have begins : ∀ (k : Nat) (p : Fin many), p.1 = k → start p = (((List.finRange many).take k).map fun p => (l p).length).sum := by
    intro k
    induction k with
    | zero => intro p e; rw [first p e]; rfl
    | succ k ih =>
      intro p e
      have o : k < many := by omega
      rw [next ⟨k, o⟩ p e, ih ⟨k, o⟩ rfl, List.take_add_one, List.getElem?_eq_getElem (by simpa using o)]
      simp
  -- What stands at a place of all the bytes, a part tells.
  have found {i x v : Nat} (g : ((List.finRange many).flatMap l)[i]? = some (x, v)) : ∃ p j, (l p)[j]? = some (x, v) ∧ i = start p + j := by
    obtain ⟨k, p, j, a, b, e⟩ := at_flat l _ _ _ g
    have : p.1 = k := by
      obtain ⟨o, e⟩ := List.getElem?_eq_some_iff.1 a
      rw [← e]; simp
    exact ⟨p, j, b, by rw [e, begins k p this]⟩
  have one : (((List.finRange many).flatMap l).map (·.1)).Nodup := by
    refine List.pairwise_iff_getElem.2 fun i j hi hj ij h => ?_
    obtain ⟨⟨x, v⟩, a, e⟩ := pick (List.getElem?_eq_getElem hi)
    obtain ⟨⟨y, w⟩, b, e'⟩ := pick (List.getElem?_eq_getElem hj)
    rw [h, ← e'] at e; simp only at e; subst e
    obtain ⟨p, i', a, ei⟩ := found a
    obtain ⟨q, j', b, ej⟩ := found b
    have a := each p _ _ _ a
    have b := each q _ _ _ b
    cases Fin.ext (owns_one a.1.1 b.1.1)
    obtain ⟨_, u, a1, a2⟩ := a.2.1
    obtain ⟨_, u', b1, b2⟩ := b.2.1
    rw [a1] at b1; cases b1
    have := stands_one _ _ _ _ _ _ (stands_in (whole p) _ _ _ _ _ a2).1 (stands_in (whole p) _ _ _ _ _ b2).1
    omega
  refine ⟨((List.finRange many).flatMap l).map (·.1), (List.length_map _).trans (List.length_map _).symm, one, fun x => ⟨fun ⟨q, line⟩ => ?_, fun hx => ?_⟩, fun i x v hx hv => ?_⟩
  · -- One in the file is owned by a part, and that has told as many as it owns.
    have there := (back (s q) c.within file x).2 line
    have plain : number x = false := by
      have := (Row.all_iff _ _).1 ((andb_iff _ _).1 (parts q).2).1 x there
      cases e : number x with | false => rfl | true => rw [e] at this; cases this
    obtain ⟨v, gy, e, _⟩ := mem_known line
    obtain ⟨p, o, _, t⟩ := owner_tells lent of hb hl plain (.inr ⟨v, gy, e⟩)
    have there := (back (s p) c.within file x).2 (t _ file line)
    refine List.mem_map.2 ?_
    suffices x ∈ (l p).map (·.1) by
      obtain ⟨a, ha, e⟩ := List.mem_map.1 this
      exact ⟨a, List.mem_flatMap.2 ⟨p, List.mem_finRange p, ha⟩, e⟩
    refine Classical.byContradiction fun no => ?_
    have mine : ((l p).map (·.1)).Nodup := by
      have : ((l p).map (·.1)).Sublist (((List.finRange many).flatMap l).map (·.1)) := (sublist_flat l (List.mem_finRange p)).map _
      exact one.sublist this
    have := short (x :: (l p).map (·.1)) (((part p).near file (way c.within true)).list.filter fun x => owns width p x) (List.nodup_cons.2 ⟨no, mine⟩) fun y hy => by
      refine List.mem_filter.2 ?_
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨there, o⟩
      · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hy
        obtain ⟨⟨z, v⟩, g, e⟩ := pick hi
        simp only at e; subst e
        have := (each p _ _ _ g).1
        exact ⟨((near_ordered (s p) _ _).2 _).1 this.2, this.1⟩
    have n := Nat.eq_of_beq_eq_true (parts p).1
    rw [Row.count_filter] at n
    rw [n] at this
    have more : (x :: (l p).map (·.1)).length = (l p).length + 1 := congrArg (· + 1) (List.length_map _)
    exact Nat.not_succ_le_self _ (more ▸ this)
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
    obtain ⟨⟨z, v⟩, g, e⟩ := pick hi
    simp only at e; subst e
    obtain ⟨p, j, g, _⟩ := found g
    exact ⟨p, (back (s p) c.within file _).1 (((near_ordered (s p) _ _).2 _).1 (each p _ _ _ g).1.2)⟩
  · obtain ⟨⟨z, w⟩, g, e⟩ := pick hx
    simp only at e; subst e
    rw [List.getElem?_map, g] at hv
    cases hv
    obtain ⟨p, j, g, e⟩ := found g
    obtain ⟨_, ⟨sa, u, a, b⟩, sb, r, a', b'⟩ := each p _ _ _ g
    rw [← e] at b
    exact ⟨⟨u, fun y => ⟨fun ⟨q, m⟩ => List.mem_singleton.1 (a ▸ whole p _ _ sa q y m), fun e => ⟨p, by rw [a, e]; exact List.mem_cons_self⟩⟩, (stands_in (whole p) _ _ _ _ _ b).2⟩,
      r, fun y => ⟨fun ⟨q, m⟩ => List.mem_singleton.1 (a' ▸ whole p _ _ sb q y m), fun e => ⟨p, by rw [a', e]; exact List.mem_cons_self⟩⟩, (stands_in (whole p) _ _ _ _ _ b').2⟩

end
/-- One part as it is written: its own model, what it lends and shows of it, from which parts it takes what is not its own, and its bytes from the place they begin at. -/
structure Piece where
  model : Model
  lent : Model
  shown : Model
  of : List Nat
  bytes : List (Prod Nat Nat)
  start : Nat
/-- Each of a list, with its place in it. -/
inductive Each {A : Type} (P : Nat → A → Prop) : Nat → List A → Prop
  | nil (i : Nat) : Each P i []
  | cons (i : Nat) (a : A) (l : List A) (h : P i a) (t : Each P (Nat.succ i) l) : Each P i (a :: l)
theorem Each.at {A : Type} {P : Nat → A → Prop} : ∀ {i : Nat} {l : List A}, Each P i l → ∀ p : Fin l.length, P (i + p) (l.get p)
  | _, _, .nil _, p => p.elim0
  | i, _, .cons _ a l h t, ⟨0, _⟩ => h
  | i, _, .cons _ a l h t, ⟨p + 1, o⟩ => by
    have := t.at ⟨p, Nat.lt_of_succ_lt_succ o⟩
    rwa [Nat.succ_add, ← Nat.add_succ] at this
theorem Each.of' {A : Type} {P : Nat → A → Prop} {l : List A} (h : Each P 0 l) (p : Fin l.length) : P p (l.get p) := by simpa using h.at p
/-- The places that are named, as those there are. -/
def within (n : Nat) (l : List Nat) : List (Fin n) := l.filterMap fun p => if h : p < n then some ⟨p, h⟩ else none
/-- What those lend from which a part takes. -/
def lentTo (l : List Piece) (a : Piece) : List Model := (within l.length a.of).map fun q => (l.get q).lent
/-- What the kernel is to run of one part alone. What it takes from others is given as they lend and show it. -/
structure Piece.Fine (width : Nat) (l : List Piece) (p : Nat) (a : Piece) : Prop where
  formed : a.model.wellFormed = true
  lends : lends width a.model p a.lent = true
  shows : shows width a.model p a.shown = true
  borrows : borrows width a.model p (lentTo l a) = true
def partOf (l : List Piece) (p : Fin l.length) : Model := (l.get p).model
def shownTo (l : List Piece) (a : Piece) : List Model := (within l.length a.of).map fun q => (l.get q).shown
/-- The laws, of a program in parts. -/
theorem pieces_told {l : List Piece} (fine : Each (Piece.Fine width l) 0 l) {kinds : Trie (List Law)} (fit : kinds.all (fun k l => andb (Nat.ble 1 k) (l.all Law.fit)) 1 0 = true)
    (h : Each (fun p a => passesIn width a.model p (shownTo l a) kinds = true) 0 l) {k : Nat} {laws : List Law} (g : kinds.get k = some laws) (a : Law) (ha : a ∈ laws) :
    ∀ x, (together (partOf l)).kind x = some k → a.subject.holds (together (partOf l)) [] x → a.says.holds (together (partOf l)) [] x :=
  parts_told (fun p => (fine.of' p).formed) (fun p => (l.get p).lent) (fun p => (l.get p).shown) (fun p => (fine.of' p).shows)
    (fun p => within l.length (l.get p).of) (fun p => (fine.of' p).borrows) (fun p => (fine.of' p).lends) fit (fun p => h.of' p) g a ha
theorem pieces_count {l : List Piece} (fine : Each (Piece.Fine width l) 0 l) {k r : Nat} {u : Bool} {c : Cond} (fit : c.fit = true) (some' : 1 ≤ k) (most : List Nat) {n : Nat}
    (few : ((List.finRange l.length).map fun (p : Fin l.length) => most.getD p.1 0).sum ≤ n) (h : Each (fun p a => countsIn width a.model p (readable width a.model p (shownTo l a)) k r u c (most.getD p 0) = true) 0 l) :
    ∀ x, (together (partOf l)).kind x = some k → (Cond.most n (.line r) u c).holds (together (partOf l)) [] x :=
  counts_told (fun p => (fine.of' p).formed) (fun p => (l.get p).lent) (fun p => (l.get p).shown) (fun p => (fine.of' p).shows)
    (fun p => within l.length (l.get p).of) (fun p => (fine.of' p).borrows) (fun p => (fine.of' p).lends) fit some' (fun p => most.getD p 0) few (fun p => h.of' p)
/-- Does each part begin where the one before it ends? -/
noncomputable def chained (n : Nat) (l : List Piece) : Bool := List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun a _ rest n => andb (Nat.beq a.start n) (rest (Nat.add n a.bytes.length))) l n
theorem chained_at : ∀ {l : List Piece} {n : Nat}, chained n l = true → (∀ a, l[0]? = some a → a.start = n) ∧ ∀ i a b, l[i]? = some a → l[i + 1]? = some b → b.start = a.start + a.bytes.length
  | [], _, _ => ⟨fun _ h => by simp at h, fun _ _ _ h => by simp at h⟩
  | a :: l, n, h => by
    have ⟨h1, h2⟩ := (andb_iff _ _).1 h
    have ⟨i1, i2⟩ := chained_at (l := l) h2
    have e := Nat.eq_of_beq_eq_true h1
    refine ⟨fun b hb => by simp at hb; subst hb; exact e, fun i b c hb hc => ?_⟩
    cases i with
    | zero => simp at hb hc; subst hb; rw [i1 c (by simpa using hc), e]; rfl
    | succ i => exact i2 i b c (by simpa using hb) (by simpa using hc)
theorem flat_get {A B : Type} (f : A → List B) (l : List A) : (List.finRange l.length).flatMap (fun p => f (l.get p)) = l.flatMap f := by
  have : (List.finRange l.length).map l.get = l := List.ext_getElem (by simp) fun i a b => by simp
  conv => rhs; rw [← this, List.flatMap_map]
theorem pieces_bytes {l : List Piece} (fine : Each (Piece.Fine width l) 0 l) {c : ByteLayout} {file : Nat} (chain : chained 0 l = true)
    (h : Each (fun p a => bytesIn width a.model p (readable width a.model p (shownTo l a)) c file a.bytes a.start = true) 0 l) :
    c.told (together (partOf l)) file ((l.flatMap (·.bytes)).map (·.2)) := by
  have ⟨c1, c2⟩ := chained_at chain
  have := bytes_told (fun p => (fine.of' p).formed) (fun p => (l.get p).lent) (fun p => (l.get p).shown) (fun p => (fine.of' p).shows)
    (fun p => within l.length (l.get p).of) (fun p => (fine.of' p).borrows) (fun p => (fine.of' p).lends) (c := c) (file := file) (fun p => (l.get p).bytes) (fun p => (l.get p).start)
    (fun p e => c1 _ (by rw [← e, List.getElem?_eq_getElem p.2]; rfl))
    (fun p q e => c2 p _ _ (by rw [List.getElem?_eq_getElem p.2]; rfl) (by rw [← e, List.getElem?_eq_getElem q.2]; rfl)) (fun p => h.of' p)
  rwa [flat_get (·.bytes) l] at this
noncomputable section
/-- Is the case of a law in the part that owns it, as far as that part may tell? -/
def caseAt (width : Nat) (l : List Piece) (k : Nat) (c : Cond) (x : Nat) : Bool :=
  Option.rec false (fun a => andb (a.model.there x) (andb (Model.ofKind k x) (c.sure a.model (readable width a.model (partIn width x) (shownTo l a)) true [] x))) l[partIn width x]?
def caseEach (width : Nat) (l : List Piece) (k : Nat) (laws : List Law) : Bool := andb (Nat.ble 1 k) (laws.all fun a => andb a.fit (Option.rec true (caseAt width l k a.subject) a.case))
def casesIn (width : Nat) (l : List Piece) (kinds : Trie (List Law)) : Bool := kinds.all (caseEach width l) 1 0
end
theorem case_at {l : List Piece} (fine : Each (Piece.Fine width l) 0 l) {k x : Nat} {c : Cond} (fit : c.fit = true) (h : caseAt width l k c x = true) :
    ∃ x, (together (partOf l)).kind x = some k ∧ c.holds (together (partOf l)) [] x := by
  unfold caseAt at h
  cases e : l[partIn width x]? with
  | none => rw [e] at h; cases h
  | some a =>
    rw [e] at h
    have ⟨h1, h⟩ := (andb_iff _ _).1 h
    have ⟨h2, h3⟩ := (andb_iff _ _).1 h
    obtain ⟨o, e⟩ := List.getElem?_eq_some_iff.1 e
    subst e
    exact case_told (p := (⟨_, o⟩ : Fin l.length)) (fun p => (fine.of' p).formed) (fun p => (l.get p).lent) (fun p => (l.get p).shown) (fun p => (fine.of' p).shows)
      (fun p => within l.length (l.get p).of) (fun p => (fine.of' p).borrows) (fun p => (fine.of' p).lends) fit h1 h2 h3
theorem Trie.all_mono {A : Type} {p q : Nat → A → Bool} (i : ∀ n v, p n v = true → q n v = true) : ∀ (t : Trie A) (a b : Nat), t.all p a b = true → t.all q a b = true
  | .leaf, _, _, h => h
  | .node v l r, a, b, h => by
    have ⟨h1, h⟩ := (andb_iff _ _).1 h
    have ⟨h2, h3⟩ := (andb_iff _ _).1 h
    refine (andb_iff _ _).2 ⟨?_, (andb_iff _ _).2 ⟨Trie.all_mono i l _ _ h2, Trie.all_mono i r _ _ h3⟩⟩
    cases v with
    | none => rfl
    | some v => exact i _ v h1
theorem law_fit {a : Law} (h : a.fit = true) : a.subject.fit = true := ((andb_iff _ _).1 h).1
/-- What the laws say of all the parts together, in the form in which they say it of one model. -/
theorem pieces_laws {l : List Piece} (fine : Each (Piece.Fine width l) 0 l) {kinds : Trie (List Law)} (cases' : casesIn width l kinds = true)
    (h : Each (fun p a => passesIn width a.model p (shownTo l a) kinds = true) 0 l) :
    (∀ k laws, kinds.get k = some laws → ∀ a ∈ laws, a.told (together (partOf l)) (some k)) ∧ ∀ a ∈ ([] : List Law), a.told (together (partOf l)) none := by
  refine ⟨fun k laws g a ha => ?_, fun a h => absurd h List.not_mem_nil⟩
  have fit : kinds.all (fun k l => andb (Nat.ble 1 k) (l.all Law.fit)) 1 0 = true := Trie.all_mono (p := caseEach width l) (fun k l h => by
    have ⟨h1, h2⟩ := (andb_iff _ _).1 h
    exact (andb_iff _ _).2 ⟨h1, List.all_eq_true.2 fun a ha => ((andb_iff _ _).1 (List.all_eq_true.1 h2 a ha)).1⟩) kinds 1 0 cases'
  refine ⟨pieces_told fine fit h g a ha, fun some' => ?_⟩
  have ⟨f, c⟩ := (andb_iff _ _).1 (List.all_eq_true.1 ((andb_iff _ _).1 (Trie.all_at cases' g)).2 a ha)
  cases e : a.case with
  | none => rw [e] at some'; cases some'
  | some x => rw [e] at c; exact case_at fine (law_fit f) c
noncomputable def tallied (width : Nat) (l : List Piece) (k n : Nat) (c s : Cond) (case : Option Nat) (most : List Nat) : Bool :=
  andb (andb s.fit c.fit) (andb (Nat.ble 1 k) (andb (Nat.ble ((List.finRange l.length).map fun (p : Fin l.length) => most.getD p.1 0).sum n) (Option.rec true (caseAt width l k s) case)))
/-- A law that says that there are at most so many, counted by each part of its own. -/
theorem pieces_most {l : List Piece} (fine : Each (Piece.Fine width l) 0 l) {k n r : Nat} {u : Bool} {c s : Cond} {case : Option Nat} (most : List Nat)
    (h : tallied width l k n c s case most = true)
    (each : Each (fun p a => countsIn width a.model p (readable width a.model p (shownTo l a)) k r u c (most.getD p 0) = true) 0 l) :
    (Law.mk s (.most n (.line r) u c) case).told (together (partOf l)) (some k) := by
  simp only [tallied, andb_iff, Nat.ble_eq] at h
  obtain ⟨⟨f, g⟩, one, few, c'⟩ := h
  refine ⟨fun x e _ => pieces_count fine g one most few each x e, fun some' => ?_⟩
  cases case with
  | none => cases some'
  | some x => exact case_at fine f c'
noncomputable def fitEnds (ends : Trie (Cond × Cond)) : Bool := ends.all (fun _ e => andb e.1.fit e.2.fit) 1 0
theorem pieces_typed {l : List Piece} (fine : Each (Piece.Fine width l) 0 l) {ends : Trie (Cond × Cond)} (fit : fitEnds ends = true)
    (h : Each (fun p a => typedIn width a.model p (readable width a.model p (shownTo l a)) ends = true) 0 l) (r x y : Nat) (line : (together (partOf l)).line r x y) :
    ∃ a b, ends.get r = some (a, b) ∧ a.holds (together (partOf l)) [] x ∧ b.holds (together (partOf l)) [] y :=
  ends_together (fun p => (fine.of' p).formed) (fun p => (l.get p).lent) (fun p => (l.get p).shown) (fun p => (fine.of' p).shows)
    (fun p => within l.length (l.get p).of) (fun p => (fine.of' p).borrows) (fun p => (fine.of' p).lends) fit (fun p => h.of' p) r x y line
/-- What one part tells of a thing of its own holds of all together. -/
noncomputable def caseHere (width : Nat) (l : List Piece) (c : Cond) (x : Nat) : Bool :=
  Option.rec false (fun a => andb (a.model.there x) (c.sure a.model (readable width a.model (partIn width x) (shownTo l a)) true [] x)) l[partIn width x]?
theorem here_told {l : List Piece} (fine : Each (Piece.Fine width l) 0 l) {x : Nat} {c : Cond} (fit : c.fit = true) (h : caseHere width l c x = true) : c.holds (together (partOf l)) [] x := by
  unfold caseHere at h
  cases e : l[partIn width x]? with
  | none => rw [e] at h; cases h
  | some a =>
    rw [e] at h
    have ⟨h1, h3⟩ := (andb_iff _ _).1 h
    obtain ⟨o, e⟩ := List.getElem?_eq_some_iff.1 e
    subst e
    let p : Fin l.length := ⟨_, o⟩
    exact (sure_together (part := partOf l) (fun p => (fine.of' p).formed) (see := fun p => readable width (partOf l p) p (shownTo l (l.get p)))
      (fun _ _ _ h => readable_whole (fun p => (fine.of' p).formed) (fun p => (l.get p).lent) (fun p => (l.get p).shown) (fun p => (fine.of' p).shows)
        (fun p => within l.length (l.get p).of) (fun p => (fine.of' p).borrows) (fun p => (fine.of' p).lends) h) p c fit [] x (there_known h1)).1 h3
/-- Are these the same bytes, of the same things? -/
noncomputable def sameAs (a : List (Prod Nat Nat)) : List (Prod Nat Nat) → Bool :=
  List.rec (motive := fun _ => List (Prod Nat Nat) → Bool) (fun b => List.rec true (fun _ _ _ => false) b)
    (fun v _ rest b => List.rec false (fun w b _ => andb (Nat.beq v.1 w.1) (andb (Nat.beq v.2 w.2) (rest b))) b) a
theorem same_as : ∀ {a b : List (Prod Nat Nat)}, sameAs a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | (x, v) :: a, (y, w) :: b, h => by
    have ⟨h1, h⟩ := (andb_iff _ _).1 h
    have ⟨h2, h⟩ := (andb_iff _ _).1 h
    have h : sameAs a b = true := h
    have h1 : x = y := Nat.eq_of_beq_eq_true h1
    have h2 : v = w := Nat.eq_of_beq_eq_true h2
    rw [h1, h2, same_as h]
/-- Do the parts follow each other, and are their bytes these? -/
noncomputable def inOrder (l : List Piece) (bytes : List (Prod Nat Nat)) : Bool := andb (chained 0 l) (sameAs (l.flatMap (·.bytes)) bytes)
/-- What the file falls under, and its bytes. -/
theorem pieces_file {l : List Piece} (fine : Each (Piece.Fine width l) 0 l) {c : ByteLayout} {file : Nat} {says : Cond} {bytes : List (Prod Nat Nat)}
    (says' : andb says.fit (caseHere width l says file) = true) (chain : inOrder l bytes = true)
    (h : Each (fun p a => bytesIn width a.model p (readable width a.model p (shownTo l a)) c file a.bytes a.start = true) 0 l) :
    says.holds (together (partOf l)) [] file ∧ c.told (together (partOf l)) file (bytes.map (·.2)) := by
  have ⟨c1, c2⟩ := (andb_iff _ _).1 chain
  have ⟨f, g⟩ := (andb_iff _ _).1 says'
  exact ⟨here_told fine f g, same_as c2 ▸ pieces_bytes fine c1 h⟩
theorem together_num {P : Type} (part : P → Model) (n : Nat) : (together part).kind ((together part).num n) = none := by
  classical exact ite_eq_left ((number_iff _).2 (by change (2 * n + 1) % 2 = 1; omega))

end Cscl.Decide
