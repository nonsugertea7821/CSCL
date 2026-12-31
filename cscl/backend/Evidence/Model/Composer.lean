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

/-- What has to be there in whole, for `x` to fall under it in all of the parts if it does in this one (`up`), or in this one if it does in all of them. That there
are so many is told by these alone; that there are no more, by all that there are. -/
def Cond.needs (m : Model) (see : Nat → Nat → Prop) : Cond → Bool → List Nat → Nat → Prop
  | .top, _, _, _ | .kind _, _, _, _ => True
  | .both a b, up, o, x => a.needs m see up o x ∧ b.needs m see up o x
  | .least _ r u c, up, o, x => (up = false → r.whole see u x) ∧ ∀ y ∈ (m.ends r u x).list, c.needs m see up (x :: o) y
  | .most _ r u c, up, o, x => (up = true → r.whole see u x) ∧ ∀ y ∈ (m.ends r u x).list, c.needs m see (choose up false true) (x :: o) y
  | .beside few _ r u s v k c, up, o, x => ∀ z, (x :: o)[k]? = some z → (up = few → s.whole see (choose v false true) z) ∧
      ∀ y ∈ (m.ends s (choose v false true) z).list, (up = few → r.settled see u x y) ∧ c.needs m see (choose few (choose up false true) up) (x :: o) y
  | .tie yes r u k, up, o, x => up = yes ∨ ∀ y, (x :: o)[k]? = some y → r.settled see u x y
  | .lit yes r u n, up, _, x => up = yes ∨ r.settled see u x (2 * n + 1)

attribute [local instance] Classical.propDecidable
/-- The parts together: there is a line where one of them has it. It is only spoken of, never run. -/
noncomputable def together {P : Type} (part : P → Model) : World where
  U := Nat
  kind x := if number x = true then none else if ∃ p, (part p).known x then some (kindIn x) else some 0
  num n := 2 * n + 1
  line r x y := ∃ p, y ∈ ((part p).near x (way r false)).list

theorem kind_joined {P : Type} (part : P → Model) (x : Nat) :
    (together part).kind x = if number x = true then none else if ∃ p, (part p).known x then some (kindIn x) else some 0 := rfl

section
variable {P : Type} {part : P → Model} (s : ∀ p, (part p).wellFormed = true)
  {see : P → Nat → Nat → Prop} (all : ∀ p x k, see p x k → ∀ q, ∀ y ∈ ((part q).near x k).list, y ∈ ((part p).near x k).list)
include s all

omit s all in
theorem holds_up (p : P) (r : Rel) (u : Bool) (x y : Nat) (h : (part p).world.holds r u x y) : (together part).holds r u x y := by
  cases r with
  | next | below => exact h
  | line r => cases u <;> exact ⟨p, h⟩
theorem holds_down (p : P) (r : Rel) (u : Bool) (x y : Nat) (h : r.whole (see p) u x) (g : (together part).holds r u x y) : (part p).world.holds r u x y := by
  cases r with
  | next | below => exact g
  | line r => cases u with
    | false => obtain ⟨q, g⟩ := g; exact all p x _ h q y g
    | true => obtain ⟨q, g⟩ := g; exact (back (s p) r x y).1 (all p x _ h q y ((back (s q) r x y).2 g))
omit s all in
theorem turned (W : World) (r : Rel) (u : Bool) (a b : W.U) : W.holds r u a b ↔ W.holds r (choose u false true) b a := by cases u <;> exact Iff.rfl
theorem settled_down (p : P) (r : Rel) (u : Bool) (x y : Nat) (h : r.settled (see p) u x y) (g : (together part).holds r u x y) : (part p).world.holds r u x y := by
  rcases h with h | h
  · exact holds_down s all p r u x y h g
  · exact (turned (part p).world r u x y).2 (holds_down s all p r _ y x h ((turned (together part) r u x y).1 g))

omit s all in
theorem kind_together (p : P) (x : Nat) (w : (part p).known x) : (part p).world.kind x = (together part).kind x := by
  change (if number x = true then none else if (part p).known x then some (kindIn x) else some 0) =
    (if number x = true then none else if ∃ p, (part p).known x then some (kindIn x) else some 0)
  rw [ite_eq_left (c := (part p).known x) w, ite_eq_left (c := ∃ p, (part p).known x) ⟨p, w⟩]

omit s all in
theorem list_more {A : Type} {n : Nat} {a b : A → Prop} (h : ∀ y, a y → b y) :
    (∃ l : List A, l.length = n ∧ l.Nodup ∧ ∀ y ∈ l, a y) → ∃ l : List A, l.length = n ∧ l.Nodup ∧ ∀ y ∈ l, b y :=
  fun ⟨l, e, d, g⟩ => ⟨l, e, d, fun y hy => h y (g y hy)⟩

theorem cond_together (p : P) : ∀ (c : Cond), c.fit = true → ∀ (o : List Nat) (x : Nat), (part p).known x →
    (c.needs (part p) (see p) true o x → c.holds (part p).world o x → c.holds (together part) o x) ∧
    (c.needs (part p) (see p) false o x → c.holds (together part) o x → c.holds (part p).world o x)
  | .top, _, _, _, _ => ⟨fun _ h => h, fun _ h => h⟩
  | .kind k, _, _, x, w => by
    change (_ → (part p).world.kind x = k → (together part).kind x = k) ∧ (_ → (together part).kind x = k → (part p).world.kind x = k)
    rw [kind_together p x w]
    exact ⟨fun _ h => h, fun _ h => h⟩
  | .both a b, f, o, x, w => by
    simp only [Cond.fit, Bool.and_eq_true] at f
    have a := cond_together p a f.1 o x w
    have b := cond_together p b f.2 o x w
    exact ⟨fun h g => ⟨a.1 h.1 g.1, b.1 h.2 g.2⟩, fun h g => ⟨a.2 h.1 g.1, b.2 h.2 g.2⟩⟩
  | .least n r u c, f, o, x, w => by
    simp only [Cond.fit, Bool.and_eq_true] at f
    have c' (y : Nat) (g : (part p).world.holds r u x y) := cond_together p c f.2 (x :: o) y (ends_known (s p) r u x y g)
    have there (y : Nat) (g : (part p).world.holds r u x y) := (ends_iff (s p) r f.1 u x y).2 g
    refine ⟨fun h => list_more fun y g => ⟨holds_up p r u x y g.1, (c' y g.1).1 (h.2 y (there y g.1)) g.2⟩, fun h => list_more fun y g => ?_⟩
    have g' := holds_down s all p r u x y (h.1 rfl) g.1
    exact ⟨g', (c' y g').2 (h.2 y (there y g')) g.2⟩
  | .most n r u c, f, o, x, w => by
    simp only [Cond.fit, Bool.and_eq_true] at f
    have c' (y : Nat) (g : (part p).world.holds r u x y) := cond_together p c f.2 (x :: o) y (ends_known (s p) r u x y g)
    have there (y : Nat) (g : (part p).world.holds r u x y) := (ends_iff (s p) r f.1 u x y).2 g
    refine ⟨fun h => mt (list_more fun y g => ?_), fun h => mt (list_more fun y g => ⟨holds_up p r u x y g.1, (c' y g.1).1 (h.2 y (there y g.1)) g.2⟩)⟩
    have g' := holds_down s all p r u x y (h.1 rfl) g.1
    exact ⟨g', (c' y g').2 (h.2 y (there y g')) g.2⟩
  | .beside few n r u q v k c, f, o, x, w => by
    simp only [Cond.fit, Bool.and_eq_true] at f
    have c' (y : Nat) (g : (part p).world.holds r u x y) := cond_together p c f.2 (x :: o) y (ends_known (s p) r u x y g)
    have there (y z : Nat) (g : (part p).world.holds q v y z) := (ends_iff (s p) q f.1 _ z y).2 ((turned (part p).world q v y z).1 g)
    have up (n : Nat) (h : ∀ z, (x :: o)[k]? = some z → ∀ y ∈ ((part p).ends q (choose v false true) z).list, c.needs (part p) (see p) true (x :: o) y) :=
      list_more (n := n) (a := fun y : Nat => (∃ z, (x :: o)[k]? = some z ∧ (part p).world.holds q v y z) ∧ (part p).world.holds r u x y ∧ c.holds (part p).world (x :: o) y)
        (b := fun y : Nat => (∃ z, (x :: o)[k]? = some z ∧ (together part).holds q v y z) ∧ (together part).holds r u x y ∧ c.holds (together part) (x :: o) y)
        fun y ⟨⟨z, e, a⟩, b, d⟩ => ⟨⟨z, e, holds_up p q v y z a⟩, holds_up p r u x y b, (c' y b).1 (h z e y (there y z a)) d⟩
    have down (n : Nat) (h : ∀ z, (x :: o)[k]? = some z → q.whole (see p) (choose v false true) z ∧
        ∀ y ∈ ((part p).ends q (choose v false true) z).list, r.settled (see p) u x y ∧ c.needs (part p) (see p) false (x :: o) y) :=
      list_more (n := n) (a := fun y : Nat => (∃ z, (x :: o)[k]? = some z ∧ (together part).holds q v y z) ∧ (together part).holds r u x y ∧ c.holds (together part) (x :: o) y)
        (b := fun y : Nat => (∃ z, (x :: o)[k]? = some z ∧ (part p).world.holds q v y z) ∧ (part p).world.holds r u x y ∧ c.holds (part p).world (x :: o) y)
        fun y ⟨⟨z, e, a⟩, b, d⟩ =>
          have a' := (turned (part p).world q v y z).2 (holds_down s all p q _ z y (h z e).1 ((turned (together part) q v y z).1 a))
          have h := (h z e).2 y (there y z a')
          have b' := settled_down s all p r u x y h.1 b
          ⟨⟨z, e, a'⟩, b', (c' y b').2 h.2 d⟩
    cases few with
    | false => exact ⟨fun h => up n fun z e y hy => ((h z e).2 y hy).2, fun h => down n fun z e => ⟨(h z e).1 rfl, fun y hy => ⟨((h z e).2 y hy).1 rfl, ((h z e).2 y hy).2⟩⟩⟩
    | true => exact ⟨fun h => mt (down (n + 1) fun z e => ⟨(h z e).1 rfl, fun y hy => ⟨((h z e).2 y hy).1 rfl, ((h z e).2 y hy).2⟩⟩), fun h => mt (up (n + 1) fun z e y hy => ((h z e).2 y hy).2)⟩
  | .tie yes r u k, _, o, x, _ => by
    constructor
    · intro h ⟨y, e, g⟩
      refine ⟨y, e, ?_⟩
      cases yes with
      | true => exact iff_of_true (holds_up p r u x y (g.2 rfl)) rfl
      | false => exact iff_of_false (fun a => absurd (g.1 (settled_down s all p r u x y ((h.resolve_left (by decide)) y e) a)) (by decide)) (by decide)
    · intro h ⟨y, e, g⟩
      refine ⟨y, e, ?_⟩
      cases yes with
      | true => exact iff_of_true (settled_down s all p r u x y ((h.resolve_left (by decide)) y e) (g.2 rfl)) rfl
      | false => exact iff_of_false (fun a => absurd (g.1 (holds_up p r u x y a)) (by decide)) (by decide)
  | .lit yes r u n, _, _, x, _ => by
    constructor
    · intro h g
      cases yes with
      | true => exact iff_of_true (holds_up p r u x _ (g.2 rfl)) rfl
      | false => exact iff_of_false (fun a => absurd (g.1 (settled_down s all p r u x _ (h.resolve_left (by decide)) a)) (by decide)) (by decide)
    · intro h g
      cases yes with
      | true => exact iff_of_true (settled_down s all p r u x _ (h.resolve_left (by decide)) (g.2 rfl)) rfl
      | false => exact iff_of_false (fun a => absurd (g.1 (holds_up p r u x _ a)) (by decide)) (by decide)

/-- A law holds of all the parts together, if each thing that falls under it is looked at in one of them, where all that is read for it is as in all of them. -/
theorem law_together (l : Law) (fit : l.fit = true) (kind : Option Nat)
    (each : ∀ x, (together part).kind x = kind → l.subject.holds (together part) [] x → ∃ p, (part p).known x ∧ l.subject.needs (part p) (see p) false [] x ∧
      (l.subject.check (part p) [] x = true → l.says.needs (part p) (see p) true [] x ∧ l.says.check (part p) [] x = true)) :
    ∀ x, (together part).kind x = kind → l.subject.holds (together part) [] x → l.says.holds (together part) [] x := by
  simp only [Law.fit, Bool.and_eq_true] at fit
  intro x k h
  obtain ⟨p, w, a, b⟩ := each x k h
  obtain ⟨c, d⟩ := b ((check_iff (s p) _ fit.1 [] x w).2 ((cond_together s all p _ fit.1 [] x w).2 a h))
  exact (cond_together s all p _ fit.2 [] x w).1 c ((check_iff (s p) _ fit.2 [] x w).1 d)

end

noncomputable section
def Rel.wholly (see : Nat → Nat → Bool) (r : Rel) (u : Bool) (x : Nat) : Bool := Rel.rec (fun r => see x (way r u)) true true r
def Rel.settles (see : Nat → Nat → Bool) (r : Rel) (u : Bool) (x y : Nat) : Bool := choose (r.wholly see u x) true (r.wholly see (choose u false true) y)
/-- `Cond.needs`, as the kernel runs it. -/
def Cond.meets (m : Model) (see : Nat → Nat → Bool) (c : Cond) : Bool → List Nat → Nat → Bool :=
  Cond.rec (motive := fun _ => Bool → List Nat → Nat → Bool)
    (fun _ _ _ => true)
    (fun _ _ _ _ => true)
    (fun _ _ a b up o x => andb (a up o x) (b up o x))
    (fun _ r u _ c up o x => andb (choose up true (r.wholly see u x)) ((m.ends r u x).all (c up (x :: o))))
    (fun _ r u _ c up o x => andb (choose up (r.wholly see u x) true) ((m.ends r u x).all (c (choose up false true) (x :: o))))
    (fun few _ r u s v k _ c up o x => Option.rec true (fun z => andb (choose (same up few) (s.wholly see (choose v false true) z) true)
      ((m.ends s (choose v false true) z).all fun y => andb (choose (same up few) (r.settles see u x y) true) (c (choose few (choose up false true) up) (x :: o) y))) (nth (x :: o) k))
    (fun yes r u k up o x => choose (same up yes) true (Option.rec true (fun y => r.settles see u x y) (nth (x :: o) k)))
    (fun yes r u n up _ x => choose (same up yes) true (r.settles see u x (Nat.succ (Nat.mul 2 n)))) c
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
theorem meets_needs {m : Model} {see : Nat → Nat → Bool} : ∀ (c : Cond) (up : Bool) (o : List Nat) (x : Nat), c.meets m see up o x = true → c.needs m (fun x k => see x k = true) up o x
  | .top, _, _, _, _ | .kind _, _, _, _, _ => trivial
  | .both a b, up, o, x, h => have h := (andb_iff _ _).1 h; ⟨meets_needs a up o x h.1, meets_needs b up o x h.2⟩
  | .least _ r u c, up, o, x, h => by
    have h := (andb_iff _ _).1 h
    refine ⟨fun e => ?_, fun y hy => meets_needs c up (x :: o) y ((Row.all_iff _ _).1 h.2 y hy)⟩
    rw [e] at h; exact wholly_whole h.1
  | .most _ r u c, up, o, x, h => by
    have h := (andb_iff _ _).1 h
    exact ⟨fun e => wholly_whole (chosen h.1 e), fun y hy => meets_needs c _ (x :: o) y ((Row.all_iff _ _).1 h.2 y hy)⟩
  | .beside few _ r u s v k c, up, o, x, h => by
    intro z e
    change (Option.rec true _ (nth (x :: o) k) : Bool) = true at h
    rw [nth_get, e] at h
    have h := (andb_iff _ _).1 h
    refine ⟨fun e => wholly_whole (chosen h.1 ((same_eq _ _).2 e)), fun y hy => ?_⟩
    have h := (andb_iff _ _).1 ((Row.all_iff _ _).1 h.2 y hy)
    exact ⟨fun e => settles_settled (chosen h.1 ((same_eq _ _).2 e)), meets_needs c _ (x :: o) y h.2⟩
  | .tie yes r u k, up, o, x, h => by
    change choose (same up yes) true (Option.rec true (fun y => r.settles see u x y) (nth (x :: o) k)) = true at h
    cases e : same up yes with
    | true => exact .inl ((same_eq _ _).1 e)
    | false =>
      refine .inr fun y g => ?_
      rw [e, nth_get, g] at h
      exact settles_settled h
  | .lit yes r u n, up, o, x, h => by
    change choose (same up yes) true (r.settles see u x (2 * n + 1)) = true at h
    cases e : same up yes with
    | true => exact .inl ((same_eq _ _).1 e)
    | false => rw [e] at h; exact .inr (settles_settled h)

/-- So many things can be in one part: the number of a thing tells its part, above the digits that tell it from the others there. -/
def partSize : Nat := 1099511627776
noncomputable section
/-- A thing has one part of its own; a number has none. -/
def owns (p x : Nat) : Bool := choose (number x) false (Nat.beq (Nat.div x partSize) p)
/-- Is each line of one node in the other model too, and the thing itself? -/
def covers (m : Model) (c : Nat) (out : List (Prod Nat Row)) : Bool :=
  andb (m.there c) (List.rec true (fun w _ rest => andb (Prod.rec (fun k t => t.all fun y => (m.near c k).has y) w) rest) out)
/-- What a part tells of a thing of another part, that part lends. -/
def borrows (m : Model) (p : Nat) (lent : List Model) : Bool :=
  m.all (fun _ v => Node.rec (fun c out => choose (number c) true (choose (owns p c) true (List.rec false (fun l _ rest => choose (covers l c out) true rest) lent))) v) 1 0
/-- What a part lends is its own, and it tells the same. -/
def lends (m : Model) (p : Nat) (lent : Model) : Bool :=
  lent.all (fun _ v => Node.rec (fun c out => andb (owns p c) (covers m c out)) v) 1 0
/-- The way out of a thing, where it is written down: that it is and leads nowhere is not the same as that it is not told. -/
def Model.written (m : Model) (x k : Nat) : Option Row :=
  Option.rec none (fun v => Node.rec (fun c out => choose (Nat.beq c x) (List.rec none (fun w _ rest => Prod.rec (fun a t => choose (Nat.beq a k) (some t) rest) w) out) none) v) (m.get (place x))
/-- What a part shows is its own, and there are no more lines there than it shows. -/
def shows (m : Model) (p : Nat) (shown : Model) : Bool :=
  shown.all (fun _ v => Node.rec (fun c out => andb (owns p c) (List.rec true (fun w _ rest => andb (Prod.rec (fun k t => (m.near c k).all fun y => t.has y) w) rest) out)) v) 1 0
/-- What may be read in a part: what is its own, and what another shows, if all of that is there. -/
def readable (m : Model) (p : Nat) (shown : List Model) (x k : Nat) : Bool :=
  choose (owns p x) true (List.rec false (fun l _ rest => choose (Option.rec false (fun t => t.all fun y => (m.near x k).has y) (l.written x k)) true rest) shown)
end
theorem owns_one {p q x : Nat} (h : owns p x = true) (g : owns q x = true) : p = q := by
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
theorem shown_whole {m shown : Model} {p x k : Nat} {t : Row} (h : shows m p shown = true) (w : shown.written x k = some t) :
    owns p x = true ∧ ∀ y ∈ (m.near x k).list, t.has y = true := by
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
theorem near_covered {m n : Model} {x k y : Nat} {v : Node} (g : m.get (place x) = some v) (e : v.code = x) (s : n.wellFormed = true)
    (h : covers n v.code v.out = true) (hy : y ∈ (m.near x k).list) : y ∈ (n.near x k).list := by
  obtain ⟨v', g', _, l⟩ := mem_known hy
  rw [g] at g'; cases g'
  rw [l] at hy
  rcases look_mem v.out k with n' | n'
  · rw [n'] at hy; exact absurd hy List.not_mem_nil
  · have := (covers_told h).2 _ n' y hy
    rw [e] at this
    exact ((near_ordered s x k).2 y).1 this

variable {many : Nat} {part : Fin many → Model} (s : ∀ p, (part p).wellFormed = true) (lent : Fin many → Model) (sl : ∀ p, (lent p).wellFormed = true)
  (shown : Fin many → Model) (hs : ∀ p, shows (part p) p (shown p) = true)
  (of : Fin many → List (Fin many)) (hb : ∀ p, borrows (part p) p ((of p).map lent) = true) (hl : ∀ p, lends (part p) p (lent p) = true)
include s sl hb hl

/-- What any part tells of a thing, the one that owns it tells too; and there is one. -/
theorem owner_tells {q : Fin many} {x : Nat} (odd : number x = false) (w : (part q).known x) : ∃ p : Fin many, owns p x = true ∧
    (part p).known x ∧ ∀ k, ∀ y ∈ ((part q).near x k).list, y ∈ ((part p).near x k).list := by
  rcases w with w | ⟨v, g, e⟩
  · rw [odd] at w; cases w
  have b := Trie.all_at (hb q) g
  obtain ⟨c, out⟩ := v
  simp only at e; subst e
  simp only [odd, choose] at b
  cases o : owns q c with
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
    exact ⟨r, l.1, there_known (covers_told l.2).1, fun k y hy => near_covered g' rfl (s r) l.2 (near_covered g rfl (sl r) h hy)⟩

noncomputable section
/-- Does each law hold of `x`, by what may be read? -/
def ruleIn (m : Model) (see : Nat → Nat → Bool) (x : Nat) (l : List Law) : Bool :=
  List.rec true (fun a _ rest => Law.rec (fun s t _ => andb (s.meets m see false [] x) (choose (s.check m [] x) (andb (t.meets m see true [] x) (andb (t.check m [] x) rest)) rest)) a) l
/-- Each thing of the part itself by the laws of its kind: the others are run where they are at home. -/
def passesIn (m : Model) (p : Nat) (shown : List Model) (kinds : Trie (List Law)) : Bool :=
  m.all (fun _ v => Node.rec (fun x _ => choose (owns p x) (Option.rec true (ruleIn m (readable m p shown) x) (kinds.get (kindIn x))) true) v) 1 0
end
omit s sl hb hl in
theorem rule_in {m : Model} {see : Nat → Nat → Bool} {x : Nat} : ∀ {l : List Law}, ruleIn m see x l = true → ∀ a ∈ l,
    a.subject.meets m see false [] x = true ∧ (a.subject.check m [] x = true → a.says.meets m see true [] x = true ∧ a.says.check m [] x = true)
  | [], _, a, h => absurd h List.not_mem_nil
  | ⟨b, c, d⟩ :: l, r, a, h => by
    have r := (andb_iff _ _).1 r
    rcases List.mem_cons.1 h with rfl | h
    · refine ⟨r.1, fun k => ?_⟩
      have r := r.2
      simp only at k
      rw [k] at r
      have r := (andb_iff _ _).1 r
      exact ⟨r.1, ((andb_iff _ _).1 r.2).1⟩
    · refine rule_in ?_ a h
      have r := r.2
      cases e : b.check m [] x with
      | true => rw [e] at r; exact ((andb_iff _ _).1 ((andb_iff _ _).1 r).2).2
      | false => rw [e] at r; exact r

include hs in
theorem readable_whole {p : Fin many} {x k : Nat} (h : readable (part p) p ((of p).map shown) x k = true) (q : Fin many) (y : Nat)
    (hy : y ∈ ((part q).near x k).list) : y ∈ ((part p).near x k).list := by
  obtain ⟨v, g, e, _⟩ := mem_known hy
  have odd : number x = false → ∃ r : Fin many, owns r x = true ∧ y ∈ ((part r).near x k).list := fun odd =>
    have ⟨r, o, _, t⟩ := owner_tells s lent sl of hb hl odd (.inr ⟨v, g, e⟩); ⟨r, o, t k y hy⟩
  have plain {r : Nat} (o : owns r x = true) : number x = false := by cases e : number x with | false => rfl | true => unfold owns at o; rw [e] at o; cases o
  unfold readable at h
  cases o : owns p x with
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
    (h : ∀ p : Fin many, passesIn (part p) p ((of p).map shown) kinds = true) {k : Nat} {l : List Law} (g : kinds.get k = some l) (a : Law) (ha : a ∈ l) :
    ∀ x, (together part).kind x = some k → a.subject.holds (together part) [] x → a.says.holds (together part) [] x := by
  have fk := (andb_iff _ _).1 (Trie.all_at fit g)
  refine law_together s (see := fun p x k => readable (part p) p ((of p).map shown) x k = true) (fun _ _ _ h => readable_whole s lent sl shown hs of hb hl h) a (List.all_eq_true.1 fk.2 a ha) (some k) fun x e _ => ?_
  replace e := (kind_joined part x).symm.trans e
  split at e
  · cases e
  next odd =>
  have odd : number x = false := by cases o : number x with | false => rfl | true => exact absurd o odd
  split at e
  · next w =>
    obtain ⟨q, w⟩ := w
    obtain ⟨p, o, w, _⟩ := owner_tells s lent sl of hb hl odd w
    rcases w with w | ⟨v, gx, c⟩
    · rw [odd] at w; cases w
    have r := Trie.all_at (h p) gx
    obtain ⟨y, out⟩ := v
    simp only at c; subst c
    simp only [Option.some.injEq] at e
    simp only [o, e, g, choose] at r
    have r := rule_in r a ha
    exact ⟨p, .inr ⟨_, gx, rfl⟩, meets_needs _ _ _ _ r.1, fun k => ⟨meets_needs _ _ _ _ (r.2 k).1, (r.2 k).2⟩⟩
  · simp only [Option.some.injEq] at e
    have := (Nat.ble_eq).mp fk.1
    omega

include hs in
/-- That there is one is told by the part in which it is. -/
theorem case_told {p : Fin many} {k x : Nat} {c : Cond} (fit : c.fit = true) (there : (part p).there x = true) (kind : Model.ofKind k x = true)
    (h : c.meets (part p) (readable (part p) p ((of p).map shown)) true [] x = true) (g : c.check (part p) [] x = true) :
    ∃ x, (together part).kind x = some k ∧ c.holds (together part) [] x := by
  have w := there_known there
  have odd : number x = false := by cases e : number x with | false => rfl | true => unfold Model.ofKind at kind; rw [e] at kind; cases kind
  unfold Model.ofKind at kind
  rw [odd] at kind
  refine ⟨x, ?_, (cond_together s (see := fun p x k => readable (part p) p ((of p).map shown) x k = true) (fun _ _ _ h => readable_whole s lent sl shown hs of hb hl h)
    p c fit [] x w).1 (meets_needs _ _ _ _ h) ((check_iff (s p) c fit [] x w).1 g)⟩
  rw [← kind_together p x w, kind_known w odd, Nat.eq_of_beq_eq_true kind]

noncomputable section
/-- Where many parts have a line each to one thing, each part counts its own: that there are at most so many of them. -/
def countsIn (m : Model) (p : Nat) (see : Nat → Nat → Bool) (k : Nat) (r : Nat) (u : Bool) (c : Cond) (most : Nat) : Bool :=
  m.all (fun _ v => Node.rec (fun x _ => choose (Model.ofKind k x) (andb
    ((m.near x (way r u)).all fun y => choose (number y) false (choose (owns p y) (c.meets m see false [x] y) true))
    (Nat.ble ((m.near x (way r u)).count fun y => andb (owns p y) (c.check m [x] y)) most)) true) v) 1 0
end
omit s sl hb hl in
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
omit s sl hb hl in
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
    (h : ∀ p, countsIn (part p) p (readable (part p) p ((of p).map shown)) k r u c (most p) = true) :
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
  have whole := fun p x k (h : readable (part p) p ((of p).map shown) x k = true) => readable_whole s lent sl shown hs of hb hl h
  have ofKind : Model.ofKind k x = true := by unfold Model.ofKind; rw [odd, kind]; exact Nat.beq_refl k
  -- What a part has at `x`, it has counted.
  have counted (p : Fin many) (y : Nat) (hy : y ∈ ((part p).near x (way r u)).list) : number y = false ∧ (owns p y = true → c.meets (part p) (readable (part p) p ((of p).map shown)) false [x] y = true) ∧
      ((part p).near x (way r u)).count (fun y => andb (owns p y) (c.check (part p) [x] y)) ≤ most p := by
    obtain ⟨v, g, e, _⟩ := mem_known hy
    have a := Trie.all_at (h p) g
    obtain ⟨d, out⟩ := v
    simp only at e; subst e
    simp only [ofKind, choose, andb_iff, Nat.ble_eq] at a
    have b := (Row.all_iff _ _).1 a.1 y hy
    cases o : number y with
    | true => rw [o] at b; cases b
    | false => rw [o] at b; exact ⟨rfl, fun o' => by rw [o'] at b; exact b, a.2⟩
  -- Each of them is in the part that owns it, and counted there.
  have home (y : Nat) (hy : y ∈ l) : ∃ p : Fin many, owns p y = true ∧ y ∈ ((part p).near x (way r u)).list ∧ c.check (part p) [x] y = true := by
    obtain ⟨line, holds⟩ := all y hy
    have : ∃ q, y ∈ ((part q).near x (way r u)).list := by
      cases u with
      | false => exact line
      | true => obtain ⟨q, g⟩ := line; exact ⟨q, (back (s q) r x y).2 g⟩
    obtain ⟨q, g⟩ := this
    have plain := (counted q y g).1
    have b := near_back (s q) g
    obtain ⟨v, gy, e, _⟩ := mem_known b
    obtain ⟨p, o, w, t⟩ := owner_tells s lent sl of hb hl plain (.inr ⟨v, gy, e⟩)
    have there : y ∈ ((part p).near x (way r u)).list := by
      have b := near_back (s p) (t _ x b)
      have : turn (turn (way r u)) = way r u := by
        cases u with
        | false => change turn (turn (2 * r)) = 2 * r; rw [turn_even, turn_odd]
        | true => change turn (turn (2 * r + 1)) = 2 * r + 1; rw [turn_odd, turn_even]
      rwa [this] at b
    exact ⟨p, o, there, (check_iff (s p) c fit [x] y w).2 ((cond_together s whole p c fit [x] y w).2 (meets_needs _ _ _ _ ((counted p y there).2.1 o)) holds)⟩
  have total := shared_out (fun (p : Fin many) y => owns p y) (List.finRange many) l fun y hy => have ⟨p, o, _⟩ := home y hy; ⟨p, List.mem_finRange p, o⟩
  have each := (sum_more (fun p : Fin many => (l.filter fun y => owns p y).length) most (List.finRange many) fun p _ => by
    change (l.filter fun y => owns p y).length ≤ most p
    cases e : l.filter fun y => owns p y with
    | nil => exact Nat.zero_le _
    | cons y t =>
      rw [← e]
      have here (y : Nat) (hy : y ∈ l.filter fun y => owns p y) : y ∈ ((part p).near x (way r u)).list ∧ c.check (part p) [x] y = true := by
        obtain ⟨a, b⟩ := List.mem_filter.1 hy
        obtain ⟨q, o, g⟩ := home y a
        cases Fin.ext (owns_one b o); exact g
      have first := here y (by rw [e]; exact List.mem_cons_self)
      refine Nat.le_trans ?_ (counted p y first.1).2.2
      rw [Row.count_filter]
      exact short _ _ (once.filter _) fun y hy => List.mem_filter.2 ⟨(here y hy).1, (andb_iff _ _).2 ⟨(List.mem_filter.1 hy).2, (here y hy).2⟩⟩).1
  replace size : @List.length Nat l = n + 1 := size
  rw [size] at total
  omega

/-- Does it only ask that there is something? Then what one part tells of it is enough. -/
def Cond.positive : Cond → Bool
  | .top | .kind _ | .tie true .. | .lit true .. => true
  | .both a b => a.positive && b.positive
  | .least _ _ _ c | .beside false _ _ _ _ _ _ c => c.positive
  | _ => false
omit s sl hb hl in
theorem positive_needs {m : Model} {see : Nat → Nat → Prop} : ∀ (c : Cond), c.positive = true → ∀ (o : List Nat) (x : Nat), c.needs m see true o x
  | .top, _, _, _ | .kind _, _, _, _ => trivial
  | .tie true .., _, _, _ | .lit true .., _, _, _ => .inl rfl
  | .both a b, h, o, x => by simp only [Cond.positive, Bool.and_eq_true] at h; exact ⟨positive_needs a h.1 o x, positive_needs b h.2 o x⟩
  | .least _ _ _ c, h, o, x => ⟨fun e => (nomatch e), fun y _ => positive_needs c h (x :: o) y⟩
  | .beside false _ _ _ _ _ _ c, h, o, x => fun _ _ => ⟨fun e => (nomatch e), fun y _ => ⟨fun e => (nomatch e), positive_needs c h (x :: o) y⟩⟩
  | .most .., h, _, _ | .beside true .., h, _, _ | .tie false .., h, _, _ | .lit false .., h, _, _ => nomatch h

include hs in
/-- What stands at the two ends of a line is told by a part that has the line. -/
theorem ends_together {ends : Trie (Cond × Cond)} (plain : ends.all (fun _ e => andb e.1.positive e.2.positive) 1 0 = true) (h : ∀ p, typed (part p) ends = true)
    (r x y : Nat) (l : (together part).line r x y) : ∃ a b, ends.get r = some (a, b) ∧ a.holds (together part) [] x ∧ b.holds (together part) [] y := by
  obtain ⟨p, l⟩ := l
  obtain ⟨a, b, g, ha, hb'⟩ := typed_told (s p) (h p) r x y l
  have fit := (andb_iff _ _).1 (Trie.all_at ((andb_iff _ _).1 (h p)).1 g)
  have plain := (andb_iff _ _).1 (Trie.all_at plain g)
  have whole := fun p x k (h : readable (part p) p ((of p).map shown) x k = true) => readable_whole s lent sl shown hs of hb hl h
  have from' : (part p).known x := by obtain ⟨v, g, e, _⟩ := mem_known l; exact .inr ⟨v, g, e⟩
  exact ⟨a, b, g, (cond_together s whole p a fit.1 [] x from').1 (positive_needs a plain.1 _ _) ha,
    (cond_together s whole p b fit.2 [] y (ends_known (s p) (.line r) false x y l)).1 (positive_needs b plain.2 _ _) hb'⟩

noncomputable section
/-- A numeral as it stands in a part, where all that leads from it may be read. -/
def Model.standsIn (m : Model) (see : Nat → Nat → Bool) (rests sets width : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun x v => andb (see x (way sets false)) (Nat.beq v (digit (m.near x (way sets false)))))
    (fun _ more x v => andb (see x (way sets false)) (andb (Nat.beq (Nat.mod v 2) (digit (m.near x (way sets false)))) ((m.near x (way rests false)).only fun y => more y (Nat.div v 2)))) width
/-- The bytes that a part owns, from the place at which they begin. -/
def ByteLayout.eachIn (c : ByteLayout) (m : Model) (p : Nat) (see : Nat → Nat → Bool) (its : Row) (l : List (Prod Nat Nat)) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun a _ rest i => Prod.rec (fun x v => andb (andb (owns p x) (its.has x))
    (andb (andb (see x (way c.at' false)) ((m.near x (way c.at' false)).only fun p => m.standsIn see c.placeRests c.placeSets 15 p i))
      (andb (andb (see x (way c.worth false)) ((m.near x (way c.worth false)).only fun p => m.standsIn see c.worthRests c.worthSets 7 p v)) (rest (Nat.succ i))))) a) l
def bytesIn (m : Model) (p : Nat) (see : Nat → Nat → Bool) (c : ByteLayout) (file : Nat) (l : List (Prod Nat Nat)) (start : Nat) : Bool :=
  andb (Nat.beq ((m.near file (way c.within true)).count fun x => owns p x) l.length)
    (andb ((m.near file (way c.within true)).all fun x => choose (number x) false true) (c.eachIn m p see (m.near file (way c.within true)) l start))
end
omit s sl hb hl in
theorem bare_of {t : Row} (h : t.list = []) : t.bare = true := by cases t with | leaf => rfl | node l v r => simp [Row.list] at h
omit s sl hb hl in
theorem only_of {p : Nat → Bool} {t : Row} {v : Nat} (h : t.list = [v]) (k : p v = true) : t.only p = true := by
  cases t with
  | leaf => simp [Row.list] at h
  | node l w r =>
    simp only [Row.list] at h
    have : l.list = [] ∧ w = v ∧ r.list = [] := by cases e : l.list <;> simp_all
    exact (andb_iff _ _).2 ⟨bare_of this.1, (andb_iff _ _).2 ⟨bare_of this.2.2, by rw [this.2.1]; exact k⟩⟩
omit s sl hb hl in
theorem sublist_flat {A P : Type} (f : P → List A) {p : P} : ∀ {ps : List P}, p ∈ ps → (f p).Sublist (ps.flatMap f)
  | q :: ps, h => by
    rw [List.flatMap_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact List.sublist_append_left _ _
    · exact (sublist_flat f h).trans (List.sublist_append_right _ _)
omit s sl hb hl in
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
omit s sl hb hl in
theorem each_in {m : Model} {p : Nat} {see : Nat → Nat → Bool} (c : ByteLayout) (its : Row) : ∀ (l : List (Nat × Nat)) (n : Nat), c.eachIn m p see its l n = true → ∀ (i x v : Nat), l[i]? = some (x, v) →
    (owns p x = true ∧ its.has x = true) ∧ (see x (way c.at' false) = true ∧ ∃ p, (m.near x (way c.at' false)).list = [p] ∧ m.standsIn see c.placeRests c.placeSets 15 p (n + i) = true) ∧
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
omit s sl hb hl in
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
    (h : ∀ p, bytesIn (part p) p (readable (part p) p ((of p).map shown)) c file (l p) (start p) = true) :
    c.told (together part) file (((List.finRange many).flatMap l).map (·.2)) := by
  have whole := fun (p : Fin many) x k (h : readable (part p) p ((of p).map shown) x k = true) => readable_whole s lent sl shown hs of hb hl h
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
      rw [next ⟨k, o⟩ p e, ih ⟨k, o⟩ rfl, List.take_succ, List.getElem?_eq_getElem (by simpa using o)]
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
    obtain ⟨p, o, _, t⟩ := owner_tells s lent sl of hb hl plain (.inr ⟨v, gy, e⟩)
    have there := (back (s p) c.within file x).2 (t _ file line)
    refine List.mem_map.2 ?_
    suffices x ∈ (l p).map (·.1) by
      obtain ⟨a, ha, e⟩ := List.mem_map.1 this
      exact ⟨a, List.mem_flatMap.2 ⟨p, List.mem_finRange p, ha⟩, e⟩
    refine Classical.byContradiction fun no => ?_
    have mine : ((l p).map (·.1)).Nodup := by
      have : ((l p).map (·.1)).Sublist (((List.finRange many).flatMap l).map (·.1)) := (sublist_flat l (List.mem_finRange p)).map _
      exact one.sublist this
    have := short (x :: (l p).map (·.1)) (((part p).near file (way c.within true)).list.filter fun x => owns p x) (List.nodup_cons.2 ⟨no, mine⟩) fun y hy => by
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

end Cscl.Decide
