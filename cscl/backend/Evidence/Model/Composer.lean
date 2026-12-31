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

theorem kind_joined {P : Type} (part : P → Model) (x : Nat) :
    (together part).kind x = if number x = true then none else if ∃ p, (part p).known x then some (kindIn x) else some 0 := rfl

section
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

end

noncomputable section
def Rel.reads (see : Nat → Nat → Bool) (r : Rel) (u : Bool) (x : Nat) : Bool := Rel.rec (fun r => see x (way r u)) true true r
/-- `Cond.readsOnly`, as the kernel runs it. -/
def Cond.reads (m : Model) (see : Nat → Nat → Bool) (c : Cond) : List Nat → Nat → Bool :=
  Cond.rec (motive := fun _ => List Nat → Nat → Bool)
    (fun _ _ => true)
    (fun _ _ _ => true)
    (fun _ _ a b o x => andb (a o x) (b o x))
    (fun _ r u _ c o x => andb (r.reads see u x) ((m.ends r u x).all (c (x :: o))))
    (fun _ r u _ c o x => andb (r.reads see u x) ((m.ends r u x).all (c (x :: o))))
    (fun _ _ r u s v k _ c o x => andb (r.reads see u x)
      (Option.rec true (fun z => andb (s.reads see (choose v false true) z) ((m.ends s (choose v false true) z).all (c (x :: o)))) (nth (x :: o) k)))
    (fun _ r u _ _ x => r.reads see u x)
    (fun _ r u _ _ x => r.reads see u x) c
end
theorem rel_reads {see : Nat → Nat → Bool} {r : Rel} {u : Bool} {x : Nat} (h : r.reads see u x = true) : r.readsOnly (fun x k => see x k = true) u x := by
  cases r with
  | line r => exact h
  | next | below => trivial
theorem cond_reads {m : Model} {see : Nat → Nat → Bool} : ∀ (c : Cond) (o : List Nat) (x : Nat), c.reads m see o x = true → c.readsOnly m (fun x k => see x k = true) o x
  | .top, _, _, _ | .kind _, _, _, _ => trivial
  | .both a b, o, x, h => have h := (andb_iff _ _).1 h; ⟨cond_reads a o x h.1, cond_reads b o x h.2⟩
  | .least _ r u c, o, x, h | .most _ r u c, o, x, h =>
    have h := (andb_iff _ _).1 h; ⟨rel_reads h.1, fun y hy => cond_reads c (x :: o) y ((Row.all_iff _ _).1 h.2 y hy)⟩
  | .beside _ _ r u s v k c, o, x, h => by
    have h := (andb_iff _ _).1 h
    refine ⟨rel_reads h.1, fun z e => ?_⟩
    have h' := h.2
    rw [nth_get, e] at h'
    have h' := (andb_iff _ _).1 h'
    exact ⟨rel_reads h'.1, fun y hy => cond_reads c (x :: o) y ((Row.all_iff _ _).1 h'.2 y hy)⟩
  | .tie .., _, _, h | .lit .., _, _, h => rel_reads h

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
  List.rec true (fun a _ rest => Law.rec (fun s t _ => andb (s.reads m see [] x) (choose (s.check m [] x) (andb (t.reads m see [] x) (andb (t.check m [] x) rest)) rest)) a) l
/-- Each thing of the part itself by the laws of its kind: the others are run where they are at home. -/
def passesIn (m : Model) (p : Nat) (shown : List Model) (kinds : Trie (List Law)) : Bool :=
  m.all (fun _ v => Node.rec (fun x _ => choose (owns p x) (Option.rec true (ruleIn m (readable m p shown) x) (kinds.get (kindIn x))) true) v) 1 0
end
omit s sl hb hl in
theorem rule_in {m : Model} {see : Nat → Nat → Bool} {x : Nat} : ∀ {l : List Law}, ruleIn m see x l = true → ∀ a ∈ l,
    a.subject.reads m see [] x = true ∧ (a.subject.check m [] x = true → a.says.reads m see [] x = true ∧ a.says.check m [] x = true)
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
    exact ⟨p, .inr ⟨_, gx, rfl⟩, cond_reads _ _ _ r.1, fun k => ⟨cond_reads _ _ _ (r.2 k).1, (r.2 k).2⟩⟩
  · simp only [Option.some.injEq] at e
    have := (Nat.ble_eq).mp fk.1
    omega

end Cscl.Decide
