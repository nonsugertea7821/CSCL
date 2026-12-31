/-! Whether laws hold in a finite model: a function that the kernel runs, and a proof that what it says is so. The kernel is quick with what is
written by recursors and slow with what is written by cases, so what it runs is written so here. -/

set_option autoImplicit false

namespace Cscl

/-- A row of `n + 1` digits: what it rests on is one of `n`, and the last rests on none. -/
def Wide {S : Type} (rests : S → S → Prop) : Nat → S → Prop
  | 0, s => ¬ ∃ t, rests s t
  | n + 1, s => ∃ t, rests s t ∧ Wide rests n t
/-- The number that such a row stands for, the lowest digit first. -/
def Worth {S : Type} (rests : S → S → Prop) (odd : S → Prop) : Nat → S → Nat → Prop
  | 0, s, v => (odd s ∧ v = 1) ∨ (¬ odd s ∧ v = 0)
  | n + 1, s, v => ∃ t w, rests s t ∧ Worth rests odd n t w ∧ ((odd s ∧ v = 2 * w + 1) ∨ (¬ odd s ∧ v = 2 * w))

end Cscl

namespace Cscl.Decide

/-- What is held of things: over any world, that of a model or the one outside. -/
inductive Rel where | line (r : Nat) | next | below
/-- What a thing falls under. The things spoken of further out are in a list, the thing itself first. -/
inductive Cond where
  | top
  | kind (k : Option Nat)
  | both (a b : Cond)
  | least (n : Nat) (r : Rel) (u : Bool) (c : Cond)
  | most (n : Nat) (r : Rel) (u : Bool) (c : Cond)
  /-- So many, or at most so many, that also stand to one spoken of already as told: they are looked for from there. -/
  | beside (few : Bool) (n : Nat) (r : Rel) (u : Bool) (s : Rel) (v : Bool) (k : Nat) (c : Cond)
  | tie (yes : Bool) (r : Rel) (u : Bool) (k : Nat)
  | lit (yes : Bool) (r : Rel) (u : Bool) (n : Nat)

structure World where
  U : Type
  kind : U → Option Nat
  num : Nat → U
  line : Nat → U → U → Prop

def World.holds (W : World) (r : Rel) (u : Bool) (x y : W.U) : Prop :=
  let on (x y : W.U) : Prop := match r with
    | .line r => W.line r x y
    | .next => ∃ n, x = W.num n ∧ y = W.num (n + 1)
    | .below => ∃ m n, x = W.num m ∧ y = W.num n ∧ m < n
  match u with | false => on x y | true => on y x

def Cond.holds (W : World) : Cond → List W.U → W.U → Prop
  | .top, _, _ => True
  | .kind k, _, x => W.kind x = k
  | .both a b, o, x => a.holds W o x ∧ b.holds W o x
  | .least n r u c, o, x => ∃ l : List W.U, l.length = n ∧ l.Nodup ∧ ∀ y ∈ l, W.holds r u x y ∧ c.holds W (x :: o) y
  | .most n r u c, o, x => ¬ ∃ l : List W.U, l.length = n + 1 ∧ l.Nodup ∧ ∀ y ∈ l, W.holds r u x y ∧ c.holds W (x :: o) y
  | .beside few n r u s v k c, o, x =>
    let many (n : Nat) := ∃ l : List W.U, l.length = n ∧ l.Nodup ∧ ∀ y ∈ l, (∃ z, (x :: o)[k]? = some z ∧ W.holds s v y z) ∧ W.holds r u x y ∧ c.holds W (x :: o) y
    match few with | true => ¬ many (n + 1) | false => many n
  | .tie yes r u k, o, x => ∃ y, (x :: o)[k]? = some y ∧ (W.holds r u x y ↔ yes = true)
  | .lit yes r u n, _, x => W.holds r u x (W.num n) ↔ yes = true

/-- A map from numbers, by their digits. -/
inductive Trie (A : Type) where
  | leaf
  | node (v : Option A) (l r : Trie A)
/-- A set of numbers: those before `v`, `v`, those after it. -/
inductive Row where
  | leaf
  | node (l : Row) (v : Nat) (r : Row)

attribute [local instance] Classical.propDecidable
noncomputable section
def andb (a b : Bool) : Bool := Bool.rec false b a
def choose {A : Type} (a : Bool) (yes no : A) : A := Bool.rec no yes a
theorem andb_iff (a b : Bool) : andb a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> decide
theorem choose_true {A : Type} (x y : A) : choose true x y = x := rfl
theorem choose_false {A : Type} (x y : A) : choose false x y = y := rfl

def Trie.get {A : Type} (t : Trie A) : Nat → Option A :=
  Trie.rec (motive := fun _ => Nat → Option A) (fun _ => none) (fun v _ _ l r n =>
    Nat.rec (motive := fun _ => Option A) v (fun k _ => choose (Nat.beq (Nat.mod k 2) 0) (l (Nat.div k 2)) (r (Nat.div k 2))) n) t
def Trie.all {A : Type} (p : Nat → A → Bool) (t : Trie A) : Nat → Nat → Bool :=
  Trie.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true) (fun v _ _ l r a b =>
    andb (Option.rec true (fun v => p b v) v) (andb (l (Nat.mul 2 a) (Nat.add a b)) (r (Nat.mul 2 a) (Nat.add (Nat.mul 2 a) b)))) t
theorem Trie.all_get {A : Type} (p : Nat → A → Bool) : ∀ (t : Trie A) (a b n : Nat) (v : A), t.all p a b = true → t.get n = some v → p (a * n + b) v = true := by
  intro t
  induction t with
  | leaf => intro _ _ _ _ _ h; cases h
  | node w l r il ir =>
    intro a b n v h g
    change andb (Option.rec true (fun v => p b v) w) (andb (l.all p (2 * a) (a + b)) (r.all p (2 * a) (2 * a + b))) = true at h
    simp only [andb_iff] at h
    cases n with
    | zero => change w = some v at g; subst g; have := h.1; simpa using this
    | succ k =>
      change choose (Nat.beq (k % 2) 0) (l.get (k / 2)) (r.get (k / 2)) = some v at g
      cases e : Nat.beq (k % 2) 0 with
      | true =>
        rw [e] at g
        have e := Nat.eq_of_beq_eq_true e
        have := il _ _ _ _ h.2.1 g
        have e2 : 2 * a * (k / 2) + (a + b) = a * (k + 1) + b := by
          have hn : k = 2 * (k / 2) := by omega
          have : a * k = a * (2 * (k / 2)) := congrArg (a * ·) hn
          rw [Nat.mul_add, this, Nat.mul_comm 2 a, Nat.mul_assoc]; omega
        rwa [e2] at this
      | false =>
        rw [e] at g
        have e := Nat.ne_of_beq_eq_false e
        have := ir _ _ _ _ h.2.2 g
        have e2 : 2 * a * (k / 2) + (2 * a + b) = a * (k + 1) + b := by
          have hn : k = 2 * (k / 2) + 1 := by omega
          have := congrArg (a * ·) hn
          simp only [Nat.mul_add] at this
          rw [Nat.mul_add, this, Nat.mul_comm 2 a, Nat.mul_assoc]; omega
        rwa [e2] at this
theorem Trie.all_at {A : Type} {p : Nat → A → Bool} {t : Trie A} {n : Nat} {v : A} (h : t.all p 1 0 = true) (g : t.get n = some v) : p n v = true := by
  have := Trie.all_get p t 1 0 n v h g
  rwa [Nat.one_mul] at this

def Row.list : Row → List Nat
  | .leaf => []
  | .node l v r => l.list ++ v :: r.list
def Row.has (t : Row) (y : Nat) : Bool :=
  Row.rec false (fun _ v _ l r => choose (Nat.beq y v) true (choose (Nat.ble y v) l r)) t
def Row.count (p : Nat → Bool) (t : Row) : Nat := Row.rec 0 (fun _ v _ l r => Nat.add l (Nat.add (choose (p v) 1 0) r)) t
def Row.all (p : Nat → Bool) (t : Row) : Bool := Row.rec true (fun _ v _ l r => andb (p v) (andb l r)) t
/-- In order, from `low` on and before `high`. -/
def Row.searchTree (t : Row) : Nat → Nat → Bool :=
  Row.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true) (fun _ v _ l r low high =>
    andb (Nat.ble low v) (andb (Nat.ble (Nat.succ v) high) (andb (l low v) (r (Nat.succ v) high)))) t
theorem Row.all_iff (p : Nat → Bool) (t : Row) : t.all p = true ↔ ∀ y ∈ t.list, p y = true := by
  induction t with
  | leaf => exact ⟨fun _ _ h => absurd h List.not_mem_nil, fun _ => rfl⟩
  | node l v r il ir =>
    change andb (p v) (andb (l.all p) (r.all p)) = true ↔ _
    simp only [andb_iff, il, ir, Row.list, List.mem_append, List.mem_cons]
    constructor
    · rintro ⟨a, b, c⟩ y (h | rfl | h)
      · exact b y h
      · exact a
      · exact c y h
    · intro h; exact ⟨h v (.inr (.inl rfl)), fun y hy => h y (.inl hy), fun y hy => h y (.inr (.inr hy))⟩
theorem Row.ordered_iff (t : Row) : ∀ (low high : Nat), t.searchTree low high = true →
    (∀ y ∈ t.list, low ≤ y ∧ y < high) ∧ t.list.Nodup ∧ ∀ y, t.has y = true ↔ y ∈ t.list := by
  induction t with
  | leaf => intro _ _ _; exact ⟨fun _ h => absurd h List.not_mem_nil, .nil, fun y => ⟨fun h => (nomatch h), fun h => absurd h List.not_mem_nil⟩⟩
  | node l v r il ir =>
    intro low high h
    change andb (Nat.ble low v) (andb (Nat.ble (v + 1) high) (andb (l.searchTree low v) (r.searchTree (v + 1) high))) = true at h
    simp only [andb_iff, Nat.ble_eq] at h
    obtain ⟨a, b, c, d⟩ := h
    obtain ⟨l1, l2, l3⟩ := il _ _ c
    obtain ⟨r1, r2, r3⟩ := ir _ _ d
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      simp only [Row.list, List.mem_append, List.mem_cons] at hy
      rcases hy with h | rfl | h
      · have := l1 y h; omega
      · omega
      · have := r1 y h; omega
    · rw [Row.list, List.nodup_append]
      refine ⟨l2, List.nodup_cons.2 ⟨fun h => by have := r1 v h; omega, r2⟩, ?_⟩
      intro x hx y hy e
      have := l1 x hx
      rcases List.mem_cons.1 hy with rfl | hy
      · omega
      · have := r1 y hy; omega
    · intro y
      change choose (Nat.beq y v) true (choose (Nat.ble y v) (l.has y) (r.has y)) = true ↔ _
      simp only [Row.list, List.mem_append, List.mem_cons]
      cases e : Nat.beq y v with
      | true => have := Nat.eq_of_beq_eq_true e; subst this; simp [choose]
      | false =>
        have e := Nat.ne_of_beq_eq_false e
        cases g : Nat.ble y v with
        | true =>
          have g := Nat.le_of_ble_eq_true g
          simp only [choose, l3]
          refine ⟨.inl, fun h => ?_⟩
          rcases h with h | h | h
          · exact h
          · exact absurd h e
          · have := r1 y h; omega
        | false =>
          have g : ¬ y ≤ v := fun h => by rw [Nat.ble_eq_true_of_le h] at g; cases g
          simp only [choose, r3]
          refine ⟨fun h => .inr (.inr h), fun h => ?_⟩
          rcases h with h | h | h
          · have := l1 y h; omega
          · exact absurd h e
          · exact h
theorem Row.count_filter (p : Nat → Bool) (t : Row) : t.count p = (t.list.filter p).length := by
  induction t with
  | leaf => rfl
  | node l v r il ir =>
    change l.count p + (choose (p v) 1 0 + r.count p) = _
    rw [il, ir, Row.list, List.filter_append, List.length_append]
    cases e : p v <;> simp [choose, e]; omega

/-- A number `n` is told by `2 * n + 1`, a thing by an even number: the lower digits of its half tell its kind, the others tell it from all else. -/
def manyKinds : Nat := 65536
/-- What is at each: what it is told by, and for each way out of it where that leads. -/
structure Node where
  code : Nat
  out : List (Prod Nat Row)
abbrev Model := Trie Node

def number (x : Nat) : Bool := Nat.beq (Nat.mod x 2) 1
def kindIn (x : Nat) : Nat := Nat.mod (Nat.div x 2) 65536
/-- Where it stands in the model. -/
def place (x : Nat) : Nat := choose (number x) x (Nat.mul 2 (Nat.div x 131072))
def look (l : List (Prod Nat Row)) (k : Nat) : Row :=
  List.rec .leaf (fun p _ rest => Prod.rec (fun a t => choose (Nat.beq a k) t rest) p) l
def way (r : Nat) (u : Bool) : Nat := choose u (Nat.succ (Nat.mul 2 r)) (Nat.mul 2 r)
/-- The same way, from its other end. -/
def turn (k : Nat) : Nat := choose (Nat.beq (Nat.mod k 2) 0) (Nat.succ k) (Nat.pred k)
def Model.near (m : Model) (x k : Nat) : Row :=
  Option.rec .leaf (fun v => Node.rec (fun c out => choose (Nat.beq c x) (look out k) .leaf) v) (m.get (place x))
/-- Is it a number, or a thing that is in the model? -/
def Model.known (m : Model) (x : Nat) : Prop := number x = true ∨ ∃ v, m.get (place x) = some v ∧ v.code = x
def Model.world (m : Model) : World where
  U := Nat
  kind x := if number x = true then none else if m.known x then some (kindIn x) else some 0
  num n := 2 * n + 1
  line r x y := y ∈ (m.near x (way r false)).list

/-- Where a way leads; of numbers that come before or after without end nothing is told here. -/
def Model.ends (m : Model) (r : Rel) (u : Bool) (x : Nat) : Row :=
  Rel.rec (fun r => m.near x (way r u))
    (choose (number x) (choose u (choose (Nat.ble 3 x) (.node .leaf (Nat.sub x 2) .leaf) .leaf) (.node .leaf (Nat.add x 2) .leaf)) .leaf) .leaf r
def Model.on (m : Model) (r : Rel) (u : Bool) (x y : Nat) : Bool :=
  Rel.rec (fun r => (m.near x (way r u)).has y) ((m.ends .next u x).has y)
    (andb (number x) (andb (number y) (choose u (Nat.ble (Nat.succ y) x) (Nat.ble (Nat.succ x) y)))) r
def same (a b : Bool) : Bool := Bool.rec (Bool.rec true false b) b a
def nth (l : List Nat) : Nat → Option Nat := List.rec (motive := fun _ => Nat → Option Nat) (fun _ => none) (fun a _ rest k => Nat.rec (motive := fun _ => Option Nat) (some a) (fun k _ => rest k) k) l
def Cond.check (m : Model) (c : Cond) : List Nat → Nat → Bool :=
  Cond.rec (motive := fun _ => List Nat → Nat → Bool)
    (fun _ _ => true)
    (fun k _ x => Option.rec (number x) (fun a => choose (number x) false (Nat.beq (kindIn x) a)) k)
    (fun _ _ a b o x => andb (a o x) (b o x))
    (fun n r u _ c o x => Nat.ble n ((m.ends r u x).count (c (x :: o))))
    (fun n r u _ c o x => Nat.ble ((m.ends r u x).count (c (x :: o))) n)
    (fun few n r u s v k _ c o x =>
      let found := Option.rec 0 (fun z => (m.ends s (choose v false true) z).count (fun y => andb (m.on r u x y) (c (x :: o) y))) (nth (x :: o) k)
      choose few (Nat.ble found n) (Nat.ble n found))
    (fun yes r u k o x => Option.rec false (fun y => same yes (m.on r u x y)) (nth (x :: o) k))
    (fun yes r u n _ x => same yes (m.on r u x (Nat.succ (Nat.mul 2 n)))) c
end

/-- Of numbers that come before others nothing is counted: there is no end to them. -/
def Cond.fit : Cond → Bool
  | .both a b => a.fit && b.fit
  | .least _ r _ c | .most _ r _ c => (match r with | .below => false | _ => true) && c.fit
  | .beside _ _ _ _ s _ _ c => (match s with | .below => false | _ => true) && c.fit
  | _ => true

noncomputable section
/-- Each list is in order, and each way out leads back. -/
def Model.wellFormed (m : Model) : Bool := m.all (fun p v => Node.rec (fun c out => andb (Nat.beq (place c) p)
  (List.rec true (fun w _ rest => andb (Prod.rec (fun k t => andb (t.searchTree 0 1208925819614629174706176) (t.all fun y => (m.near y (turn k)).has c)) w) rest) out)) v) 1 0
end

theorem mem_known {m : Model} {x k y : Nat} (h : y ∈ (m.near x k).list) : ∃ v, m.get (place x) = some v ∧ v.code = x ∧ m.near x k = look v.out k := by
  unfold Model.near at h ⊢
  cases g : m.get (place x) with
  | none => rw [g] at h; exact absurd h List.not_mem_nil
  | some v =>
    obtain ⟨c, out⟩ := v
    rw [g] at h
    change y ∈ (choose (Nat.beq c x) (look out k) .leaf).list at h
    cases e : Nat.beq c x with
    | false => rw [e] at h; exact absurd h List.not_mem_nil
    | true => exact ⟨_, rfl, Nat.eq_of_beq_eq_true e, by change choose (Nat.beq c x) _ _ = _; rw [e]; rfl⟩
theorem look_mem : ∀ (l : List (Nat × Row)) (k : Nat), look l k = .leaf ∨ (k, look l k) ∈ l
  | [], _ => .inl rfl
  | (a, t) :: l, k => by
    change choose (Nat.beq a k) t (look l k) = .leaf ∨ (k, choose (Nat.beq a k) t (look l k)) ∈ _
    cases e : Nat.beq a k with
    | true => rw [Nat.eq_of_beq_eq_true e]; exact .inr List.mem_cons_self
    | false => exact (look_mem l k).imp id (List.mem_cons_of_mem _)

variable {m : Model} (s : m.wellFormed = true)
include s
theorem well_formed_at {p : Nat} {v : Node} (g : m.get p = some v) : place v.code = p ∧
    ∀ w ∈ v.out, w.2.searchTree 0 1208925819614629174706176 = true ∧ ∀ y ∈ w.2.list, (m.near y (turn w.1)).has v.code = true := by
  have := Trie.all_at s g
  obtain ⟨c, out⟩ := v
  change andb _ _ = true at this
  rw [andb_iff] at this
  refine ⟨Nat.eq_of_beq_eq_true this.1, ?_⟩
  have := this.2
  clear g
  rename_i old
  clear old
  induction out with
  | nil => intro w h; exact absurd h List.not_mem_nil
  | cons a l ih =>
    obtain ⟨k, t⟩ := a
    change andb (andb _ _) _ = true at this
    rw [andb_iff, andb_iff, Row.all_iff] at this
    intro w h
    rcases List.mem_cons.1 h with rfl | h
    · exact this.1
    · exact ih this.2 w h
theorem near_ordered (x k : Nat) : (m.near x k).list.Nodup ∧ ∀ y, (m.near x k).has y = true ↔ y ∈ (m.near x k).list := by
  cases e : m.near x k with
  | leaf => exact ⟨.nil, fun y => ⟨fun h => (nomatch h), fun h => absurd h List.not_mem_nil⟩⟩
  | node l v r =>
    have : v ∈ (m.near x k).list := by rw [e]; simp [Row.list]
    obtain ⟨w, g, _, n⟩ := mem_known this
    rw [n] at e
    rcases look_mem w.out k with h | h
    · rw [e] at h; cases h
    · have := (Row.ordered_iff _ _ _ ((well_formed_at s g).2 _ h).1).2
      rwa [e] at this
theorem near_back {x k y : Nat} (h : y ∈ (m.near x k).list) : x ∈ (m.near y (turn k)).list := by
  obtain ⟨w, g, c, n⟩ := mem_known h
  rw [n] at h
  rcases look_mem w.out k with e | e
  · rw [e] at h; exact absurd h List.not_mem_nil
  · have := ((well_formed_at s g).2 _ e).2 y h
    rw [c] at this
    exact ((near_ordered s y _).2 x).1 this
omit s in
theorem turn_even (r : Nat) : turn (2 * r) = 2 * r + 1 := by
  have : Nat.beq ((2 * r) % 2) 0 = true := by rw [show (2 * r) % 2 = 0 by omega]; rfl
  change choose (Nat.beq ((2 * r) % 2) 0) _ _ = _; rw [this]; rfl
omit s in
theorem turn_odd (r : Nat) : turn (2 * r + 1) = 2 * r := by
  have : Nat.beq ((2 * r + 1) % 2) 0 = false := by rw [show (2 * r + 1) % 2 = 1 by omega]; rfl
  change choose (Nat.beq ((2 * r + 1) % 2) 0) _ _ = _; rw [this]; rfl
theorem back (r x y : Nat) : y ∈ (m.near x (way r true)).list ↔ x ∈ (m.near y (way r false)).list := by
  constructor <;> intro h
  · have := near_back s h; change x ∈ (m.near y (turn (2 * r + 1))).list at this; rwa [turn_odd] at this
  · have := near_back s h; change y ∈ (m.near x (turn (2 * r))).list at this; rwa [turn_even] at this

/-- Is there an end to where it leads? -/
def Rel.ended : Rel → Bool | .below => false | _ => true
omit s in
theorem number_iff (x : Nat) : number x = true ↔ x % 2 = 1 := ⟨Nat.eq_of_beq_eq_true, fun h => by change Nat.beq (x % 2) 1 = true; rw [h]; rfl⟩
omit s in
theorem number_not (x : Nat) (h : number x = false) : x % 2 = 0 := by
  have : ¬ x % 2 = 1 := fun e => by rw [(number_iff x).2 e] at h; cases h
  omega
omit s in
theorem single (a y : Nat) : y ∈ (Row.node .leaf a .leaf).list ↔ y = a := by simp [Row.list]
theorem ends_iff (r : Rel) (f : r.ended = true) (u : Bool) (x y : Nat) : y ∈ (m.ends r u x).list ↔ m.world.holds r u x y := by
  cases r with
  | below => cases f
  | line r => cases u with
    | false => exact Iff.rfl
    | true => exact back s r x y
  | next =>
    change y ∈ (choose (number x) (choose u (choose (Nat.ble 3 x) (.node .leaf (x - 2) .leaf) .leaf) (.node .leaf (x + 2) .leaf)) Row.leaf).list ↔ _
    cases e : number x with
    | false =>
      have := number_not x e
      refine ⟨fun h => absurd h List.not_mem_nil, fun h => ?_⟩
      cases u <;> obtain ⟨n, a, b⟩ := h <;> simp only [Model.world] at a b <;> omega
    | true =>
      have := (number_iff x).1 e
      cases u with
      | false =>
        change y ∈ (Row.node .leaf (x + 2) .leaf).list ↔ ∃ n, x = 2 * n + 1 ∧ y = 2 * (n + 1) + 1
        rw [single]
        exact ⟨fun h => ⟨x / 2, by omega, by omega⟩, fun ⟨n, a, b⟩ => by omega⟩
      | true =>
        change y ∈ (choose (Nat.ble 3 x) (Row.node .leaf (x - 2) .leaf) Row.leaf).list ↔ ∃ n, y = 2 * n + 1 ∧ x = 2 * (n + 1) + 1
        cases g : Nat.ble 3 x with
        | true =>
          have := Nat.le_of_ble_eq_true g
          change y ∈ (Row.node .leaf (x - 2) .leaf).list ↔ _
          rw [single]
          exact ⟨fun h => ⟨y / 2, by omega, by omega⟩, fun ⟨n, a, b⟩ => by omega⟩
        | false =>
          have : ¬ 3 ≤ x := fun h => by rw [Nat.ble_eq_true_of_le h] at g; cases g
          exact ⟨fun h => absurd h List.not_mem_nil, fun ⟨n, a, b⟩ => by omega⟩
theorem ends_apart (r : Rel) (u : Bool) (x : Nat) : (m.ends r u x).list.Nodup ∧ ∀ y, (m.ends r u x).has y = true ↔ y ∈ (m.ends r u x).list := by
  have none' : (Row.leaf).list.Nodup ∧ ∀ y, (Row.leaf).has y = true ↔ y ∈ (Row.leaf).list := ⟨.nil, fun y => ⟨fun h => (nomatch h), fun h => absurd h List.not_mem_nil⟩⟩
  have one (a : Nat) : (Row.node .leaf a .leaf).list.Nodup ∧ ∀ y, (Row.node .leaf a .leaf).has y = true ↔ y ∈ (Row.node .leaf a .leaf).list :=
    (Row.ordered_iff (.node .leaf a .leaf) a (a + 1) (by
      change andb (Nat.ble a a) (andb (Nat.ble (a + 1) (a + 1)) (andb true true)) = true
      simp only [andb_iff, Nat.ble_eq, Nat.le_refl, and_self])).2
  cases r with
  | below => exact none'
  | line r => exact near_ordered s _ _
  | next =>
    change (choose (number x) (choose u (choose (Nat.ble 3 x) (.node .leaf (x - 2) .leaf) .leaf) (.node .leaf (x + 2) .leaf)) Row.leaf).list.Nodup ∧
      ∀ y, (choose (number x) (choose u (choose (Nat.ble 3 x) (.node .leaf (x - 2) .leaf) .leaf) (.node .leaf (x + 2) .leaf)) Row.leaf).has y = true ↔ y ∈ (choose (number x) (choose u (choose (Nat.ble 3 x) (.node .leaf (x - 2) .leaf) .leaf) (.node .leaf (x + 2) .leaf)) Row.leaf).list
    cases number x <;> cases u <;> cases Nat.ble 3 x
    all_goals first | exact none' | exact one _
theorem on_iff (r : Rel) (u : Bool) (x y : Nat) : m.on r u x y = true ↔ m.world.holds r u x y := by
  cases r with
  | below =>
    change andb (number x) (andb (number y) (choose u (Nat.ble (y + 1) x) (Nat.ble (x + 1) y))) = true ↔ _
    rw [andb_iff, andb_iff, number_iff, number_iff]
    cases u with
    | false =>
      change _ ∧ _ ∧ Nat.ble (x + 1) y = true ↔ ∃ m n, x = 2 * m + 1 ∧ y = 2 * n + 1 ∧ m < n
      rw [Nat.ble_eq]
      exact ⟨fun ⟨a, b, c⟩ => ⟨x / 2, y / 2, by omega, by omega, by omega⟩, fun ⟨a, b, c, d, e⟩ => by omega⟩
    | true =>
      change _ ∧ _ ∧ Nat.ble (y + 1) x = true ↔ ∃ m n, y = 2 * m + 1 ∧ x = 2 * n + 1 ∧ m < n
      rw [Nat.ble_eq]
      exact ⟨fun ⟨a, b, c⟩ => ⟨y / 2, x / 2, by omega, by omega, by omega⟩, fun ⟨a, b, c, d, e⟩ => by omega⟩
  | line r => exact ((ends_apart s (.line r) u x).2 y).trans (ends_iff s (.line r) rfl u x y)
  | next => exact ((ends_apart s .next u x).2 y).trans (ends_iff s .next rfl u x y)
/-- Whatever a line leads to is in the model. -/
theorem ends_known (r : Rel) (u : Bool) (x y : Nat) (h : m.world.holds r u x y) : m.known y := by
  have line {a b k : Nat} (h : b ∈ (m.near a k).list) : m.known b := by
    obtain ⟨v, g, c, _⟩ := mem_known (near_back s h); exact .inr ⟨v, g, c⟩
  cases r with
  | below => cases u <;> obtain ⟨_, _, a, b, _⟩ := h <;> exact .inl ((number_iff _).2 (by simp only [Model.world] at a b; omega))
  | next => cases u <;> obtain ⟨_, a, b⟩ := h <;> exact .inl ((number_iff _).2 (by simp only [Model.world] at a b; omega))
  | line r => cases u with
    | false => exact line h
    | true => obtain ⟨v, g, c, _⟩ := mem_known h; exact .inr ⟨v, g, c⟩
omit s in
theorem short : ∀ (l k : List Nat), l.Nodup → (∀ y ∈ l, y ∈ k) → l.length ≤ k.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, k, n, h => by
    rw [List.nodup_cons] at n
    have m := h a List.mem_cons_self
    have := short l (k.erase a) n.2 fun y hy => (List.mem_erase_of_ne (fun e => n.1 (by rw [← e]; exact hy))).2 (h y (List.mem_cons_of_mem _ hy))
    rw [List.length_erase_of_mem m] at this
    have := List.length_pos_of_mem m
    simp only [List.length_cons]; omega
omit s in
/-- To count those of a list is to ask how many there are, where the list has them all, each once. -/
theorem many_iff (p : Nat → Bool) (q : Nat → Prop) (t : Row) (n : Nat) (one : t.list.Nodup) (all : ∀ y, q y ↔ y ∈ t.list ∧ p y = true) :
    n ≤ t.count p ↔ ∃ k : List Nat, k.length = n ∧ k.Nodup ∧ ∀ y ∈ k, q y := by
  rw [Row.count_filter]
  constructor
  · intro h
    refine ⟨(t.list.filter p).take n, by simp [Nat.min_eq_left h], (one.filter p).sublist (List.take_sublist _ _), fun y hy => ?_⟩
    exact (all y).2 (List.mem_filter.1 (List.mem_of_mem_take hy))
  · intro ⟨k, e, a, h⟩
    rw [← e]; exact short k _ a fun y hy => List.mem_filter.2 ((all y).1 (h y hy))
omit s in
theorem same_iff (a b : Bool) (p : Prop) (h : b = true ↔ p) : same a b = true ↔ (p ↔ a = true) := by
  rw [← h]; cases a <;> cases b <;> decide
omit s in
theorem nth_get : ∀ (l : List Nat) (k : Nat), nth l k = l[k]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, k + 1 => nth_get l k
omit s in
theorem kind_known {x : Nat} (h : m.known x) (n : number x = false) : m.world.kind x = some (kindIn x) := by
  change (if number x = true then none else if m.known x then some (kindIn x) else some 0) = _
  rw [ite_eq_right (by rw [n]; decide), ite_eq_left h]
theorem check_iff : ∀ (c : Cond), c.fit = true → ∀ (o : List Nat) (x : Nat), m.known x → (c.check m o x = true ↔ c.holds m.world o x)
  | .top, _, _, _, _ => ⟨fun _ => trivial, fun _ => rfl⟩
  | .kind k, _, _, x, w => by
    change (Option.rec (number x) (fun a => choose (number x) false (Nat.beq (kindIn x) a)) k : Bool) = true ↔ m.world.kind x = k
    cases n : number x with
    | true =>
      have : m.world.kind x = none := ite_eq_left n
      rw [this]; cases k <;> simp [choose]
    | false =>
      rw [kind_known w n]
      cases k with
      | none => simp
      | some a => simp only [choose, Option.some.injEq]; exact ⟨Nat.eq_of_beq_eq_true, fun h => by rw [h]; exact Nat.beq_refl _⟩
  | .both a b, f, o, x, w => by
    simp only [Cond.fit, Bool.and_eq_true] at f
    exact (andb_iff _ _).trans (and_congr (check_iff a f.1 o x w) (check_iff b f.2 o x w))
  | .least n r u c, f, o, x, w => by
    simp only [Cond.fit, Bool.and_eq_true] at f
    have := many_iff (c.check m (x :: o)) (fun y => m.world.holds r u x y ∧ c.holds m.world (x :: o) y) (m.ends r u x) n (ends_apart s r u x).1
      fun y => ⟨fun h => ⟨(ends_iff s r f.1 u x y).2 h.1, (check_iff c f.2 (x :: o) y (ends_known s r u x y h.1)).2 h.2⟩,
        fun h => have k := (ends_iff s r f.1 u x y).1 h.1; ⟨k, (check_iff c f.2 (x :: o) y (ends_known s r u x y k)).1 h.2⟩⟩
    refine Iff.trans ?_ this
    change Nat.ble n _ = true ↔ _
    rw [Nat.ble_eq]
    exact Iff.rfl
  | .most n r u c, f, o, x, w => by
    simp only [Cond.fit, Bool.and_eq_true] at f
    have := many_iff (c.check m (x :: o)) (fun y => m.world.holds r u x y ∧ c.holds m.world (x :: o) y) (m.ends r u x) (n + 1) (ends_apart s r u x).1
      fun y => ⟨fun h => ⟨(ends_iff s r f.1 u x y).2 h.1, (check_iff c f.2 (x :: o) y (ends_known s r u x y h.1)).2 h.2⟩,
        fun h => have k := (ends_iff s r f.1 u x y).1 h.1; ⟨k, (check_iff c f.2 (x :: o) y (ends_known s r u x y k)).1 h.2⟩⟩
    refine Iff.trans ?_ (not_congr this)
    change Nat.ble _ n = true ↔ _
    rw [Nat.ble_eq]
    exact ⟨fun a b => Nat.not_le_of_lt b a, fun h => Nat.le_of_not_lt h⟩
  | .beside few n r u q v k c, f, o, x, w => by
    simp only [Cond.fit, Bool.and_eq_true] at f
    have key (n : Nat) : n ≤ (Option.rec 0 (fun z => (m.ends q (choose v false true) z).count (fun y => andb (m.on r u x y) (c.check m (x :: o) y))) (nth (x :: o) k) : Nat) ↔
        ∃ l : List Nat, l.length = n ∧ l.Nodup ∧ ∀ y ∈ l, (∃ z : Nat, (x :: o)[k]? = some z ∧ m.world.holds q v y z) ∧ m.world.holds r u x y ∧ c.holds m.world (x :: o) y := by
      rw [nth_get]
      cases (x :: o)[k]? with
      | none =>
        constructor
        · intro h; exact ⟨[], (Nat.le_zero.1 h).symm, .nil, fun _ h => absurd h List.not_mem_nil⟩
        · intro ⟨l, e, _, h⟩
          cases l with
          | nil => rw [← e]; exact Nat.le_refl _
          | cons a l => obtain ⟨⟨_, h, _⟩, _⟩ := h a List.mem_cons_self; cases h
      | some z =>
        refine many_iff _ _ _ n (ends_apart s q _ z).1 fun y => ?_
        have turned : y ∈ (m.ends q (choose v false true) z).list ↔ m.world.holds q v y z := by
          rw [ends_iff s q f.1]; cases v <;> exact Iff.rfl
        rw [turned, andb_iff, on_iff s]
        constructor
        · intro ⟨⟨a, e, h⟩, k, l⟩; cases e; exact ⟨h, k, (check_iff c f.2 (x :: o) y (ends_known s r u x y k)).2 l⟩
        · intro ⟨h, k, l⟩; exact ⟨⟨z, rfl, h⟩, k, (check_iff c f.2 (x :: o) y (ends_known s r u x y k)).1 l⟩
    cases few with
    | false => exact Iff.trans (by change Nat.ble n _ = true ↔ _; rw [Nat.ble_eq]; exact Iff.rfl) (key n)
    | true =>
      refine Iff.trans ?_ (not_congr (key (n + 1)))
      change Nat.ble _ n = true ↔ _
      rw [Nat.ble_eq]
      exact ⟨fun a b => Nat.not_le_of_lt b a, fun h => Nat.le_of_not_lt h⟩
  | .tie yes r u k, _, o, x, _ => by
    change (Option.rec false (fun y => same yes (m.on r u x y)) (nth (x :: o) k) : Bool) = true ↔ ∃ y : Nat, (x :: o)[k]? = some y ∧ (m.world.holds r u x y ↔ yes = true)
    rw [nth_get]
    cases (x :: o)[k]? with
    | none => exact ⟨fun h => (nomatch h), fun ⟨_, h, _⟩ => (nomatch h)⟩
    | some y =>
      refine Iff.trans (same_iff yes _ _ (on_iff s r u x y)) ⟨fun h => ⟨y, rfl, h⟩, fun ⟨z, e, h⟩ => ?_⟩
      cases e; exact h
  | .lit yes r u n, _, _, x, _ => same_iff yes _ _ (on_iff s r u x (2 * n + 1))
omit s

/-- Does it ask for a line that a thing of which nothing is told does not have? -/
def Cond.wants : Cond → Bool
  | .both a b => a.wants || b.wants
  | .least n (.line _) _ _ => !Nat.beq n 0
  | .lit true (.line _) _ _ => true
  | _ => false
theorem lacks_all {x : Nat} (g : ∀ k, m.near x k = .leaf) : ∀ (a : Cond) (o : List Nat), a.wants = true → a.check m o x = false
  | .both a b, o, h => by
    simp only [Cond.wants, Bool.or_eq_true] at h
    change andb (a.check m o x) (b.check m o x) = false
    rcases h with h | h
    · rw [lacks_all g a o h]; cases b.check m o x <;> rfl
    · rw [lacks_all g b o h]; cases a.check m o x <;> rfl
  | .least n (.line r) u c, o, h => by
    change Nat.ble n ((m.near x (way r u)).count _) = false
    rw [g]
    cases n with
    | zero => cases h
    | succ n => rfl
  | .lit true (.line r) u n, o, _ => by
    change same true ((m.near x (way r u)).has (2 * n + 1)) = false
    rw [g]; rfl

/-- "Each of its kind that falls under `subject` falls under `says`"; `case`: one that falls under it. -/
structure Law where
  subject : Cond
  says : Cond
  case : Option Nat
/-- What is told by it: that it holds, and where there is a case, that there is one. -/
def Law.told (W : World) (kind : Option Nat) (l : Law) : Prop :=
  (∀ x, W.kind x = kind → l.subject.holds W [] x → l.says.holds W [] x) ∧ (l.case.isSome = true → ∃ x, W.kind x = kind ∧ l.subject.holds W [] x)

def Law.fit (l : Law) : Bool := l.subject.fit && l.says.fit
noncomputable section
def Model.there (m : Model) (x : Nat) : Bool := Option.rec false (fun v => Node.rec (fun c _ => Nat.beq c x) v) (m.get (place x))
/-- Does each law hold of `x`? -/
def rule (m : Model) (x : Nat) (l : List Law) : Bool :=
  List.rec true (fun a _ rest => Law.rec (fun s t _ => choose (s.check m [] x) (andb (t.check m [] x) rest) rest) a) l
/-- Is each case one? -/
def nonVacuous (m : Model) (kind : Nat → Bool) (l : List Law) : Bool :=
  List.rec true (fun a _ rest => Law.rec (fun s _ c => andb (Option.rec true (fun x => andb (kind x) (andb (m.there x) (s.check m [] x))) c) rest) a) l
def Model.ofKind (k x : Nat) : Bool := choose (number x) false (Nat.beq (kindIn x) k)
/-- Each thing by the laws of its kind. No kind is 0; of a number nothing is asked but by its lines. -/
def passes (m : Model) (kinds : Trie (List Law)) (numbers : List Law) : Bool :=
  andb
    (m.all (fun _ v => Node.rec (fun x _ => choose (number x) (rule m x numbers) (Option.rec true (rule m x) (kinds.get (kindIn x)))) v) 1 0)
    (andb (kinds.all (fun k l => andb (Nat.ble 1 k) (andb (l.all Law.fit) (nonVacuous m (Model.ofKind k) l))) 1 0)
      (andb (andb (numbers.all Law.fit) (numbers.all fun a => a.subject.wants)) (nonVacuous m number numbers)))
end
theorem there_known {x : Nat} (h : m.there x = true) : m.known x := by
  unfold Model.there at h
  cases g : m.get (place x) with
  | none => rw [g] at h; cases h
  | some v => rw [g] at h; obtain ⟨c, out⟩ := v; exact .inr ⟨_, g, Nat.eq_of_beq_eq_true h⟩
theorem rule_holds (s : m.wellFormed = true) {x : Nat} (w : m.known x) : ∀ (l : List Law), l.all Law.fit = true → rule m x l = true →
    ∀ p ∈ l, p.subject.holds m.world [] x → p.says.holds m.world [] x
  | [], _, _, p, h => absurd h List.not_mem_nil
  | ⟨a, b, c⟩ :: t, f, r, p, h => by
    simp only [List.all_cons, Law.fit, Bool.and_eq_true] at f
    change choose (a.check m [] x) (andb (b.check m [] x) (rule m x t)) (rule m x t) = true at r
    rcases List.mem_cons.1 h with rfl | h
    · intro k
      rw [(check_iff s a f.1.1 [] x w).2 k] at r
      exact (check_iff s b f.1.2 [] x w).1 ((andb_iff _ _).1 r).1
    · refine rule_holds s w t f.2 ?_ p h
      cases e : a.check m [] x with
      | true => rw [e] at r; exact ((andb_iff _ _).1 r).2
      | false => rw [e] at r; exact r
theorem non_vacuous (s : m.wellFormed = true) {kind : Nat → Bool} {k : Option Nat} (kindly : ∀ x, m.known x → kind x = true → m.world.kind x = k) : ∀ (l : List Law),
    l.all Law.fit = true → nonVacuous m kind l = true → ∀ p ∈ l, p.case.isSome = true → ∃ x, m.world.kind x = k ∧ p.subject.holds m.world [] x
  | [], _, _, p, h => absurd h List.not_mem_nil
  | ⟨a, b, c⟩ :: t, f, r, p, h => by
    simp only [List.all_cons, Law.fit, Bool.and_eq_true] at f
    change andb (Option.rec true (fun x => andb (kind x) (andb (m.there x) (a.check m [] x))) c) (nonVacuous m kind t) = true at r
    rw [andb_iff] at r
    rcases List.mem_cons.1 h with rfl | h
    · intro k
      cases c with
      | none => cases k
      | some x =>
        have r := r.1
        simp only [andb_iff] at r
        have w := there_known r.2.1
        exact ⟨x, kindly x w r.1, (check_iff s a f.1.1 [] x w).1 r.2.2⟩
    · exact non_vacuous s kindly t f.2 r.2 p h
/-- What the kernel is to run, and what is so then: all that is told by the laws is so in the world of the model. The laws may be many: some of them
are run at a time, as the kernel keeps what it found until it is done with one theorem. -/
theorem passes_told {kinds : Trie (List Law)} {numbers : List Law} (s : m.wellFormed = true) (h : passes m kinds numbers = true) :
    (∀ k l, kinds.get k = some l → ∀ p ∈ l, p.told m.world (some k)) ∧ ∀ p ∈ numbers, p.told m.world none := by
  simp only [passes, andb_iff] at h
  obtain ⟨h, fk, ⟨fn, wn⟩, cn⟩ := h
  have kind_of (x : Nat) : m.world.kind x = if number x = true then none else if m.known x then some (kindIn x) else some 0 := rfl
  constructor
  · intro k l g p hp
    have fk := Trie.all_at fk g
    simp only [andb_iff, Nat.ble_eq] at fk
    refine ⟨fun (x : Nat) e a => ?_, non_vacuous s (fun x w e => ?_) l fk.2.1 fk.2.2 p hp⟩
    · replace e := (kind_of x).symm.trans e
      split at e
      · cases e
      · next n =>
        have n : number x = false := by cases o : number x <;> simp_all
        split at e
        · next w =>
          rcases w with w | w
          · rw [n] at w; cases w
          · obtain ⟨v, gx, c⟩ := w
            have := Trie.all_at h gx
            obtain ⟨y, out⟩ := v
            simp only at c; subst c
            simp only [Option.some.injEq] at e
            simp only [n, choose, e, g] at this
            exact rule_holds s (.inr ⟨_, gx, rfl⟩) l fk.2.1 this p hp a
        · simp only [Option.some.injEq] at e; omega
    · have n : number x = false := by cases o : number x <;> simp_all [Model.ofKind, choose]
      rw [kind_known w n]
      simp only [Model.ofKind, n, choose] at e
      rw [Nat.eq_of_beq_eq_true e]
  · intro p hp
    refine ⟨fun (x : Nat) e a => ?_, non_vacuous s (fun x _ e => ite_eq_left e) numbers fn cn p hp⟩
    replace e := (kind_of x).symm.trans e
    split at e
    · next n =>
      by_cases w : ∃ v, m.get (place x) = some v ∧ v.code = x
      · obtain ⟨v, gx, c⟩ := w
        have := Trie.all_at h gx
        obtain ⟨y, out⟩ := v
        simp only at c; subst c
        simp only [n, choose] at this
        exact rule_holds s (.inl n) numbers fn this p hp a
      · have empty (k : Nat) : m.near x k = .leaf := by
          cases e : m.near x k with
          | leaf => rfl
          | node l v r =>
            have : v ∈ (m.near x k).list := by rw [e]; simp [Row.list]
            obtain ⟨u, g, c, _⟩ := mem_known this
            exact absurd ⟨u, g, c⟩ w
        have := lacks_all empty p.subject [] (List.all_eq_true.1 wn p hp)
        have fit := List.all_eq_true.1 fn p hp
        simp only [Law.fit, Bool.and_eq_true] at fit
        rw [(check_iff s p.subject fit.1 [] x (.inl n)).2 a] at this; cases this
    · split at e <;> cases e
noncomputable section
/-- Does each line lead from what its morphism leads from, and to what it leads to? `ends`: these, for each morphism. -/
def typed (m : Model) (ends : Trie (Prod Cond Cond)) : Bool :=
  andb (ends.all (fun _ e => andb e.1.fit e.2.fit) 1 0) (m.all (fun _ v => Node.rec (fun x out => List.rec true (fun w _ rest => andb
    (Prod.rec (fun k t => choose (Nat.beq (Nat.mod k 2) 0) (Option.rec false (fun e => andb (e.1.check m [] x) (t.all (e.2.check m []))) (ends.get (Nat.div k 2))) true) w) rest) out) v) 1 0)
end
theorem typed_told (s : m.wellFormed = true) {ends : Trie (Cond × Cond)} (h : typed m ends = true) (r x y : Nat) (l : m.world.line r x y) :
    ∃ a b, ends.get r = some (a, b) ∧ a.holds m.world [] x ∧ b.holds m.world [] y := by
  simp only [typed, andb_iff] at h
  obtain ⟨v, g, c, e⟩ := mem_known l
  have l' := l
  change y ∈ (m.near x (way r false)).list at l'
  rw [e] at l'
  rcases look_mem v.out (way r false) with n | n
  · rw [n] at l'; exact absurd l' List.not_mem_nil
  have k := Trie.all_at h.2 g
  obtain ⟨z, out⟩ := v
  simp only at c n l'
  subst c
  have each : ∀ (l : List (Nat × Row)), List.rec (motive := fun _ => Bool) true (fun w _ rest => andb
      (Prod.rec (fun k t => choose (Nat.beq (Nat.mod k 2) 0) (Option.rec false (fun e => andb (e.1.check m [] z) (t.all (e.2.check m []))) (ends.get (Nat.div k 2))) true) w) rest) l = true →
      ∀ w ∈ l, choose (Nat.beq (Nat.mod w.1 2) 0) (Option.rec false (fun e => andb (e.1.check m [] z) (w.2.all (e.2.check m []))) (ends.get (Nat.div w.1 2)) : Bool) true = true := by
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
  | some p =>
    obtain ⟨a, b⟩ := p
    rw [f] at k
    simp only [andb_iff, Row.all_iff] at k
    have fit := Trie.all_at h.1 f
    simp only [andb_iff] at fit
    exact ⟨a, b, rfl, (check_iff s a fit.1 [] z (.inr ⟨_, g, rfl⟩)).1 k.1,
      (check_iff s b fit.2 [] y (ends_known s (.line r) false z y l)).1 (k.2 y l')⟩

/-- What a file is to be told by: which lines lead from a byte to its file, to its place and to its value, and how the digits of these are told. -/
structure ByteLayout where
  within : Nat
  at' : Nat
  worth : Nat
  placeRests : Nat
  placeSets : Nat
  worthRests : Nat
  worthSets : Nat
/-- The number of so many digits (and one more) that a numeral stands for: a digit is 1 if a line leads from it, else 0. -/
def World.stands (W : World) (rests sets width : Nat) (x : W.U) (v : Nat) : Prop := Worth (W.line rests) (fun s => ∃ y, W.line sets s y) width x v
/-- Those in the file are as many as the bytes, and in their order: each has one place and one value, and these are the ones told. -/
def ByteLayout.told (c : ByteLayout) (W : World) (file : W.U) (bytes : List Nat) : Prop := ∃ l : List W.U,
  l.length = bytes.length ∧ l.Nodup ∧ (∀ x, W.line c.within x file ↔ x ∈ l) ∧
  ∀ (i : Nat) (x : W.U) (v : Nat), l[i]? = some x → bytes[i]? = some v →
    (∃ p, (∀ q, W.line c.at' x q ↔ q = p) ∧ W.stands c.placeRests c.placeSets 15 p i) ∧
    ∃ p, (∀ q, W.line c.worth x q ↔ q = p) ∧ W.stands c.worthRests c.worthSets 7 p v

noncomputable section
def Row.bare (t : Row) : Bool := Row.rec true (fun _ _ _ _ _ => false) t
/-- One alone, and of it this. -/
def Row.only (p : Nat → Bool) (t : Row) : Bool := Row.rec false (fun l v r _ _ => andb l.bare (andb r.bare (p v))) t
def digit (t : Row) : Nat := Row.rec 0 (fun _ _ _ _ _ => 1) t
def Model.stands (m : Model) (rests sets width : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun x v => Nat.beq v (digit (m.near x (way sets false))))
    (fun _ more x v => andb (Nat.beq (Nat.mod v 2) (digit (m.near x (way sets false)))) ((m.near x (way rests false)).only fun y => more y (Nat.div v 2))) width
def ByteLayout.each (c : ByteLayout) (m : Model) (its : Row) (l : List (Prod Nat Nat)) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun a _ rest i => Prod.rec (fun x v => andb (its.has x)
    (andb ((m.near x (way c.at' false)).only fun p => m.stands c.placeRests c.placeSets 15 p i)
      (andb ((m.near x (way c.worth false)).only fun p => m.stands c.worthRests c.worthSets 7 p v) (rest (Nat.succ i))))) a) l
def hasBytes (m : Model) (c : ByteLayout) (file : Nat) (says : Cond) (l : List (Prod Nat Nat)) : Bool :=
  andb (m.there file) (andb (andb says.fit (says.check m [] file))
    (andb (Nat.beq ((m.near file (way c.within true)).count fun _ => true) l.length) (c.each m (m.near file (way c.within true)) l 0)))
end
theorem bare_iff (t : Row) : t.bare = true → t.list = [] := by
  cases t with
  | leaf => exact fun _ => rfl
  | node => exact fun h => nomatch h
theorem only_one {p : Nat → Bool} {t : Row} (h : t.only p = true) : ∃ v, t.list = [v] ∧ p v = true := by
  cases t with
  | leaf => cases h
  | node l v r =>
    change andb l.bare (andb r.bare (p v)) = true at h
    simp only [andb_iff] at h
    exact ⟨v, by simp [Row.list, bare_iff l h.1, bare_iff r h.2.1], h.2.2⟩
theorem digit_or (t : Row) : (digit t = 1 ∧ ∃ y, y ∈ t.list) ∨ (digit t = 0 ∧ ¬ ∃ y, y ∈ t.list) := by
  cases t with
  | leaf => exact .inr ⟨rfl, fun ⟨_, h⟩ => absurd h List.not_mem_nil⟩
  | node l v r => exact .inl ⟨rfl, v, by simp [Row.list]⟩
theorem stands_told (rests sets : Nat) : ∀ (width x v : Nat), m.stands rests sets width x v = true → m.world.stands rests sets width x v
  | 0, x, v, h => by
    have e : v = digit (m.near x (way sets false)) := Nat.eq_of_beq_eq_true h
    rcases digit_or (m.near x (way sets false)) with ⟨a, b⟩ | ⟨a, b⟩
    · exact .inl ⟨b, e.trans a⟩
    · exact .inr ⟨b, e.trans a⟩
  | n + 1, x, v, h => by
    change andb (Nat.beq (v % 2) (digit (m.near x (way sets false)))) ((m.near x (way rests false)).only fun y => m.stands rests sets n y (v / 2)) = true at h
    rw [andb_iff] at h
    have e := Nat.eq_of_beq_eq_true h.1
    obtain ⟨y, l, k⟩ := only_one h.2
    refine ⟨y, v / 2, ?_, stands_told rests sets n y _ k, ?_⟩
    · change y ∈ (m.near x (way rests false)).list; rw [l]; exact List.mem_cons_self
    · rcases digit_or (m.near x (way sets false)) with ⟨a, b⟩ | ⟨a, b⟩
      · exact .inl ⟨b, by omega⟩
      · exact .inr ⟨b, by omega⟩
/-- A numeral stands for one number. -/
theorem stands_one (rests sets : Nat) : ∀ (width x v w : Nat), m.stands rests sets width x v = true → m.stands rests sets width x w = true → v = w
  | 0, _, _, _, h, k => (Nat.eq_of_beq_eq_true h).trans (Nat.eq_of_beq_eq_true k).symm
  | n + 1, x, v, w, h, k => by
    change andb (Nat.beq (v % 2) (digit (m.near x (way sets false)))) ((m.near x (way rests false)).only fun y => m.stands rests sets n y (v / 2)) = true at h
    change andb (Nat.beq (w % 2) (digit (m.near x (way sets false)))) ((m.near x (way rests false)).only fun y => m.stands rests sets n y (w / 2)) = true at k
    rw [andb_iff] at h k
    have a := Nat.eq_of_beq_eq_true h.1
    have b := Nat.eq_of_beq_eq_true k.1
    obtain ⟨y, l, p⟩ := only_one h.2
    obtain ⟨z, l', q⟩ := only_one k.2
    rw [l] at l'
    cases l'
    have := stands_one rests sets n y _ _ p q
    omega
theorem each_told (c : ByteLayout) (its : Row) : ∀ (l : List (Nat × Nat)) (n : Nat), c.each m its l n = true → ∀ (i x v : Nat), l[i]? = some (x, v) →
    its.has x = true ∧ (∃ p, (m.near x (way c.at' false)).list = [p] ∧ m.stands c.placeRests c.placeSets 15 p (n + i) = true) ∧
      ∃ p, (m.near x (way c.worth false)).list = [p] ∧ m.stands c.worthRests c.worthSets 7 p v = true
  | [], _, _, _, _, _, h => by simp at h
  | (y, w) :: l, n, h, i, x, v, g => by
    change andb _ (andb _ (andb _ (c.each m its l (n + 1)))) = true at h
    simp only [andb_iff] at h
    cases i with
    | zero => simp at g; obtain ⟨rfl, rfl⟩ := g; exact ⟨h.1, only_one h.2.1, only_one h.2.2.1⟩
    | succ i =>
      have := each_told c its l (n + 1) h.2.2.2 i x v (by simpa using g)
      rwa [Nat.add_right_comm, Nat.add_assoc] at this
/-- What the kernel is to run for the bytes that are written, and what is so then: the file falls under what is said of it, and has these bytes and no other. -/
theorem has_bytes_told (s : m.wellFormed = true) {c : ByteLayout} {file : Nat} {says : Cond} {l : List (Nat × Nat)} (h : hasBytes m c file says l = true) :
    says.holds m.world [] file ∧ c.told m.world file (l.map (·.2)) := by
  simp only [hasBytes, andb_iff] at h
  obtain ⟨t, ⟨f, g⟩, n, e⟩ := h
  refine ⟨(check_iff s says f [] file (there_known t)).1 g, ?_⟩
  have e := each_told c _ l 0 e
  have n : (m.near file (way c.within true)).list.length = l.length := by
    have := Nat.eq_of_beq_eq_true n; rwa [Row.count_filter, List.filter_eq_self.2 (fun _ _ => rfl)] at this
  have pick {i x : Nat} (h : (l.map (·.1))[i]? = some x) : ∃ v, l[i]? = some (x, v) := by
    rw [List.getElem?_map] at h
    cases g : l[i]? with
    | none => rw [g] at h; cases h
    | some a => rw [g] at h; cases h; exact ⟨a.2, rfl⟩
  have one : (l.map (·.1)).Nodup := by
    refine List.pairwise_iff_getElem.2 fun i j hi hj ij h => ?_
    obtain ⟨x, hx⟩ : ∃ x, (l.map (·.1))[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
    obtain ⟨_, a⟩ := pick ((List.getElem?_eq_getElem hi).trans ((congrArg some h).trans ((List.getElem?_eq_getElem hj).symm.trans hx)))
    obtain ⟨_, b⟩ := pick hx
    obtain ⟨p, a1, a2⟩ := (e i x _ a).2.1
    obtain ⟨q, b1, b2⟩ := (e j x _ b).2.1
    rw [a1] at b1; cases b1
    have := stands_one _ _ _ _ _ _ a2 b2
    omega
  have sub : ∀ x ∈ l.map (·.1), x ∈ (m.near file (way c.within true)).list := by
    intro x hx
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
    obtain ⟨v, hv⟩ := pick hi
    exact ((near_ordered s _ _).2 x).1 (e i x v hv).1
  refine ⟨l.map (·.1), (List.length_map _).trans (List.length_map _).symm, one, fun x => ?_, fun i x v hx hv => ?_⟩
  · refine (back s c.within file x).symm.trans ⟨fun h => ?_, sub x⟩
    refine Classical.byContradiction fun no => ?_
    have := short (x :: l.map (·.1)) _ (List.nodup_cons.2 ⟨no, one⟩) fun y hy => (List.mem_cons.1 hy).elim (fun a => a ▸ h) (sub y)
    rw [n] at this
    have more : (x :: l.map (·.1)).length = l.length + 1 := congrArg (· + 1) (List.length_map _)
    exact Nat.not_succ_le_self _ (more ▸ this)
  · obtain ⟨w, g⟩ := pick hx
    rw [List.getElem?_map, g] at hv
    cases hv
    obtain ⟨_, ⟨p, a, b⟩, q, c', d⟩ := e i x _ g
    rw [Nat.zero_add] at b
    refine ⟨⟨p, fun y => ?_, stands_told _ _ _ _ _ b⟩, q, fun y => ?_, stands_told _ _ _ _ _ d⟩
    · change y ∈ (m.near x (way c.at' false)).list ↔ _; rw [a]; exact List.mem_singleton
    · change y ∈ (m.near x (way c.worth false)).list ↔ _; rw [c']; exact List.mem_singleton

end Cscl.Decide
