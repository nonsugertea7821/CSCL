import Evidence.Model.Decider
import Meaning.Element

/-! What a law says as Lean reads it, and as the kernel is given it to run: that the two are the same. The world is the one outside, of which nothing is
known but what is said of it. -/

set_option autoImplicit false

namespace Cscl.Decide

/-- The world outside: the things are of the kinds they are declared of, and the lines are the morphisms. Each is found by the digits of its number: so to find
one takes as many steps as the number has digits, and not as many as there are morphisms. -/
def outside (lines : Trie (Element → Element → Prop)) : World where
  U := Element
  kind := objectOf
  num := Element.number
  line r := (lines.get r).getD fun _ _ => False

variable (W : World)

/-- Of what is told by numbers the ends are told too: that these are numbers. -/
def World.told (r : Rel) (u : Bool) (x y : W.U) : Prop :=
  let on (x y : W.U) : Prop := match r with
    | .line r => W.line r x y
    | .next => (W.kind x = none ∧ W.kind y = none) ∧ ∃ n, x = W.num n ∧ y = W.num (n + 1)
    | .below => (W.kind x = none ∧ W.kind y = none) ∧ ∃ m n, x = W.num m ∧ y = W.num n ∧ m < n
  match u with | false => on x y | true => on y x
/-- There are so many: a few are named, many are taken as a list. -/
def some' {A : Type} (p : A → Prop) : Nat → Prop
  | 1 => ∃ a, p a
  | 2 => ∃ a b, (p a ∧ p b) ∧ a ≠ b
  | 3 => ∃ a b c, ((((p a ∧ p b) ∧ p c) ∧ a ≠ b) ∧ a ≠ c) ∧ b ≠ c
  | 4 => ∃ a b c d, ((((((((p a ∧ p b) ∧ p c) ∧ p d) ∧ a ≠ b) ∧ a ≠ c) ∧ a ≠ d) ∧ b ≠ c) ∧ b ≠ d) ∧ c ≠ d
  | n => ∃ l : List A, l.length = n ∧ l.Nodup ∧ ∀ y ∈ l, p y
/-- There are no more. -/
def few' {A : Type} (p : A → Prop) : Nat → Prop
  | 0 => ¬ ∃ a, p a
  | 1 => ∀ a b, p a → p b → a = b
  | 2 => ∀ a b c, p a → p b → p c → (a = b ∨ a = c) ∨ b = c
  | 3 => ∀ a b c d, p a → p b → p c → p d → ((((a = b ∨ a = c) ∨ a = d) ∨ b = c) ∨ b = d) ∨ c = d
  | n => ¬ ∃ l : List A, l.length = n + 1 ∧ l.Nodup ∧ ∀ y ∈ l, p y
/-- It is told by the recursor itself: the kernel unfolds it for each law, and that takes less than what Lean makes of equations. -/
noncomputable def Cond.said (c : Cond) : List W.U → W.U → Prop :=
  Cond.rec (motive := fun _ => List W.U → W.U → Prop)
    (fun _ _ => True)
    (fun k _ x => W.kind x = k)
    (fun _ _ a b o x => a o x ∧ b o x)
    (fun n r u _ c o x => some' (fun y => W.told r u x y ∧ c (x :: o) y) n)
    (fun n r u _ c o x => few' (fun y => W.told r u x y ∧ c (x :: o) y) n)
    (fun few n r u s v k c _ o x => (Cond.beside few n r u s v k c).holds W o x)
    (fun yes r u k o x => match (x :: o)[k]? with
      | some y => (match yes with | true => W.told r u x y | false => ¬ W.told r u x y)
      | none => False)
    (fun yes r u n _ x => match yes with | true => W.told r u x (W.num n) | false => ¬ W.told r u x (W.num n)) c

theorem some_iff {A : Type} (p : A → Prop) (n : Nat) : some' p n ↔ ∃ l : List A, l.length = n ∧ l.Nodup ∧ ∀ y ∈ l, p y := by
  match n with
  | 0 => exact Iff.rfl
  | 1 => exact ⟨fun ⟨a, h⟩ => ⟨[a], by simp [h]⟩, fun ⟨l, e, _, h⟩ => by match l, e with | [a], _ => exact ⟨a, h a (by simp)⟩⟩
  | 2 => exact ⟨fun ⟨a, b, h⟩ => ⟨[a, b], by simp [h]⟩, fun ⟨l, e, n, h⟩ => by match l, e with | [a, b], _ => simp at n h; exact ⟨a, b, by simp [n, h]⟩⟩
  | 3 => exact ⟨fun ⟨a, b, c, h⟩ => ⟨[a, b, c], by simp [h]⟩, fun ⟨l, e, n, h⟩ => by match l, e with | [a, b, c], _ => simp at n h; exact ⟨a, b, c, by simp [n, h]⟩⟩
  | 4 => exact ⟨fun ⟨a, b, c, d, h⟩ => ⟨[a, b, c, d], by simp [h]⟩, fun ⟨l, e, n, h⟩ => by match l, e with | [a, b, c, d], _ => simp at n h; exact ⟨a, b, c, d, by simp [n, h]⟩⟩
  | _ + 5 => exact Iff.rfl
theorem few_iff {A : Type} (p : A → Prop) (n : Nat) : few' p n ↔ ¬ ∃ l : List A, l.length = n + 1 ∧ l.Nodup ∧ ∀ y ∈ l, p y := by
  rw [← some_iff]
  match n with
  | 0 => exact Iff.rfl
  | 1 => exact ⟨fun h ⟨a, b, ⟨x, y⟩, n⟩ => n (h a b x y), fun h a b x y => Classical.byContradiction fun n => h ⟨a, b, ⟨x, y⟩, n⟩⟩
  | 2 =>
    constructor
    · rintro h ⟨a, b, c, h'⟩; have := h a b c; simp_all
    · intro h a b c x y z; refine Classical.byContradiction fun n => h ⟨a, b, c, ?_⟩; simp at n; simp [n, x, y, z]
  | 3 =>
    constructor
    · rintro h ⟨a, b, c, d, h'⟩; have := h a b c d; simp_all
    · intro h a b c d x y z w; refine Classical.byContradiction fun n => h ⟨a, b, c, d, ?_⟩; simp at n; simp [n, x, y, z, w]
  | _ + 4 => exact Iff.rfl

/-- In a world where each number is of no kind, to tell of the ends is to tell nothing more. -/
theorem told_iff (num : ∀ n, W.kind (W.num n) = none) (r : Rel) (u : Bool) (x y : W.U) : W.told r u x y ↔ W.holds r u x y := by
  cases r <;> cases u
  all_goals first
    | exact Iff.rfl
    | exact ⟨fun h => h.2, fun h => ⟨by obtain ⟨n, a, b⟩ := h; subst a; subst b; exact ⟨num _, num _⟩, h⟩⟩
    | exact ⟨fun h => h.2, fun h => ⟨by obtain ⟨m, n, a, b, _⟩ := h; subst a; subst b; exact ⟨num _, num _⟩, h⟩⟩
theorem said_iff (num : ∀ n, W.kind (W.num n) = none) : ∀ (c : Cond) (o : List W.U) (x : W.U), c.said W o x ↔ c.holds W o x
  | .top, _, _ | .kind _, _, _ | .beside .., _, _ => Iff.rfl
  | .both a b, o, x => and_congr (said_iff num a o x) (said_iff num b o x)
  | .least n r u c, o, x =>
    (some_iff _ n).trans (exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun y => forall_congr' fun _ => and_congr (told_iff W num r u x y) (said_iff num c (x :: o) y))
  | .most n r u c, o, x =>
    (few_iff _ n).trans (not_congr (exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun y => forall_congr' fun _ => and_congr (told_iff W num r u x y) (said_iff num c (x :: o) y)))
  | .tie yes r u k, o, x => by
    simp only [Cond.said, Cond.holds]
    cases (x :: o)[k]? with
    | none => simp
    | some y => cases yes <;> simp [told_iff W num]
  | .lit yes r u n, o, x => by cases yes <;> simp [Cond.said, Cond.holds, told_iff W num]

noncomputable section
def Bool.toDigit (u : Bool) : Nat := Bool.rec 0 1 u
/-- All that it says, one beside the other. What is looked for from near by is looked for like all else. -/
def Cond.parts (c : Cond) : List Cond := Cond.rec [] (fun k => [.kind k]) (fun _ _ a b => List.rec b (fun c _ l => c :: l) a) (fun n r u c _ => [.least n r u c])
  (fun n r u c _ => [.most n r u c]) (fun few n r u s v k c _ => [Bool.rec (.least n r u (.both (.tie true s v (Nat.succ k)) c)) (.most n r u (.both (.tie true s v (Nat.succ k)) c)) few])
  (fun yes r u k => [.tie yes r u k]) (fun yes r u n => [.lit yes r u n]) c
/-- All that one part says but for what it says of the other end, in numbers. -/
def Cond.key (c : Cond) : List Nat :=
  let rel (r : Rel) (l : List Nat) : List Nat := Rel.rec (fun r => 0 :: r :: l) (1 :: l) (2 :: l) r
  Cond.rec [0] (fun k => Option.rec [1] (fun k => [2, k]) k) (fun _ _ _ _ => [3]) (fun n r u _ _ => 4 :: n :: Bool.toDigit u :: rel r []) (fun n r u _ _ => 5 :: n :: Bool.toDigit u :: rel r [])
    (fun _ _ _ _ _ _ _ _ _ => [6]) (fun yes r u k => 7 :: k :: Bool.toDigit u :: Bool.toDigit yes :: rel r []) (fun yes r u n => 8 :: n :: Bool.toDigit u :: Bool.toDigit yes :: rel r []) c
/-- What it says of the other end. -/
def Cond.inner (c : Cond) : Cond := Cond.rec .top (fun _ => .top) (fun _ _ _ _ => .top) (fun _ _ _ c _ => c) (fun _ _ _ c _ => c) (fun _ _ _ _ _ _ _ _ _ => .top) (fun _ _ _ _ => .top) (fun _ _ _ _ => .top) c
def sameList (a : List Nat) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun b => List.rec true (fun _ _ _ => false) b) (fun x _ rest b => List.rec false (fun y l _ => andb (Nat.beq x y) (rest l)) b) a
/-- Is it told by its parts alone? -/
def Cond.single (c : Cond) : Bool := Cond.rec false (fun _ => true) (fun _ _ _ _ => false) (fun _ _ _ _ _ => true) (fun _ _ _ _ _ => true) (fun _ _ _ _ _ _ _ _ _ => false) (fun _ _ _ _ => true) (fun _ _ _ _ => true) c
/-- Do they say the same? -/
def Cond.sameBy (near : Cond → Cond → Bool) (a b : Cond) : Bool := andb (sameList a.key b.key) (andb a.single (near a.inner b.inner))
/-- The first of them that is so, taken out: what is left. -/
def take (f : Cond → Bool) (l : List Cond) : Option (List Cond) :=
  List.rec none (fun c l rest => choose (f c) (some l) (Option.rec none (fun k => some (c :: k)) rest)) l
/-- Has each of the ones its own among the others, and is none left over? So each is compared once: to look from both sides would take twice as long at each depth. -/
def paired (near : Cond → Cond → Bool) (k : List Cond) : List Cond → Bool :=
  List.rec (motive := fun _ => List Cond → Bool) (fun l => List.rec true (fun _ _ _ => false) l) (fun c _ rest l => Option.rec false rest (take (near c) l)) k
/-- Do they say the same, but for the order? It is looked no deeper than so many steps. -/
def alike (n : Nat) : Cond → Cond → Bool :=
  Nat.rec (motive := fun _ => Cond → Cond → Bool) (fun _ _ => false) (fun _ near a b => paired (Cond.sameBy near) a.parts b.parts) n
end
/-- How deep it goes. -/
def Cond.depth : Cond → Nat
  | .both a b => max a.depth b.depth
  | .least _ _ _ c | .most _ _ _ c | .beside _ _ _ _ _ _ _ c => c.depth + 1
  | _ => 1

theorem parts_both (a b : Cond) : (Cond.both a b).parts = a.parts ++ b.parts := by
  change (List.rec b.parts (fun c _ l => c :: l) a.parts : List Cond) = _
  induction a.parts with
  | nil => rfl
  | cons c l ih => exact congrArg (c :: ·) ih
theorem parts_iff : ∀ (c : Cond) (o : List W.U) (x : W.U), c.holds W o x ↔ ∀ d ∈ c.parts, d.holds W o x
  | .both a b, o, x => by rw [parts_both]; simp only [Cond.holds, List.mem_append, parts_iff a, parts_iff b, or_imp, forall_and]
  | .top, o, x => by simp [Cond.holds, Cond.parts]
  | .beside few n r u s v k c, o, x => by cases few <;> simp [Cond.holds, Cond.parts, and_left_comm]
  | .kind _, o, x | .least .., o, x | .most .., o, x | .tie .., o, x | .lit .., o, x => by simp [Cond.parts]
theorem sameList_eq : ∀ (a b : List Nat), sameList a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => nomatch h
  | x :: a, y :: b, h => by
    have h := (andb_iff _ _).1 (show andb (Nat.beq x y) (sameList a b) = true from h)
    rw [Nat.eq_of_beq_eq_true h.1, sameList_eq a b h.2]
theorem same_iff_by {near : Cond → Cond → Bool} (h : ∀ a b, near a b = true → ∀ (o : List W.U) (x : W.U), a.holds W o x ↔ b.holds W o x) (a b : Cond)
    (e : a.sameBy near b = true) (o : List W.U) (x : W.U) : a.holds W o x ↔ b.holds W o x := by
  simp only [Cond.sameBy, andb_iff] at e
  obtain ⟨k, i, l⟩ := e
  have k := sameList_eq _ _ k
  have h := h _ _ l
  clear l
  cases a with
  | top | both | beside => cases i
  | kind a => cases b with
    | kind b => cases a <;> cases b <;> simp [Cond.key] at k <;> simp [k]
    | _ => cases a <;> simp [Cond.key] at k
  | least n r u c => cases b with
    | least m s v d => cases r <;> cases s <;> cases u <;> cases v <;> simp [Cond.key, Bool.toDigit] at k <;> simp only [k] <;> simp only [Cond.inner] at h <;> simp only [Cond.holds, h]
    | kind b => cases b <;> simp [Cond.key] at k
    | _ => simp [Cond.key] at k
  | most n r u c => cases b with
    | most m s v d => cases r <;> cases s <;> cases u <;> cases v <;> simp [Cond.key, Bool.toDigit] at k <;> simp only [k] <;> simp only [Cond.inner] at h <;> simp only [Cond.holds, h]
    | kind b => cases b <;> simp [Cond.key] at k
    | _ => simp [Cond.key] at k
  | tie y r u n => cases b with
    | tie z s v m => cases r <;> cases s <;> cases u <;> cases v <;> cases y <;> cases z <;> simp [Cond.key, Bool.toDigit] at k <;> simp only [k]
    | kind b => cases b <;> simp [Cond.key] at k
    | _ => simp [Cond.key] at k
  | lit y r u n => cases b with
    | lit z s v m => cases r <;> cases s <;> cases u <;> cases v <;> cases y <;> cases z <;> simp [Cond.key, Bool.toDigit] at k <;> simp only [k]
    | kind b => cases b <;> simp [Cond.key] at k
    | _ => simp [Cond.key] at k
theorem take_iff (f : Cond → Bool) (p : Cond → Prop) : ∀ (l k : List Cond), take f l = some k → ∃ c, f c = true ∧ ((∀ d ∈ l, p d) ↔ p c ∧ ∀ d ∈ k, p d)
  | [], _, h => nomatch h
  | c :: l, k, h => by
    change choose (f c) (some l) (Option.rec none (fun k => some (c :: k)) (take f l) : Option (List Cond)) = some k at h
    cases e : f c with
    | true => rw [e] at h; cases h; exact ⟨c, e, List.forall_mem_cons⟩
    | false =>
      rw [e] at h
      cases g : take f l with
      | none => rw [g] at h; cases h
      | some k' =>
        rw [g] at h; cases h
        obtain ⟨d, a, b⟩ := take_iff f p l k' g
        exact ⟨d, a, by rw [List.forall_mem_cons, List.forall_mem_cons, b]; exact and_left_comm⟩
theorem paired_iff (near : Cond → Cond → Bool) (p : Cond → Prop) (h : ∀ a b, near a b = true → (p a ↔ p b)) : ∀ (k l : List Cond), paired near k l = true →
    ((∀ d ∈ k, p d) ↔ ∀ d ∈ l, p d)
  | [], [], _ => Iff.rfl
  | [], _ :: _, e => nomatch e
  | c :: k, l, e => by
    change (Option.rec false (paired near k) (take (near c) l) : Bool) = true at e
    cases g : take (near c) l with
    | none => rw [g] at e; cases e
    | some l' =>
      rw [g] at e
      obtain ⟨d, a, b⟩ := take_iff _ p l l' g
      rw [List.forall_mem_cons, b, h c d a, paired_iff near p h k l' e]
theorem alike_iff : ∀ (n : Nat) (a b : Cond), alike n a b = true → ∀ (o : List W.U) (x : W.U), a.holds W o x ↔ b.holds W o x
  | 0, _, _, h, _, _ => nomatch h
  | n + 1, a, b, h, o, x => by
    rw [parts_iff W a, parts_iff W b]
    exact paired_iff _ (fun c => c.holds W o x) (fun c d e => same_iff_by W (alike_iff n) c d e o x) _ _ h

/-- What the ends of a morphism are is what the kernel looks for there. -/
theorem ends_same (n : Nat) {lines : Trie (Element → Element → Prop)} (line : Element → Element → Prop) (a b s t : Cond) (h : andb (alike n s a) (alike n t b) = true)
    (e : ∀ x y, line x y → s.said (outside lines) [] x ∧ t.said (outside lines) [] y) (x y : Element) (l : line x y) :
    a.holds (outside lines) [] x ∧ b.holds (outside lines) [] y := by
  rw [andb_iff] at h
  have num (k : Nat) : (outside lines).kind ((outside lines).num k) = none := rfl
  exact ⟨(alike_iff (outside lines) _ _ _ h.1 [] x).1 ((said_iff _ num s [] x).1 (e x y l).1), (alike_iff (outside lines) _ _ _ h.2 [] y).1 ((said_iff _ num t [] y).1 (e x y l).2)⟩

/-- What the words and the marks of the grammar mean. It is told by the dictionary, by nothing here. -/
structure Meaning (A : Type) where
  object : Nat → A → Prop
  number : A → Prop
  successor : A → A → Prop
  magnitude : A → A → Prop
  all : (A → Prop) → (A → Prop) → Prop
  some : (A → Prop) → (A → Prop) → Prop
  not : Prop → Prop
  differentia : Prop → Prop → Prop
  least : Nat → (A → Prop) → Prop
  most : Nat → (A → Prop) → Prop
  along : (A → A → Prop) → A → A → Prop
  against : (A → A → Prop) → A → A → Prop
def World.object (n : Nat) (x : W.U) : Prop := W.kind x = Option.some n
def World.number (x : W.U) : Prop := W.kind x = none
def World.successor (x y : W.U) : Prop := ∃ n, x = W.num n ∧ y = W.num (n + 1)
def World.magnitude (x y : W.U) : Prop := ∃ m n, x = W.num m ∧ y = W.num n ∧ m < n
/-- That of which it is proved below that it agrees with what is run. A dictionary that ties a word to something else is refused by the kernel. -/
def Meaning.proved : Meaning W.U := ⟨W.object, W.number, W.successor, W.magnitude, Every, Exist, Not, And, NoFewer, NoMore, Along, Against⟩

variable {W : World}
def Meaning.line (d : Meaning W.U) (r : Rel) (u : Bool) : W.U → W.U → Prop :=
  let numbers (l : W.U → W.U → Prop) (x y : W.U) : Prop := d.differentia (d.differentia (d.number x) (d.number y)) (l x y)
  let l := match r with | .line r => W.line r | .next => numbers d.successor | .below => numbers d.magnitude
  match u with | false => d.along l | true => d.against l
/-- What a concept means, word by word as the dictionary has it. -/
def Cond.denotation (d : Meaning W.U) : Cond → List W.U → W.U → Prop
  | .top, _, _ => True
  | .kind none, _, x => d.number x
  | .kind (some n), _, x => d.object n x
  | .both a b, o, x => d.differentia (a.denotation d o x) (b.denotation d o x)
  | .least n r u c, o, x => d.least n fun y => d.differentia (d.line r u x y) (c.denotation d (x :: o) y)
  | .most n r u c, o, x => d.most n fun y => d.differentia (d.line r u x y) (c.denotation d (x :: o) y)
  | .beside few n r u s v k c, o, x => (Cond.beside few n r u s v k c).holds W o x
  | .tie yes r u k, o, x => match (x :: o)[k]? with
    | some y => (match yes with | true => d.line r u x y | false => d.not (d.line r u x y))
    | none => False
  | .lit yes r u n, _, x => match yes with | true => d.line r u x (W.num n) | false => d.not (d.line r u x (W.num n))

section
variable (num : ∀ n, W.kind (W.num n) = none)
include num
theorem line_iff (r : Rel) (u : Bool) (x y : W.U) : (Meaning.proved W).line r u x y ↔ W.holds r u x y :=
  Iff.trans (by cases r <;> cases u <;> exact Iff.rfl) (told_iff W num r u x y)
theorem denotation_iff : ∀ (c : Cond) (o : List W.U) (x : W.U), c.denotation (Meaning.proved W) o x ↔ c.holds W o x
  | .top, _, _ | .kind none, _, _ | .kind (some _), _, _ | .beside .., _, _ => Iff.rfl
  | .both a b, o, x => and_congr (denotation_iff a o x) (denotation_iff b o x)
  | .least n r u c, o, x =>
    exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun y => forall_congr' fun _ => and_congr (line_iff num r u x y) (denotation_iff c (x :: o) y)
  | .most n r u c, o, x =>
    not_congr (exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun y => forall_congr' fun _ => and_congr (line_iff num r u x y) (denotation_iff c (x :: o) y))
  | .tie yes r u k, o, x => by
    have each (z : Option W.U) : (match z with
          | some y => (match yes with | true => (Meaning.proved W).line r u x y | false => (Meaning.proved W).not ((Meaning.proved W).line r u x y))
          | none => False) ↔ ∃ y, z = some y ∧ (W.holds r u x y ↔ yes = true) := by
      cases z with
      | none => exact ⟨False.elim, fun ⟨_, h, _⟩ => nomatch h⟩
      | some y =>
        have e := line_iff num r u x y
        refine Iff.trans ?_ (show (W.holds r u x y ↔ yes = true) ↔ _ from ⟨fun h => ⟨y, rfl, h⟩, fun ⟨z, a, h⟩ => by cases a; exact h⟩)
        cases yes with
        | true => exact e.trans ⟨fun h => ⟨fun _ => rfl, fun _ => h⟩, fun h => h.2 rfl⟩
        | false => exact (not_congr e).trans ⟨fun h => ⟨fun k => absurd k h, fun k => nomatch k⟩, fun h k => nomatch h.1 k⟩
    exact each _
  | .lit yes r u n, o, x => by
    have e := line_iff num r u x (W.num n)
    cases yes with
    | true => exact e.trans ⟨fun h => ⟨fun _ => rfl, fun _ => h⟩, fun h => h.2 rfl⟩
    | false => exact (not_congr e).trans ⟨fun h => ⟨fun k => absurd k h, fun k => nomatch k⟩, fun h k => nomatch h.1 k⟩
theorem said_denotation (c : Cond) (x : W.U) : c.said W [] x ↔ c.denotation (Meaning.proved W) [] x := (said_iff W num c [] x).trans (denotation_iff num c [] x).symm
/-- A law as it was translated says what the dictionary means by its words. -/
theorem all_denotation (s t : Cond) : (∀ x, s.said W [] x → t.said W [] x) ↔
    (Meaning.proved W).all (s.denotation (Meaning.proved W) []) (t.denotation (Meaning.proved W) []) :=
  forall_congr' fun x => imp_congr (said_denotation num s x) (said_denotation num t x)
theorem some_denotation (s t : Cond) : (∃ x, s.said W [] x ∧ t.said W [] x) ↔
    (Meaning.proved W).some (s.denotation (Meaning.proved W) []) (t.denotation (Meaning.proved W) []) :=
  exists_congr fun x => and_congr (said_denotation num s x) (said_denotation num t x)
theorem alike_denotation {n : Nat} {a c : Cond} (h : alike n a c = true) (x : W.U) : a.denotation (Meaning.proved W) [] x ↔ c.holds W [] x :=
  (denotation_iff num a [] x).trans (alike_iff W n a c h [] x)
/-- What was run of a law is what the dictionary means by it; where there is a case, so is that there is one. -/
theorem all_told (n : Nat) (kind : Option Nat) (l : Law) (s t : Cond) (h : andb (alike n s (.both (.kind kind) l.subject)) (alike n t (.both (.kind kind) l.says)) = true)
    (told : l.told W kind) : (Meaning.proved W).all (s.denotation (Meaning.proved W) []) (t.denotation (Meaning.proved W) []) ∧
      (l.case.isSome = true → (Meaning.proved W).some (s.denotation (Meaning.proved W) []) (t.denotation (Meaning.proved W) [])) := by
  rw [andb_iff] at h
  have each (x : W.U) (k : W.kind x = kind) (a : l.subject.holds W [] x) := (alike_denotation num h.2 x).2 ⟨k, told.1 x k a⟩
  exact ⟨fun x a => have a := (alike_denotation num h.1 x).1 a; each x a.1 a.2, fun c => let ⟨x, k, a⟩ := told.2 c; ⟨x, (alike_denotation num h.1 x).2 ⟨k, a⟩, each x k a⟩⟩
/-- A law that says that there is one: it is run as one whose case that is. -/
theorem some_told (n : Nat) (kind : Option Nat) (a b s t : Cond) (x : Nat) (h : andb (alike n s (.both (.kind kind) a)) (alike n t (.both (.kind kind) b)) = true)
    (told : (Law.mk (.both a b) .top (some x)).told W kind) : (Meaning.proved W).some (s.denotation (Meaning.proved W) []) (t.denotation (Meaning.proved W) []) := by
  rw [andb_iff] at h
  let ⟨x, k, a, b⟩ := told.2 rfl
  exact ⟨x, (alike_denotation num h.1 x).2 ⟨k, a⟩, (alike_denotation num h.2 x).2 ⟨k, b⟩⟩
theorem word_told (n : Nat) (c s : Cond) (h : alike n s c = true) (x : W.U) (k : c.holds W [] x) : s.denotation (Meaning.proved W) [] x := (alike_denotation num h x).2 k
end
theorem outside_num (lines : Trie (Element → Element → Prop)) (n : Nat) : (outside lines).kind ((outside lines).num n) = none := rfl
theorem model_num (m : Model) (n : Nat) : m.world.kind (m.world.num n) = none := by
  classical exact ite_eq_left ((number_iff _).2 (by change (2 * n + 1) % 2 = 1; omega))
/-- One of the many that are run in one theorem. -/
theorem told_kind {kinds : Trie (List Law)} {numbers : List Law} (h : (∀ k l, kinds.get k = some l → ∀ p ∈ l, p.told W (some k)) ∧ ∀ p ∈ numbers, p.told W none)
    (k i : Nat) (l : List Law) (p : Law) (e : kinds.get k = some l) (m : l[i]? = some p) : p.told W (some k) := h.1 k l e p (List.mem_of_getElem? m)
theorem told_number {kinds : Trie (List Law)} {numbers : List Law} (h : (∀ k l, kinds.get k = some l → ∀ p ∈ l, p.told W (some k)) ∧ ∀ p ∈ numbers, p.told W none)
    (i : Nat) (p : Law) (m : numbers[i]? = some p) : p.told W none := h.2 p (List.mem_of_getElem? m)

end Cscl.Decide
