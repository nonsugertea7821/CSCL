import Evidence.Model.Equator

/-! That there is nothing of a kind: a proof in the form of a tableau, which the kernel runs, and that what is refuted so is not there. What is told of some
things is gone on from, by the laws, until on each way something is told that cannot be. -/

set_option autoImplicit false

namespace Cscl.Decide

/-- What is told of the things that are spoken of, each known by a number: that one falls under a concept or does not, that a line is there or is not, and which number one is. -/
inductive Fact where
  | falls (yes : Bool) (o : List Nat) (x : Nat) (c : Cond)
  | line (yes : Bool) (r : Rel) (a b : Nat)
  | value (x n : Nat)
/-- A tableau. What is told is known by its place in the list, the last first; `n` is a thing not spoken of before. -/
inductive Tableau where
  /-- These two cannot both be. -/
  | closed (i j : Nat)
  /-- Either the law does not bear on it, or what it says is so. -/
  | law (k x : Nat) (p q : Tableau)
  | cut (o : List Nat) (x : Nat) (c : Cond) (p q : Tableau)
  /-- One of the two is not so. -/
  | fork (i : Nat) (p q : Tableau)
  /-- What is told is told in its parts, or of a thing that has to be there. -/
  | part (i n : Nat) (p : Tableau)
  /-- There is none such, and there is a line to this: so it is not such. -/
  | lacks (i j : Nat) (p : Tableau)
  /-- There is one at most: so the two are one. -/
  | one (i j k j' k' : Nat) (p : Tableau)
  | ends (i k : Nat) (p : Tableau)
  /-- Two that are the same number are one. -/
  | equal (i j : Nat) (p : Tableau)

def sameRel : Rel → Rel → Bool
  | .line a, .line b => Nat.beq a b | .next, .next => true | .below, .below => true | _, _ => false
def sameBool : Bool → Bool → Bool
  | true, b => b | false, b => !b
def sameKind : Option Nat → Option Nat → Bool
  | none, none => true | some a, some b => Nat.beq a b | _, _ => false
def sameCond : Cond → Cond → Bool
  | .top, .top => true
  | .kind a, .kind b => sameKind a b
  | .both a b, .both c d => sameCond a c && sameCond b d
  | .least n r u c, .least m s v d => Nat.beq n m && sameRel r s && sameBool u v && sameCond c d
  | .most n r u c, .most m s v d => Nat.beq n m && sameRel r s && sameBool u v && sameCond c d
  | .tie y r u k, .tie z s v l => sameBool y z && sameRel r s && sameBool u v && Nat.beq k l
  | .lit y r u k, .lit z s v l => sameBool y z && sameRel r s && sameBool u v && Nat.beq k l
  | _, _ => false
def sameNodes : List Nat → List Nat → Bool
  | [], [] => true | a :: l, b :: m => Nat.beq a b && sameNodes l m | _, _ => false
/-- Does it speak of no more than so many of the things further out? -/
def Cond.within : Nat → Cond → Bool
  | _, .top | _, .kind _ | _, .lit .. => true
  | d, .both a b => a.within d && b.within d
  | d, .least _ _ _ c | d, .most _ _ _ c => c.within (d + 1)
  | d, .tie _ _ _ k => Nat.ble k d
  | _, .beside .. => false
/-- Of those further out only as many as are spoken of: so what is told of the same things is the same. -/
def Cond.trim (c : Cond) (o : List Nat) : Nat → Nat → List Nat
  | 0, _ => o
  | n + 1, d => match c.within d with | true => o.take d | false => c.trim o n (d + 1)
def Fact.of (yes : Bool) (o : List Nat) (x : Nat) (c : Cond) : Fact := .falls yes (c.trim o 5 0) x c

def Fact.before (n : Nat) : Fact → Bool
  | .falls _ o x _ => Nat.blt x n && o.all (Nat.blt · n)
  | .line _ _ a b => Nat.blt a n && Nat.blt b n
  | .value x _ => Nat.blt x n
def renamed (a b x : Nat) : Nat := match Nat.beq x a with | true => b | false => x
def Fact.rename (a b : Nat) : Fact → Fact
  | .falls y o x c => .falls y (o.map (renamed a b)) (renamed a b x) c
  | .line y r x z => .line y r (renamed a b x) (renamed a b z)
  | .value x n => .value (renamed a b x) n
def Fact.along (yes : Bool) (r : Rel) (u : Bool) (x y : Nat) : Fact := match u with | false => .line yes r x y | true => .line yes r y x
/-- Can they not both be? -/
def Fact.excludes : Fact → Fact → Bool
  | .falls false _ _ .top, _ => true
  | .falls true o x c, .falls false p y d => Nat.beq x y && sameNodes o p && sameCond c d || (match c, d with | .kind a, .kind b => Nat.beq x y && sameKind a b | _, _ => false)
  | .falls true _ x (.kind a), .falls true _ y (.kind b) => Nat.beq x y && !sameKind a b
  | .falls true o x (.most 0 r u c), .falls true p y (.least (_ + 1) s v d) => Nat.beq x y && sameNodes o p && sameRel r s && sameBool u v && sameCond c d
  | .line true r a b, .line false s c d => sameRel r s && Nat.beq a c && Nat.beq b d
  | .value x n, .value y m => Nat.beq x y && !Nat.beq n m
  | .value x _, .falls true _ y (.kind (some _)) => Nat.beq x y
  | .value x _, .falls false _ y (.kind none) => Nat.beq x y
  | _, _ => false
/-- The other end of a line that starts at `x`, read so. -/
def Fact.reaches (r : Rel) (u : Bool) (x : Nat) : Fact → Option Nat
  | .line true s a b => match sameRel r s, u with
    | true, false => match Nat.beq a x with | true => some b | false => none
    | true, true => match Nat.beq b x with | true => some a | false => none
    | _, _ => none
  | _ => none
/-- The same told of the same thing. -/
def Fact.alike : Fact → Fact → Bool
  | .falls yes o x c, .falls yes' p y d => yes == yes' && Nat.beq x y && sameNodes o p && sameCond c d
  | _, _ => false
def Fact.isSo (o : List Nat) (x : Nat) (c : Cond) : Fact → Bool
  | .falls true p y d => Nat.beq x y && sameNodes o p && sameCond c d
  | _ => false
/-- What a fact is told in; `n` is a thing that is not spoken of yet. -/
def Fact.parts (n : Nat) : Fact → List Fact
  | .falls true o x (.both a b) => [.of true o x a, .of true o x b]
  | .falls yes o x (.tie y r u k) => match (x :: o)[k]? with | some z => [.along (sameBool yes y) r u x z] | none => []
  | .falls yes _ x (.lit y r u m) => [.value n m, .along (sameBool yes y) r u x n]
  | .falls true o x (.least (_ + 1) r u c) | .falls false o x (.most _ r u c) => [.along true r u x n, .of true (x :: o) n c]
  | _ => []

abbrev Laws := List (Cond × Cond)
/-- Does it come on each way to what cannot be? `ends`: of each line, its number and what it goes from and to. -/
def Tableau.closes (laws : Laws) (ends : List (Nat × Cond × Cond)) : Tableau → List Fact → Bool
  | .closed i j, l => match l[i]?, l[j]? with | some f, some g => f.excludes g | _, _ => false
  | .law k x p q, l => match laws[k]? with | some (s, t) => p.closes laws ends (.of false [] x s :: l) && q.closes laws ends (.of true [] x t :: l) | none => false
  | .cut o x c p q, l => p.closes laws ends (.falls false o x c :: l) && q.closes laws ends (.falls true o x c :: l)
  | .fork i p q, l => match l[i]? with
    | some (.falls false o x (.both a b)) => p.closes laws ends (.of false o x a :: l) && q.closes laws ends (.of false o x b :: l)
    | _ => false
  | .part i n p, l => match l[i]? with | some f => l.all (Fact.before n) && p.closes laws ends (f.parts n ++ l) | none => false
  | .lacks i j p, l => match l[i]?, l[j]? with
    | some (.falls true o x (.most 0 r u c)), some g | some (.falls false o x (.least 1 r u c)), some g => match g.reaches r u x with
      | some y => p.closes laws ends (.of false (x :: o) y c :: l) | none => false
    | _, _ => false
  | .one i j k j' k' p, l => match l[i]?, l[j]?, l[k]?, l[j']?, l[k']? with
    | some (.falls true o x (.most 1 r u c)), some g, some h, some g', some h' => match g.reaches r u x, g'.reaches r u x with
      | some y, some z =>
        let o := c.trim (x :: o) 5 0
        h.isSo o y c && h'.isSo o z c && p.closes laws ends (l.map (Fact.rename z y))
      | _, _ => false
    | _, _, _, _, _ => false
  | .ends i k p, l => match l[i]?, ends[k]? with
    | some (.line true (.line r) a b), some (s, x, y) => Nat.beq r s && p.closes laws ends (.of true [] a x :: .of true [] b y :: l)
    | _, _ => false
  | .equal i j p, l => match l[i]?, l[j]? with
    | some (.value x n), some (.value y m) => Nat.beq n m && p.closes laws ends (l.map (Fact.rename y x))
    | _, _ => false

theorem sameRel_eq {a b : Rel} (h : sameRel a b = true) : a = b := by cases a <;> cases b <;> simp_all [sameRel]
theorem sameBool_eq {a b : Bool} (h : sameBool a b = true) : a = b := by cases a <;> cases b <;> simp_all [sameBool]
theorem sameKind_iff {a b : Option Nat} : sameKind a b = true ↔ a = b := by cases a <;> cases b <;> simp [sameKind]
theorem sameNodes_eq : ∀ {a b : List Nat}, sameNodes a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => nomatch h
  | x :: a, y :: b, h => by simp [sameNodes] at h; rw [h.1, sameNodes_eq h.2]
theorem sameCond_eq : ∀ {a b : Cond}, sameCond a b = true → a = b := by
  intro a
  induction a with
  | top => intro b h; cases b <;> simp_all [sameCond]
  | kind k => intro b h; cases b <;> simp_all [sameCond, sameKind_iff]
  | both a b ia ib => intro d h; cases d <;> simp [sameCond] at h; rw [ia h.1, ib h.2]
  | least n r u c i | most n r u c i => intro d h; cases d <;> simp [sameCond] at h; rw [h.1.1.1, sameRel_eq h.1.1.2, sameBool_eq h.1.2, i h.2]
  | beside => intro b h; cases b <;> simp [sameCond] at h
  | tie y r u k | lit y r u k => intro d h; cases d <;> simp [sameCond] at h; rw [sameBool_eq h.1.1.1, sameRel_eq h.1.1.2, sameBool_eq h.1.2, h.2]

variable {W : World}
theorem within_iff : ∀ (c : Cond) (d : Nat) (o p : List W.U) (x : W.U), c.within d = true → (∀ i, i < d → o[i]? = p[i]?) → (c.holds W o x ↔ c.holds W p x)
  | .top, _, _, _, _, _, _ | .kind _, _, _, _, _, _, _ | .lit .., _, _, _, _, _, _ => Iff.rfl
  | .both a b, d, o, p, x, h, e => by
    simp [Cond.within] at h; exact and_congr (within_iff a d o p x h.1 e) (within_iff b d o p x h.2 e)
  | .least n r u c, d, o, p, x, h, e => by
    have e' : ∀ i, i < d + 1 → (x :: o)[i]? = (x :: p)[i]? := fun i l => match i with | 0 => rfl | i + 1 => by simpa using e i (Nat.lt_of_succ_lt_succ l)
    exact exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun y => forall_congr' fun _ => and_congr_right fun _ => within_iff c (d + 1) _ _ y h e'
  | .most n r u c, d, o, p, x, h, e => by
    have e' : ∀ i, i < d + 1 → (x :: o)[i]? = (x :: p)[i]? := fun i l => match i with | 0 => rfl | i + 1 => by simpa using e i (Nat.lt_of_succ_lt_succ l)
    exact not_congr (exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun y => forall_congr' fun _ => and_congr_right fun _ => within_iff c (d + 1) _ _ y h e')
  | .tie yes r u k, d, o, p, x, h, e => by
    have : (x :: o)[k]? = (x :: p)[k]? := match k, h with | 0, _ => rfl | k + 1, h => by simpa using e k (by simp [Cond.within] at h; omega)
    show (∃ y, _ ∧ _) ↔ (∃ y, _ ∧ _); rw [this]
  | .beside .., _, _, _, _, h, _ => nomatch h

def told (yes : Bool) (p : Prop) : Prop := match yes with | true => p | false => ¬ p
theorem told_congr {yes : Bool} {p q : Prop} (h : p ↔ q) : told yes p ↔ told yes q := by cases yes; exact not_congr h; exact h
def Fact.holds (e : Nat → W.U) : Fact → Prop
  | .falls yes o x c => told yes (c.holds W (o.map e) (e x))
  | .line yes r a b => told yes (W.holds r false (e a) (e b))
  | .value x n => e x = W.num n
theorem trim_iff (e : Nat → W.U) (c : Cond) (o : List Nat) (x : W.U) : ∀ n d, c.holds W ((c.trim o n d).map e) x ↔ c.holds W (o.map e) x
  | 0, _ => Iff.rfl
  | n + 1, d => by
    unfold Cond.trim
    cases h : c.within d with
    | true => exact within_iff c d _ _ _ h fun i l => by simp [List.getElem?_map, l]
    | false => exact trim_iff e c o x n (d + 1)
theorem of_iff (e : Nat → W.U) (yes : Bool) (o : List Nat) (x : Nat) (c : Cond) : (Fact.of yes o x c).holds e ↔ told yes (c.holds W (o.map e) (e x)) :=
  told_congr (trim_iff e c o (e x) 5 0)
theorem along_iff (e : Nat → W.U) (yes : Bool) (r : Rel) (u : Bool) (x y : Nat) : (Fact.along yes r u x y).holds e ↔ told yes (W.holds r u (e x) (e y)) := by cases u <;> exact Iff.rfl
theorem before_holds {e e' : Nat → W.U} {n : Nat} (same : ∀ i, i < n → e i = e' i) : ∀ (f : Fact), f.before n = true → (f.holds e ↔ f.holds e')
  | .falls _ o x c, h => by
    simp [Fact.before] at h
    have : o.map e = o.map e' := List.map_congr_left fun i m => same i (h.2 i m)
    show told _ _ ↔ told _ _; rw [this, same x h.1]
  | .line _ _ a b, h => by simp [Fact.before] at h; show told _ _ ↔ told _ _; rw [same a h.1, same b h.2]
  | .value x _, h => by simp [Fact.before] at h; show _ = _ ↔ _ = _; rw [same x h]
theorem rename_holds {e : Nat → W.U} {a b : Nat} (same : e a = e b) (f : Fact) : (f.rename a b).holds e ↔ f.holds e := by
  have one (x : Nat) : e (renamed a b x) = e x := by
    unfold renamed; cases h : Nat.beq x a with
    | true => rw [Nat.eq_of_beq_eq_true h]; exact same.symm
    | false => rfl
  cases f with
  | falls _ o x c =>
    have : (o.map (renamed a b)).map e = o.map e := by rw [List.map_map]; exact List.map_congr_left fun i _ => one i
    show told _ _ ↔ told _ _; rw [this, one]
  | line => show told _ _ ↔ told _ _; rw [one, one]
  | value => show _ = _ ↔ _ = _; rw [one]
theorem reaches_holds {e : Nat → W.U} {r : Rel} {u : Bool} {x y : Nat} : ∀ {f : Fact}, f.reaches r u x = some y → f.holds e → W.holds r u (e x) (e y)
  | .line true s a b, h, k => by
    simp only [Fact.reaches] at h
    cases n : sameRel r s with
    | false => rw [n] at h; cases u <;> cases h
    | true =>
      rw [n] at h; cases sameRel_eq n
      cases u with
      | false =>
        cases m : Nat.beq a x with
        | true => simp only [m] at h; cases h; cases Nat.eq_of_beq_eq_true m; exact k
        | false => simp only [m] at h; cases h
      | true =>
        cases m : Nat.beq b x with
        | true => simp only [m] at h; cases h; cases Nat.eq_of_beq_eq_true m; exact k
        | false => simp only [m] at h; cases h
  | .line false .., h, _ | .falls .., h, _ | .value .., h, _ => nomatch h
theorem isSo_holds {e : Nat → W.U} {o : List Nat} {x : Nat} {c : Cond} : ∀ {f : Fact}, f.isSo o x c = true → f.holds e → c.holds W (o.map e) (e x)
  | .falls true p y d, h, a => by
    simp [Fact.isSo] at h; rw [h.1.1, sameNodes_eq h.1.2, sameCond_eq h.2]; exact a
  | .falls false .., h, _ | .line .., h, _ | .value .., h, _ => nomatch h
theorem one_of {p : W.U → Prop} (n : Nat) (h : ∃ l : List W.U, l.length = n + 1 ∧ l.Nodup ∧ ∀ y ∈ l, p y) : ∃ y, p y :=
  let ⟨l, a, _, b⟩ := h; match l, a with | y :: _, _ => ⟨y, b y (by simp)⟩
theorem list_of {p : W.U → Prop} {y : W.U} (h : p y) : ∃ l : List W.U, l.length = 1 ∧ l.Nodup ∧ ∀ y ∈ l, p y := ⟨[y], rfl, by simp, by simpa using h⟩

section
variable (num : ∀ n, W.kind (W.num n) = none) (apart : ∀ m n, W.num m = W.num n → m = n)
include num apart
theorem excludes_not {e : Nat → W.U} {f g : Fact} (h : f.excludes g = true) (a : f.holds e) (b : g.holds e) : False := by
  unfold Fact.excludes at h
  split at h
  · exact a trivial
  · rename_i o x c p y d
    rw [Bool.or_eq_true] at h
    cases h with
    | inl h => simp at h; rw [h.1.1, sameNodes_eq h.1.2, sameCond_eq h.2] at a; exact b a
    | inr h =>
      split at h
      · simp [sameKind_iff] at h
        change W.kind (e x) = _ at a; change ¬ W.kind (e y) = _ at b
        rw [h.1, h.2] at a; exact b a
      · cases h
  · rename_i x a' _ y b'
    simp at h
    change W.kind (e x) = _ at a; change W.kind (e y) = _ at b
    rw [h.1] at a
    have := sameKind_iff.2 (a.symm.trans b)
    rw [this] at h; exact absurd h.2 (by decide)
  · simp at h
    rw [h.1.1.1.1, sameNodes_eq h.1.1.1.2, sameRel_eq h.1.1.2, sameBool_eq h.1.2, sameCond_eq h.2] at a
    exact a (let ⟨_, k⟩ := one_of _ b; list_of k)
  · simp at h; cases sameRel_eq h.1.1; rw [h.1.2, h.2] at a; exact b a
  · simp at h; change _ = _ at a; change _ = _ at b; rw [h.1] at a; have := apart _ _ (a.symm.trans b); simp_all
  · simp at h; change _ = _ at a; change W.kind _ = _ at b; rw [← h, a, num] at b; cases b
  · simp at h; change _ = _ at a; change ¬ W.kind _ = _ at b; rw [← h, a] at b; exact b (num _)
  · cases h
omit num apart in
theorem parts_holds {e : Nat → W.U} {n : Nat} {f : Fact} (b : f.before n = true) (a : f.holds e) : ∃ y, ∀ g ∈ f.parts n, g.holds (W := W) (fun i => if i = n then y else e i) := by
  have there {o : List Nat} {x : Nat} {r : Rel} {u : Bool} {c : Cond} (b : x < n ∧ ∀ i ∈ o, i < n) {y : W.U} (h : W.holds r u (e x) y ∧ c.holds W (e x :: o.map e) y) :
      ∀ g ∈ [Fact.along true r u x n, .of true (x :: o) n c], g.holds (W := W) (fun i => if i = n then y else e i) := by
    have hx : (if x = n then y else e x) = e x := ite_eq_right (Nat.ne_of_lt b.1)
    have ho : o.map (fun i => if i = n then y else e i) = o.map e := List.map_congr_left fun i m => ite_eq_right (Nat.ne_of_lt (b.2 i m))
    intro g m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · rw [along_iff]; simp only [hx, ite_true]; exact h.1
    · rw [of_iff]; simp only [List.map_cons, hx, ho, ite_true]; exact h.2
  have keep {l : List Fact} (h : ∀ g ∈ l, g.holds e) : ∃ y, ∀ g ∈ l, g.holds (W := W) (fun i => if i = n then y else e i) :=
    ⟨e n, by have : (fun i => if i = n then e n else e i) = e := funext fun i => by split; next h => rw [h]
                                                                                    next => rfl
             rw [this]; exact h⟩
  unfold Fact.parts
  split
  · refine keep fun g m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl <;> rw [of_iff]
    · exact a.1
    · exact a.2
  · rename_i yes o x y r u k
    refine keep ?_
    split
    · rename_i z hz
      intro g m
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      subst m
      rw [along_iff]
      have hz : (e x :: o.map e)[k]? = some (e z) := by rw [← List.map_cons, List.getElem?_map, hz]; rfl
      have iff : (Cond.tie y r u k).holds W (o.map e) (e x) ↔ (W.holds r u (e x) (e z) ↔ y = true) :=
        ⟨fun ⟨w, h, i⟩ => by rw [hz] at h; cases h; exact i, fun i => ⟨_, hz, i⟩⟩
      have a := (told_congr iff).1 a
      cases yes <;> cases y <;> simp_all [told, sameBool]
    · intro g m; cases m
  · rename_i yes o x y r u k
    simp [Fact.before] at b
    refine ⟨W.num k, fun g m => ?_⟩
    have hx : (if x = n then W.num k else e x) = e x := ite_eq_right (Nat.ne_of_lt b.1)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact ite_eq_left rfl
    · rw [along_iff]; simp only [hx, ite_true]
      change told yes (W.holds r u (e x) (W.num k) ↔ y = true) at a
      cases yes <;> cases y <;> simp_all [told, sameBool]
  · obtain ⟨y, h⟩ := one_of _ a; exact ⟨y, there (by simpa [Fact.before] using b) h⟩
  · obtain ⟨y, h⟩ := one_of _ (Classical.not_not.1 a); exact ⟨y, there (by simpa [Fact.before] using b) h⟩
  · exact keep fun _ m => nomatch m

variable {laws : Laws} {ends : List (Nat × Cond × Cond)} (hold : ∀ l ∈ laws, ∀ x, l.1.holds W [] x → l.2.holds W [] x)
  (typed : ∀ l ∈ ends, ∀ x y, W.line l.1 x y → l.2.1.holds W [] x ∧ l.2.2.holds W [] y)
include hold typed
theorem closes_not : ∀ (p : Tableau) (l : List Fact), p.closes laws ends l = true → ∀ e : Nat → W.U, (∀ f ∈ l, f.holds e) → False
  | .closed i j, l, h, e, a => by
    simp only [Tableau.closes] at h
    split at h
    · rename_i f g hf hg; exact excludes_not num apart h (a _ (List.mem_of_getElem? hf)) (a _ (List.mem_of_getElem? hg))
    · cases h
  | .law k x p q, l, h, e, a => by
    simp only [Tableau.closes] at h
    split at h
    · rename_i s t hk
      simp only [Bool.and_eq_true] at h
      by_cases b : s.holds W [] (e x)
      · exact closes_not q _ h.2 e (List.forall_mem_cons.2 ⟨(of_iff e true [] x t).2 (hold _ (List.mem_of_getElem? hk) _ b), a⟩)
      · exact closes_not p _ h.1 e (List.forall_mem_cons.2 ⟨(of_iff e false [] x s).2 b, a⟩)
    · cases h
  | .cut o x c p q, l, h, e, a => by
    simp only [Tableau.closes, Bool.and_eq_true] at h
    by_cases b : c.holds W (o.map e) (e x)
    · exact closes_not q _ h.2 e (List.forall_mem_cons.2 ⟨b, a⟩)
    · exact closes_not p _ h.1 e (List.forall_mem_cons.2 ⟨b, a⟩)
  | .fork i p q, l, h, e, a => by
    simp only [Tableau.closes] at h
    split at h
    · rename_i o x c d hi
      simp only [Bool.and_eq_true] at h
      have n := a _ (List.mem_of_getElem? hi)
      by_cases b : c.holds W (o.map e) (e x)
      · exact closes_not q _ h.2 e (List.forall_mem_cons.2 ⟨(of_iff e false o x d).2 fun d => n ⟨b, d⟩, a⟩)
      · exact closes_not p _ h.1 e (List.forall_mem_cons.2 ⟨(of_iff e false o x c).2 b, a⟩)
    · cases h
  | .part i n p, l, h, e, a => by
    simp only [Tableau.closes] at h
    split at h
    · rename_i f hi
      simp only [Bool.and_eq_true, List.all_eq_true] at h
      have m := List.mem_of_getElem? hi
      obtain ⟨y, k⟩ := parts_holds (h.1 _ m) (a _ m)
      refine closes_not p _ h.2 (fun i => if i = n then y else e i) fun g m => ?_
      rcases List.mem_append.1 m with m | m
      · exact k g m
      · exact (before_holds (e := e) (fun i l => (ite_eq_right (Nat.ne_of_lt l)).symm) g (h.1 g m)).1 (a g m)
    · cases h
  | .lacks i j p, l, h, e, a => by
    simp only [Tableau.closes] at h
    split at h
    · rename_i o x r u c g hi hj
      split at h
      · rename_i y hy
        refine closes_not p _ h e (List.forall_mem_cons.2 ⟨(of_iff e false _ y c).2 fun b => ?_, a⟩)
        exact (a _ (List.mem_of_getElem? hi) : ¬ _) (list_of ⟨reaches_holds hy (a _ (List.mem_of_getElem? hj)), b⟩)
      · cases h
    · rename_i o x r u c g hi hj
      split at h
      · rename_i y hy
        refine closes_not p _ h e (List.forall_mem_cons.2 ⟨(of_iff e false _ y c).2 fun b => ?_, a⟩)
        exact (a _ (List.mem_of_getElem? hi) : ¬ _) (list_of ⟨reaches_holds hy (a _ (List.mem_of_getElem? hj)), b⟩)
      · cases h
    · cases h
  | .one i j k j' k' p, l, h, e, a => by
    simp only [Tableau.closes] at h
    split at h
    · rename_i o x r u c g s g' s' hi hj hk hj' hk'
      split at h
      · rename_i y z hy hz
        simp only [Bool.and_eq_true] at h
        have at' {w : Nat} {s : Fact} (n : s.isSo (c.trim (x :: o) 5 0) w c = true) (b : s.holds e) : c.holds W ((x :: o).map e) (e w) :=
          (of_iff e true (x :: o) w c).1 (isSo_holds n b)
        have b := And.intro (reaches_holds hy (a _ (List.mem_of_getElem? hj))) (at' h.1.1 (a _ (List.mem_of_getElem? hk)))
        have b' := And.intro (reaches_holds hz (a _ (List.mem_of_getElem? hj'))) (at' h.1.2 (a _ (List.mem_of_getElem? hk')))
        have same : e z = e y := Classical.byContradiction fun n =>
          (a _ (List.mem_of_getElem? hi) : ¬ _) ⟨[e z, e y], rfl, by simp [n], fun w m => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at m
            rcases m with rfl | rfl
            · exact b'
            · exact b⟩
        refine closes_not p _ h.2 e fun f m => ?_
        obtain ⟨g, m', rfl⟩ := List.mem_map.1 m
        exact (rename_holds same g).2 (a g m')
      · cases h
    · cases h
  | .ends i k p, l, h, e, a => by
    simp only [Tableau.closes] at h
    split at h
    · rename_i r x y s c d hi hk
      simp only [Bool.and_eq_true] at h
      have b := typed _ (List.mem_of_getElem? hk) (e x) (e y) (by
        have := a _ (List.mem_of_getElem? hi); rw [← Nat.eq_of_beq_eq_true h.1]; exact this)
      exact closes_not p _ h.2 e (List.forall_mem_cons.2 ⟨(of_iff e true [] x c).2 b.1, List.forall_mem_cons.2 ⟨(of_iff e true [] y d).2 b.2, a⟩⟩)
    · cases h
  | .equal i j p, l, h, e, a => by
    simp only [Tableau.closes] at h
    split at h
    · rename_i x n y m hi hj
      simp only [Bool.and_eq_true] at h
      have b : e x = _ := a _ (List.mem_of_getElem? hi)
      have c : e y = _ := a _ (List.mem_of_getElem? hj)
      refine closes_not p _ h.2 e fun f m => ?_
      obtain ⟨g, m', rfl⟩ := List.mem_map.1 m
      exact (rename_holds (by rw [b, c, Nat.eq_of_beq_eq_true h.1]) g).2 (a g m')
    · cases h
end

/-- That one law holds, and that one line has its ends. -/
def World.lawful (W : World) (l : Cond × Cond) : Prop := ∀ x, l.1.said W [] x → l.2.said W [] x
def World.typed (W : World) (l : Nat × Cond × Cond) : Prop := ∀ x y, W.line l.1 x y → l.2.1.said W [] x ∧ l.2.2.said W [] y
universe u
theorem every_nil {A : Type u} (p : A → Prop) : ∀ a ∈ ([] : List A), p a := fun _ h => nomatch h
theorem every_cons {A : Type u} (p : A → Prop) (a : A) (l : List A) (h : p a) (k : ∀ b ∈ l, p b) : ∀ b ∈ a :: l, p b := List.forall_mem_cons.2 ⟨h, k⟩
/-- There is nothing of the world outside that falls under it. -/
theorem nothing_such (lines : Trie (Element → Element → Prop)) (laws : Laws) (ends : List (Nat × Cond × Cond)) (p : Tableau) (c : Cond)
    (h : p.closes laws ends [.falls true [] 0 c] = true) (hold : ∀ l ∈ laws, (outside lines).lawful l) (typed : ∀ l ∈ ends, (outside lines).typed l)
    (x : Element) : ¬ c.said (outside lines) [] x := fun k => by
  have num (n : Nat) : (outside lines).kind ((outside lines).num n) = none := rfl
  have iff (c : Cond) (x : Element) := said_iff _ num c [] x
  refine closes_not num (fun _ _ h => Element.number.inj h) (fun l m x a => (iff _ x).1 (hold l m x ((iff _ x).2 a)))
    (fun l m x y a => ⟨(iff _ x).1 (typed l m x y a).1, (iff _ y).1 (typed l m x y a).2⟩) p _ h (fun _ => x) fun f m => ?_
  cases List.mem_singleton.1 m
  exact (iff c x).1 k

/-! The tableau is looked for here. What is found is run by the kernel, so nothing of this has to be trusted. -/

instance : Inhabited Fact := ⟨.value 0 0⟩
instance : Inhabited Cond := ⟨.top⟩
def Fact.speaksOf (x : Nat) : Fact → Bool
  | .falls _ o y _ => y == x || o.contains x
  | .line _ _ a b => a == x || b == x
  | .value y _ => y == x
/-- The things it is told of: one, or the two ends of a line. -/
def Fact.subjects : Fact → List Nat
  | .falls _ _ x _ | .value x _ => [x]
  | .line _ _ a b => if a == b then [a] else [a, b]
/-- What is told so far, the first first, and how many things are spoken of. `index`: of each thing the places of what is told of it, in their order; `values`: of what is told to be a number. -/
structure Branch where
  facts : Array Fact
  next : Nat
  index : Array (Array Nat)
  values : Array Nat
def Branch.place (b : Branch) (i : Nat) : Nat := b.facts.size - 1 - i
def Branch.and (b : Branch) (l : List Fact) (n : Nat := 0) : Branch := Id.run do
  let mut { facts, next, index, values } := b
  for f in l.reverse do
    for x in f.subjects do
      if index.size ≤ x then index := index ++ Array.replicate (x + 1 - index.size) #[]
      index := index.modify x (·.push facts.size)
    if let .value .. := f then values := values.push facts.size
    facts := facts.push f
  return { facts, next := next + n, index, values }
def Branch.start (f : Fact) : Branch := { facts := #[], next := 1, index := #[], values := #[] : Branch }.and [f]
def Branch.about (b : Branch) (x : Nat) : Array Nat := b.index.getD x #[]
def Branch.merged (b : Branch) (x y : Nat) : Branch := Id.run do
  let (xs, ys) := (b.about x, b.about y)
  let mut all := #[]
  let mut j := 0
  for i in xs do
    while h : j < ys.size do
      if i ≤ ys[j] then break
      all := all.push ys[j]; j := j + 1
    unless ys[j]? == some i do all := all.push i
  return { b with facts := b.facts.map (Fact.rename x y), index := (b.index.setIfInBounds x #[]).setIfInBounds y (all ++ ys.extract j) }
def Branch.of (b : Branch) (x : Nat) : List Nat := (List.range b.facts.size).filter fun i => (b.facts[i]!).speaksOf x
/-- Where it is told that it falls under it. -/
def Branch.find (b : Branch) (o : List Nat) (x : Nat) (c : Cond) : Option Nat := (b.about x).find? fun i => (b.facts[i]!).isSo o x c
/-- What is told of the things that one fact is told of. -/
def Branch.beside (b : Branch) (i : Nat) : List Nat := match (b.facts[i]!).subjects with
  | [x] => (b.about x).toList
  | l => l.flatMap fun x => (b.about x).toList
/-- Of these, one that cannot be beside another. -/
def Branch.clash (b : Branch) (new : List Nat) : Option Tableau := new.findSome? fun i => ((b.facts[i]!).subjects.head?.elim #[] b.about).findSome? fun j =>
  if (b.facts[i]!).excludes b.facts[j]! then some (.closed (b.place i) (b.place j)) else if (b.facts[j]!).excludes b.facts[i]! then some (.closed (b.place j) (b.place i)) else none
def Fact.isValue (x n : Nat) : Fact → Bool | .value y m => x == y && n == m | _ => false
/-- Which two things are one, and the step by which that is told: `i` is a fact that is new. -/
def Branch.merges (b : Branch) (i : Nat) : List (Nat × Nat × (Tableau → Tableau)) :=
  let capped (j : Nat) : Bool := match b.facts[j]! with | .falls true _ _ (.most 1 ..) => true | _ => false
  let byOne (at' j : Nat) : List (Nat × Nat × (Tableau → Tableau)) := match b.facts[at']! with
    | .falls true o x (.most 1 r u c) => match (b.facts[j]!).reaches r u x with
      | none => []
      | some y =>
        let o := c.trim (x :: o) 5 0
        match b.find o y c with
        | none => []
        | some k => (b.about x).toList.filterMap fun j' => do
          let z ← (b.facts[j']!).reaches r u x
          guard (z != y)
          let k' ← b.find o z c
          -- The one that was there first stays.
          if y < z then return (z, y, .one (b.place at') (b.place j) (b.place k) (b.place j') (b.place k'))
          return (y, z, .one (b.place at') (b.place j') (b.place k') (b.place j) (b.place k))
    | _ => []
  match b.facts[i]! with
  | .value x n => b.values.toList.filterMap fun j => match b.facts[j]! with
    | .value y m => if x != y && n == m then (if x < y then some (y, x, .equal (b.place i) (b.place j)) else some (x, y, .equal (b.place j) (b.place i))) else none
    | _ => none
  | .line true .. => ((b.beside i).filter capped).flatMap (byOne · i)
  | .falls true _ _ (.most 1 ..) => (b.beside i).flatMap (byOne i ·)
  -- What the others have to be told to be may be what is new.
  | .falls true _ y c =>
    let asks (j : Nat) : Bool := match b.facts[j]! with | .falls true _ _ (.most 1 _ _ d) => sameCond c d | _ => false
    (b.about y).toList.flatMap fun j => match b.facts[j]! with | .line true .. => ((b.beside j).filter asks).flatMap (byOne · j) | _ => []
  | _ => []
/-- Of a new fact, what is not so of the things there are lines to: by which fact, by which line, of which thing, and that. -/
def Branch.lacking (b : Branch) (i : Nat) : List (Nat × Nat × Nat × Fact) :=
  let one (at' j : Nat) : Option (Nat × Nat × Nat × Fact) := match b.facts[at']! with
    | .falls true o x (.most 0 r u c) | .falls false o x (.least 1 r u c) => ((b.facts[j]!).reaches r u x).map fun y => (at', j, y, .of false (x :: o) y c)
    | _ => none
  match b.facts[i]! with
  | .line true .. => (b.beside i).filterMap (one · i)
  | .falls true _ _ (.most 0 ..) | .falls false _ _ (.least 1 ..) => (b.beside i).filterMap (one i ·)
  | _ => []
/-- What is told in the parts from `i` on is told in its parts. -/
partial def Branch.unfolded (b : Branch) (i : Nat) (path : List (Tableau → Tableau)) : Branch × List (Tableau → Tableau) := match b.facts[i]? with
  | none => (b, path)
  | some f => match f with
    | .falls true _ _ (.both ..) => (b.and (f.parts b.next) 1).unfolded (i + 1) (.part (b.place i) b.next :: path)
    | _ => b.unfolded (i + 1) path
/-- Is it seen in a few steps, by no law, that these cannot be? What may still be looked at is counted down: each step counts as many as are told, for each that is new. -/
partial def Branch.quick (b : Branch) (d : Nat) (new : List Nat) : StateM Nat (Option Tableau) := do
  let left ← get
  let cost := b.facts.size * (new.length + 1)
  if left ≤ cost then set 0; return none
  set (left - cost)
  if let some t := b.clash new then return some t
  if d == 0 then return none
  -- To take apart what is told ends by itself; what tells of more things, or makes two of them one, is done only so often.
  let go (b : Branch) (new : List Nat) (less : Nat := 1) := b.quick (d - less) new
  let from' (b' : Branch) := (List.range b'.facts.size).drop b.facts.size
  for i in new do
    if (← get) == 0 then return none
    let f := b.facts[i]!
    if let .falls false o x (.both p q) := f then
      let (l, r) := (b.and [.of false o x p], b.and [.of false o x q])
      if let some t ← go l (from' l) 0 then if let some u ← go r (from' r) 0 then return some (.fork (b.place i) t u)
    else if let l@(_ :: _) := f.parts b.next then
      let (b', path) := (b.and l 1).unfolded b.facts.size [.part (b.place i) b.next]
      let whole (t : Tableau) := path.foldl (fun t f => f t) t
      -- Where a line leads to is told already, if there is one at most: what is there is told of that, and not of one more thing.
      match (from' b').findSome? fun j => (b'.merges j).find? fun (x, _, _) => x == b.next with
      | some (x, y, step) => if let some t ← go (b'.merged x y) (from' b') 0 then return some (whole (step t))
      | none => if let some t ← go b' (from' b') (match f with | .falls true _ _ (.both ..) => 0 | _ => 1) then return some (whole t)
    for (k, j, _, f) in b.lacking i do
      let b' := b.and [f]
      if let some t ← go b' (from' b') 0 then return some (.lacks (b.place k) (b.place j) t)
    for (x, y, step) in b.merges i do
      let b' := b.merged x y
      if let some t ← go b' (b'.of y) then return some (step t)
  return none

/-- What was done already, so that it is not done again. -/
structure Done where
  parts : Std.HashSet Nat := {}
  laws : Std.HashSet (Nat × Nat) := {}
  lacks : Std.HashSet (Nat × Nat) := {}
/-- The first differentia tells what kind a thing has to be of; most laws are left out by it. -/
def Cond.kindly : Cond → Option (Option Nat)
  | .kind k => some k | .both a _ => a.kindly | _ => none
/-- Which laws it goes by. -/
def Tableau.laws : Tableau → List Nat
  | .closed .. => [] | .law k _ p q => k :: p.laws ++ q.laws | .cut _ _ _ p q | .fork _ p q => p.laws ++ q.laws
  | .part _ _ p | .lacks _ _ p | .one _ _ _ _ _ p | .ends _ _ p | .equal _ _ p => p.laws
/-- What is not used is left out. `l`: what is told; `count`, `left`: of the steps by which two are one, how many there were, and those that are left out. Given back are
the facts that are used, each by how many there were before it, the number of the next such step, and the tableau for where they stand once some are gone. -/
def Tableau.pruned (laws : Laws) (ends : List (Nat × Cond × Cond)) (left : Nat → Bool) : Tableau → (l : List Fact) → (count : Nat) → Std.HashSet Nat × Nat × (Array Nat → Nat → Tableau)
  | .closed i j, l, c => let m := l.length; ({m - 1 - i, m - 1 - j}, c, fun at' n => .closed (n - 1 - at'[m - 1 - i]!) (n - 1 - at'[m - 1 - j]!))
  | .law k x p q, l, c =>
    let m := l.length
    let (s, t) := laws.getD k (.top, .top)
    let (v, c, q) := q.pruned laws ends left (.of true [] x t :: l) c
    if !v.contains m then (v, c, fun at' n => q (at'.push 0) n) else
    let (u, c, p) := p.pruned laws ends left (.of false [] x s :: l) c
    ((both u v).erase m, c, fun at' n => .law k x (p (at'.push n) (n + 1)) (q (at'.push n) (n + 1)))
  | .cut o x a p q, l, c =>
    let m := l.length
    let (u, c, p) := p.pruned laws ends left (.falls false o x a :: l) c
    let (v, c, q) := q.pruned laws ends left (.falls true o x a :: l) c
    ((both u v).erase m, c, fun at' n => .cut o x a (p (at'.push n) (n + 1)) (q (at'.push n) (n + 1)))
  | .fork i p q, l, c =>
    let m := l.length
    let (a, b) := match l[i]? with | some (.falls false o x (.both a b)) => (Fact.of false o x a, Fact.of false o x b) | _ => (default, default)
    let (u, c, p) := p.pruned laws ends left (a :: l) c
    let (v, c, q) := q.pruned laws ends left (b :: l) c
    if !u.contains m then (u, c, fun at' n => p (at'.push 0) n) else if !v.contains m then (v, c, fun at' n => q (at'.push 0) n) else
    (((both u v).erase m).insert (m - 1 - i), c, fun at' n => .fork (n - 1 - at'[m - 1 - i]!) (p (at'.push n) (n + 1)) (q (at'.push n) (n + 1)))
  | .part i w p, l, c =>
    let new := ((l[i]?).map (Fact.parts w)).getD []
    adds l new (p.pruned laws ends left (new ++ l) c) [i] fun is => .part (is.getD 0 0) w
  | .lacks i j p, l, c =>
    let new := match l[i]?, l[j]? with
      | some (.falls _ o x (.most _ r u a)), some g | some (.falls _ o x (.least _ r u a)), some g => Fact.of false (x :: o) ((g.reaches r u x).getD 0) a
      | _, _ => default
    adds l [new] (p.pruned laws ends left (new :: l) c) [i, j] fun is => .lacks (is.getD 0 0) (is.getD 1 0)
  | .ends i k p, l, c =>
    let new := match l[i]?, ends[k]? with | some (.line _ _ a b), some (_, s, t) => [Fact.of true [] a s, .of true [] b t] | _, _ => []
    adds l new (p.pruned laws ends left (new ++ l) c) [i] fun is => .ends (is.getD 0 0) k
  | .one i j k j' k' p, l, c =>
    let m := l.length
    let (u, d, p) := p.pruned laws ends left l (c + 1)
    if left c then (u, d, p) else
    ([i, j, k, j', k'].foldl (fun u i => u.insert (m - 1 - i)) u, d, fun at' n => let w (i : Nat) := n - 1 - at'[m - 1 - i]!; .one (w i) (w j) (w k) (w j') (w k') (p at' n))
  | .equal i j p, l, c =>
    let m := l.length
    let (u, d, p) := p.pruned laws ends left l (c + 1)
    if left c then (u, d, p) else ((u.insert (m - 1 - i)).insert (m - 1 - j), d, fun at' n => .equal (n - 1 - at'[m - 1 - i]!) (n - 1 - at'[m - 1 - j]!) (p at' n))
where
  both (u v : Std.HashSet Nat) : Std.HashSet Nat := u.fold (fun v i => v.insert i) v
  adds (l new : List Fact) (rest : Std.HashSet Nat × Nat × (Array Nat → Nat → Tableau)) (needs : List Nat) (step : List Nat → Tableau → Tableau) :
      Std.HashSet Nat × Nat × (Array Nat → Nat → Tableau) :=
    let (m, k) := (l.length, new.length)
    let (u, c, p) := rest
    let its := (List.range k).map (m + ·)
    if !its.any u.contains then (u, c, fun at' n => p (at' ++ Array.replicate k 0) n) else
    (needs.foldl (fun u i => u.insert (m - 1 - i)) (its.foldl (fun u i => u.erase i) u), c, fun at' n =>
      step (needs.map fun i => n - 1 - at'[m - 1 - i]!) (p (at' ++ (Array.range k).map (n + ·)) (n + k)))
/-- The same tableau without the steps that nothing hangs on. -/
def Tableau.shorter (t : Tableau) (laws : Laws) (ends : List (Nat × Cond × Cond)) (start : Fact) : Tableau := Id.run do
  let without (left : Std.HashSet Nat) : Nat × Tableau := let (_, c, p) := t.pruned laws ends left.contains [start] 0; (c, p #[0] 1)
  let mut left : Std.HashSet Nat := {}
  for k in List.range (without {}).1 do
    if (without (left.insert k)).2.closes laws ends [start] then left := left.insert k
  let found := (without left).2
  return if found.closes laws ends [start] then found else t
/-- How many lines it is from the first thing to each, up to so many: what is further is told as one more. -/
def Branch.distances (b : Branch) (most : Nat) : Array Nat := Id.run do
  let mut far := (Array.replicate b.next (most + 1)).set! 0 0
  for n in [0:most] do
    for f in b.facts do if let .line true _ x y := f then
      if far[x]! == n && n + 1 < far[y]! then far := far.set! y (n + 1)
      if far[y]! == n && n + 1 < far[x]! then far := far.set! x (n + 1)
  return far
/-- Is it told of this that it falls under it, or that it does not? That there is one, and that there is none, are told by each other. -/
def Branch.toldOf (b : Branch) (o : List Nat) (x : Nat) (c : Cond) : Option Bool :=
  let o := c.trim o 5 0
  let other := match c with | .least 1 r u d => some (Cond.most 0 r u d) | .most 0 r u d => some (.least 1 r u d) | _ => none
  (b.about x).findSome? fun i => match b.facts[i]! with
    | .falls yes p y d => if x == y && sameNodes o p then (if sameCond c d then some yes else if other.any (sameCond · d) then some !yes else none) else none
    | _ => none
/-- What a law asks of a thing, down to what is asked of those that it leads to. -/
partial def Branch.asked (b : Branch) (o : List Nat) (x : Nat) (c : Cond) : List (List Nat × Nat × Cond) := match c with
  | .both p q => b.asked o x p ++ b.asked o x q
  | .top | .kind _ | .tie .. | .lit .. => []
  | .least 1 r u d =>
    let l := (b.facts.toList.filterMap (·.reaches r u x)).eraseDups
    if l.isEmpty then [(o, x, c)] else l.flatMap (b.asked (x :: o) · d)
  | _ => [(o, x, c)]
/-- The laws are gone through again and again, until it is closed or nothing is told any more; then what is told to be one of two ways is gone on from in both. With `cuts`, where nothing else is left, what
a law asks of a thing and is not told is taken to be so and not to be so, so many times on each way: first for the law that is short of the least. -/
partial def Laws.search (laws : Array (Cond × Cond)) (ends : Array (Nat × Cond × Cond)) (start : Branch) (splits : Nat) (done : Done := {}) (cuts : Nat := 0) (within : Nat := 0) (fewest : Bool := false) : StateM Nat (Option Tableau) := do
  let mut b := start
  let mut done := done
  let mut path : List (Tableau → Tableau) := []
  let whole (path : List (Tableau → Tableau)) (t : Tableau) := path.foldl (fun t f => f t) t
  -- What is new, or is told of a thing that was found to be another: only that is looked at.
  let mut waiting := List.range b.facts.size
  -- It ends where too much was looked at: each step goes through all that is told, so what is told is counted once for each.
  let ended (size : Nat) : StateM Nat Bool := modifyGet fun left => (left ≤ size, left - size)
  while true do
    while !waiting.isEmpty do
      if ← ended b.facts.size then return none
      let i :: rest := waiting | break
      waiting := rest
      if let some t := b.clash [i] then return some (whole path t)
      let f := b.facts[i]!
      if let (x, y, step) :: _ := b.merges i then
        path := step :: path
        b := b.merged x y
        done := { done with laws := done.laws.fold (fun s (k, n) => s.insert (k, if n == x then y else n)) {},
                            lacks := done.lacks.fold (fun s (k, n) => s.insert (k, if n == x then y else n)) {} }
        let its := b.of y
        waiting := its ++ (i :: waiting).filter (!its.contains ·)
        continue
      let size := b.facts.size
      if let .line true (.line r) x y := f then if let some k := ends.findIdx? (·.1 == r) then
        let (_, s, t) := ends[k]!
        let new := [Fact.of true [] x s, .of true [] y t]
        if new.any fun f => match f with | .falls _ o z c => (b.find o z c).isNone | _ => true then
          path := .ends (b.place i) k :: path
          b := b.and new
      for (k, j, y, g) in b.lacking i do
        if done.lacks.contains (k, y) then continue
        done := { done with lacks := done.lacks.insert (k, y) }
        path := .lacks (b.place k) (b.place j) :: path
        b := b.and [g]
      -- What is told in parts, but where something would have to be there: that waits.
      unless done.parts.contains i do match f with
        | .falls true _ _ (.least ..) | .falls false _ _ (.most ..) => pure ()
        | f => if let l@(_ :: _) := f.parts b.next then
            path := .part (b.place i) b.next :: path
            b := b.and l 1
            done := { done with parts := done.parts.insert i }
      waiting := waiting ++ (List.range (b.facts.size - size)).map (size + ·)
    let size := b.facts.size
    -- The laws that bear on something. What is further away than `within`, if that is told, is left as it is: along a row more would come without end.
    let far := if within == 0 then #[] else b.distances within
    for x in List.range b.next do
      if within < far.getD x 0 then continue
      let kind := (b.about x).findSome? fun i => match b.facts[i]! with | .falls true _ y (.kind k) => if x == y then some k else none | .value y _ => if x == y then some none else none | _ => none
      let some kind := kind | continue
      for k in List.range laws.size do
        if done.laws.contains (k, x) then continue
        let (s, t) := laws[k]!
        if s.kindly != some kind then continue
        if ← ended b.facts.size then return none
        let b' := b.and [.of false [] x s]
        if let some p ← b'.quick 4 [b.facts.size] then
          done := { done with laws := done.laws.insert (k, x) }
          path := .law k x p :: path
          b := b.and [.of true [] x t]
    if size < b.facts.size then waiting := (List.range (b.facts.size - size)).map (size + ·); continue
    -- What has to be there and is not.
    for i in List.range size do
      if done.parts.contains i then continue
      let f := b.facts[i]!
      let other : Option Fact := match f with | .falls true o x c@(.least ..) => some (.falls false o x c) | .falls false o x c@(.most ..) => some (.falls true o x c) | _ => none
      let some other := other | continue
      if within != 0 && (match f with | .falls _ _ x _ => within ≤ far.getD x (within + 1) | _ => false) then continue
      done := { done with parts := done.parts.insert i }
      -- The same told twice is no sign that it is there: all of these are set aside.
      let .falls _ _ x _ := f | continue
      let same := (b.about x).filter fun j => f.alike b.facts[j]!
      let without := { b with facts := same.foldl (fun l j => l.set! j (.falls true [] 0 .top)) b.facts }
      if (← (without.and [other]).quick 4 [b.facts.size]).isSome then continue
      let l := f.parts b.next
      if l.isEmpty then continue
      path := .part (b.place i) b.next :: path
      b := b.and l 1
    if size < b.facts.size then waiting := (List.range (b.facts.size - size)).map (size + ·); continue
    if splits != 0 then for i in List.range size do
      if done.parts.contains i then continue
      if let .falls false o x (.both p q) := b.facts[i]! then
        done := { done with parts := done.parts.insert i }
        let (l, r) := (b.and [.of false o x p], b.and [.of false o x q])
        if let some t ← l.quick 4 [size] then
          path := .fork (b.place i) t :: path
          b := r
          waiting := [size]
          break
        if let some t ← r.quick 4 [size] then
          let at' := b.place i
          path := (fun u => .fork at' u t) :: path
          b := l
          waiting := [size]
          break
        let some t ← Laws.search laws ends l (splits - 1) done cuts within fewest | return none
        let some u ← Laws.search laws ends r (splits - 1) done cuts within fewest | return none
        return some (whole path (.fork (b.place i) t u))
    if size < b.facts.size then continue
    if cuts == 0 then return none
    -- Only of the kind that is asked of: what the laws tell of others is told of any of them, and would never end.
    let home := match b.facts[0]! with | Fact.falls _ _ _ c => c.kindly | _ => none
    let mut best : Option (Nat × List Nat × Nat × Cond) := none
    for x in List.range b.next do
      if within < far.getD x 0 then continue
      let kind := (b.about x).findSome? fun i => match b.facts[i]! with | .falls true _ y (.kind k) => if x == y then some k else none | .value y _ => if x == y then some none else none | _ => none
      let some kind := kind | continue
      for k in List.range laws.size do
        if done.laws.contains (k, x) then continue
        let (s, _) := laws[k]!
        if s.kindly != some kind || home != some kind then continue
        if ← ended b.facts.size then return none
        let l := (b.asked [] x s).map fun (o, y, c) => (b.toldOf o y c, o, y, c)
        if l.any (·.1 == some false) then continue
        let l := l.filter (·.1.isNone)
        for (_, o, y, c) in l do
          -- What is near goes first: what is asked there is asked again of all that comes of it. Or that of which the law is short of least, wherever it is.
          let rank := if fewest then l.length * 100 + far.getD y 0 else far.getD y 0 * 100 + l.length
          if (within == 0 || far.getD y 0 < within) && best.all (rank < ·.1) then best := some (rank, c.trim o 5 0, y, c)
    let some (_, o, x, c) := best | return none
    let (l, r) := (b.and [.falls false o x c], b.and [.falls true o x c])
    if let some t ← l.quick 4 [size] then
      path := .cut o x c t :: path
      b := r
      waiting := [size]
    else if let some t ← r.quick 4 [size] then
      path := (fun u => .cut o x c u t) :: path
      b := l
      waiting := [size]
    else
      let some t ← Laws.search laws ends l splits done (cuts - 1) within fewest | return none
      let some u ← Laws.search laws ends r splits done (cuts - 1) within fewest | return none
      return some (whole path (.cut o x c t u))
  return none

/-- The lines a thing has to have to fall under it. -/
def Cond.needs : Cond → List Rel
  | .both a b => a.needs ++ b.needs | .least (_ + 1) r _ c => r :: c.needs | _ => []
/-- The lines of which there can come to be more where it is so, or, without `yes`, where it is not. -/
def Cond.brings (yes : Bool) : Cond → List Rel
  | .both a b => a.brings yes ++ b.brings yes
  | .least _ r _ c => if yes then r :: c.brings true else c.brings false
  | .most _ r _ c => if yes then c.brings false else r :: c.brings true
  | .beside _ _ r _ s _ _ c => r :: s :: (c.brings true ++ c.brings false)
  | .tie _ r _ _ | .lit _ r _ _ => [r]
  | _ => []
/-- The laws that can come to bear: each line they need is told of by what is asked, or by another that can, or is there where one of them does not bear. The others say
nothing of what there is, and to take their lines to be there leads nowhere. -/
def Laws.reachable (laws : Array (Cond × Cond)) (c : Cond) : Array Nat := Id.run do
  let mut told := c.brings true
  let mut kept := #[]
  let mut left := List.range laws.size
  for _ in [0:laws.size + 1] do
    let (now, later) := left.partition fun k => (laws[k]!).1.needs.all fun r => (match r with | .line _ => false | _ => true) || told.any (sameRel r)
    if now.isEmpty then break
    left := later
    kept := kept ++ now.toArray
    for k in now do for r in (laws[k]!).2.brings true ++ (laws[k]!).1.brings false do unless told.any (sameRel r) do told := r :: told
  return kept.qsort (· < ·)

/-- Few of these by which it is refuted, by their places, and the tableau by these alone. What is searched for with many laws goes ways that lead nowhere; those it needs
are seen once the steps that nothing hangs on are gone, and with these alone it is searched for once more. What may be looked at is counted down. -/
def Laws.refute (laws : Array (Cond × Cond)) (ends : Array (Nat × Cond × Cond)) (c : Cond) (splits : Nat) (cuts within : Nat := 0) (fewest : Bool := false) : StateM Nat (Option (Array Nat × Tableau)) := do
  let start := Fact.falls true [] 0 c
  let look (keep : Array Nat) : StateM Nat (Option (Array Nat × Tableau)) := do
    let few := keep.map (laws[·]!)
    let some t ← Laws.search few ends (.start start) splits (cuts := cuts) (within := within) (fewest := fewest) | return none
    let t := t.shorter few.toList ends.toList start
    return some ((t.laws.eraseDups.mergeSort.map (keep[·]!)).toArray, t)
  let some (used, _) ← look (Laws.reachable laws c) | return none
  let some (_, found) ← look used | return none
  -- The laws of the tableau are known by their places among those it was searched for with.
  return some (used, found)

end Cscl.Decide
