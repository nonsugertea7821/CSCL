import Meaning.Statement

/-! Takes a concept or a statement and gives one number for what it comes down to, whatever the order and the words it is written with.

What it is to be the same content is said first, without the number; at the end stands the proof that the same content has the same number
(`same_found`). So where two numbers differ there is nothing to compare, and no second name for one concept is passed over. -/

set_option autoImplicit false

open Lean

namespace Cscl

mutual
/-- The same content: the order in which differentiae are told does not count, nor that one is told twice; and "exactly" is "at least" with
"at most". -/
inductive Target.Same : Target → Target → Prop where
  | refl (t : Target) : Target.Same t t
  | symm {s t : Target} : Target.Same s t → Target.Same t s
  | trans {s t u : Target} : Target.Same s t → Target.Same t u → Target.Same s u
  | bare (n : Name) : Target.Same (.word n) (.con n [])
  /-- By what noun a thing further out was told does not count: which it is, is told by how far out. -/
  | outer (k : Nat) (n m : Name) : Target.Same (.outer k n) (.outer k m)
  | con (g : Name) {ds es : List Dif} : SameAll ds es → Target.Same (.con g ds) (.con g es)
  | said (n a d : Bool) {s s' t t' : Target} : Target.Same s s' → Target.Same t t' → Target.Same (.said n a d s t) (.said n a d s' t')
  /-- "Some of these are those" tells of one thing what both tell: which of them tells what does not count. -/
  | shared (n : Bool) {g h g' h' : Name} {ds es ds' es' : List Dif} : (g = g' ∧ h = h' ∨ g = h' ∧ h = g') → SameAll (ds ++ es) (ds' ++ es') →
      Target.Same (.said n false false (.con g ds) (.con h es)) (.said n false false (.con g' ds') (.con h' es'))
inductive SameAll : List Dif → List Dif → Prop where
  | refl (ds : List Dif) : SameAll ds ds
  | symm {ds es : List Dif} : SameAll ds es → SameAll es ds
  | trans {ds es fs : List Dif} : SameAll ds es → SameAll es fs → SameAll ds fs
  | swap (d e : Dif) (ds : List Dif) : SameAll (d :: e :: ds) (e :: d :: ds)
  | twice (d : Dif) (ds : List Dif) : SameAll (d :: d :: ds) (d :: ds)
  | just (n : Nat) (r : Name) (u : Bool) (t : Target) (ds : List Dif) :
      SameAll (.mk (.just n) r u t :: ds) (.mk (.least n) r u t :: .mk (.most n) r u t :: ds)
  | cons (q : Quant) (r : Name) (u : Bool) {s t : Target} {ds es : List Dif} : Target.Same s t → SameAll ds es → SameAll (.mk q r u s :: ds) (.mk q r u t :: es)
end

/-! ## The number -/

abbrev Colours := Name → UInt64

def inOne (l : List UInt64) : UInt64 := l.foldl mixHash 7
def inOrder' (l : List UInt64) : List UInt64 := l.mergeSort fun a b => decide (a ≤ b)
def once' : List UInt64 → List UInt64
  | [] => []
  | a :: l => if a ∈ once' l then once' l else a :: once' l
/-- The order and the repetition do not count. -/
def inAny (l : List UInt64) : UInt64 := inOne (inOrder' (once' l))

/-- Of what both ends tell: their numbers, and what each tells by itself. -/
def sentence (n a d : Bool) (s t : UInt64) (told : List UInt64) : UInt64 :=
  inOne [4, hash n, hash a, hash d, if a || d then inOne [s, t] else inAny told]
def amounts (r u t : UInt64) : Quant → List UInt64
  | .no => [inOne [hash 0, r, u, t]] | .least n => [inOne [hash (2 * n + 1), r, u, t]] | .most n => [inOne [hash (2 * n + 2), r, u, t]]
  -- "Exactly" is "at least" and "at most".
  | .just n => [inOne [hash (2 * n + 1), r, u, t], inOne [hash (2 * n + 2), r, u, t]]

mutual
def Target.look (c : Colours) : Target → UInt64
  | .word n => inOne [5, c n, inAny []]
  | .con g ds => inOne [5, c g, inAny (lookAll c ds)]
  | .itself => 2
  | .outer k _ => inOne [8, hash k]
  | .lit n => inOne [3, hash n]
  | .said n a d s t => sentence n a d (s.look c) (t.look c) (s.apart c ++ t.apart c)
/-- What it tells, each by itself. -/
def Target.apart (c : Colours) : Target → List UInt64
  | .word n => [inOne [c n]]
  | .con g ds => inOne [c g] :: lookAll c ds
  | _ => []
def Dif.look (c : Colours) : Dif → List UInt64
  | .mk q r u t => amounts (c r) (hash u) (t.look c) q
def lookAll (c : Colours) : List Dif → List UInt64
  | [] => []
  | d :: ds => d.look c ++ lookAll c ds
end

mutual
def Target.names : Target → List Name
  | .word n => [n]
  | .con g ds => g :: namesAll ds
  | .said _ _ _ s t => s.names ++ t.names
  | _ => []
def Dif.names : Dif → List Name
  | .mk _ r _ t => r :: t.names
def namesAll : List Dif → List Name
  | [] => []
  | d :: ds => d.names ++ namesAll ds
end

/-! ## The same content has the same number -/

theorem inOrder_perm {l k : List UInt64} (h : l.Perm k) : inOrder' l = inOrder' k := by
  have sorted (l : List UInt64) : (inOrder' l).Pairwise (fun a b => decide (a ≤ b) = true) :=
    List.pairwise_mergeSort (fun a b c h h' => by simp at *; exact UInt64.le_trans h h') (fun a b => by simp; exact UInt64.le_total a b) l
  exact List.Perm.eq_of_pairwise (fun a b _ _ h h' => UInt64.le_antisymm (by simpa using h) (by simpa using h')) (sorted l) (sorted k)
    (((List.mergeSort_perm l _).trans h).trans (List.mergeSort_perm k _).symm)

theorem mem_once {a : UInt64} : {l : List UInt64} → (a ∈ once' l ↔ a ∈ l)
  | [] => Iff.rfl
  | b :: l => by
    unfold once'; split
    · next h => rw [mem_once, List.mem_cons]; exact ⟨.inr, fun h' => h'.elim (fun e => e ▸ mem_once.1 h) id⟩
    · rw [List.mem_cons, List.mem_cons, mem_once]

theorem nodup_once : (l : List UInt64) → (once' l).Nodup
  | [] => .nil
  | b :: l => by
    unfold once'; split
    · exact nodup_once l
    · next h => exact List.nodup_cons.2 ⟨h, nodup_once l⟩

theorem inAny_same {l k : List UInt64} (h : ∀ a, a ∈ l ↔ a ∈ k) : inAny l = inAny k :=
  congrArg inOne (inOrder_perm ((List.perm_ext_iff_of_nodup (nodup_once l) (nodup_once k)).2 fun a => by rw [mem_once, mem_once, h]))

theorem lookAll_append (c : Colours) (ds es : List Dif) : lookAll c (ds ++ es) = lookAll c ds ++ lookAll c es := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [List.cons_append, lookAll, ih, List.append_assoc]

theorem namesAll_append (ds es : List Dif) : namesAll (ds ++ es) = namesAll ds ++ namesAll es := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [List.cons_append, namesAll, ih, List.append_assoc]

mutual
theorem Target.Same.both (c : Colours) {s t : Target} : s.Same t → s.look c = t.look c ∧ ∀ a, a ∈ s.apart c ↔ a ∈ t.apart c
  | .refl _ => ⟨rfl, fun _ => Iff.rfl⟩
  | .symm h => let h := Target.Same.both c h; ⟨h.1.symm, fun a => (h.2 a).symm⟩
  | .trans h h' => let h := Target.Same.both c h; let h' := Target.Same.both c h'; ⟨h.1.trans h'.1, fun a => (h.2 a).trans (h'.2 a)⟩
  | .bare n => ⟨rfl, fun _ => Iff.rfl⟩
  | .outer .. => ⟨rfl, fun _ => Iff.rfl⟩
  | .con g h => ⟨by simp only [Target.look, inAny_same (SameAll.look c h)], fun a => by simp only [Target.apart, List.mem_cons, SameAll.look c h a]⟩
  | @Target.Same.said n a d s s' t t' h h' => by
    have h := Target.Same.both c h
    have h' := Target.Same.both c h'
    have e : inAny (s.apart c ++ t.apart c) = inAny (s'.apart c ++ t'.apart c) :=
      inAny_same fun x => by simp only [List.mem_append, h.2 x, h'.2 x]
    refine ⟨?_, fun _ => Iff.rfl⟩
    simp only [Target.look, h.1, h'.1, sentence, e]
  | .shared n e h => by
    refine ⟨?_, fun _ => Iff.rfl⟩
    have h := SameAll.look c h
    simp only [lookAll_append, List.mem_append] at h
    simp only [Target.look, sentence, Bool.or_self, Bool.false_eq_true, ite_false]
    rw [inAny_same fun x => ?_]
    simp only [Target.apart, List.mem_append, List.mem_cons]
    have h := h x
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> grind
theorem SameAll.look (c : Colours) {ds es : List Dif} : SameAll ds es → ∀ a, a ∈ lookAll c ds ↔ a ∈ lookAll c es
  | .refl _ => fun _ => Iff.rfl
  | .symm h => fun a => (SameAll.look c h a).symm
  | .trans h h' => fun a => (SameAll.look c h a).trans (SameAll.look c h' a)
  | .swap d e ds => fun a => by simp only [lookAll, List.mem_append]; exact ⟨fun | .inl h => .inr (.inl h) | .inr (.inl h) => .inl h | .inr (.inr h) => .inr (.inr h),
      fun | .inl h => .inr (.inl h) | .inr (.inl h) => .inl h | .inr (.inr h) => .inr (.inr h)⟩
  | .twice d ds => fun a => by simp only [lookAll, List.mem_append]; exact ⟨fun | .inl h => .inl h | .inr h => h, .inr⟩
  | .just n r u t ds => fun a => by simp only [lookAll, Dif.look, amounts, List.cons_append, List.nil_append]
  | .cons q r u h h' => fun a => by simp only [lookAll, Dif.look, List.mem_append, (Target.Same.both c h).1, SameAll.look c h' a]
end

mutual
theorem Target.Same.names {s t : Target} : s.Same t → ∀ n, n ∈ s.names ↔ n ∈ t.names
  | .refl _ => fun _ => Iff.rfl
  | .symm h => fun n => (Target.Same.names h n).symm
  | .trans h h' => fun n => (Target.Same.names h n).trans (Target.Same.names h' n)
  | .bare n => fun _ => Iff.rfl
  | .outer .. => fun _ => Iff.rfl
  | .con g h => fun n => by simp only [Target.names, List.mem_cons, SameAll.names h n]
  | .shared _ e h => fun n => by
    have h := SameAll.names h n
    simp only [namesAll_append, List.mem_append] at h
    simp only [Target.names, List.mem_append, List.mem_cons]
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> grind
  | .said _ _ _ h h' => fun n => by simp only [Target.names, List.mem_append, Target.Same.names h n, Target.Same.names h' n]
theorem SameAll.names {ds es : List Dif} : SameAll ds es → ∀ n, n ∈ namesAll ds ↔ n ∈ namesAll es
  | .refl _ => fun _ => Iff.rfl
  | .symm h => fun n => (SameAll.names h n).symm
  | .trans h h' => fun n => (SameAll.names h n).trans (SameAll.names h' n)
  | .swap d e ds => fun a => by simp only [namesAll, List.mem_append]; exact ⟨fun | .inl h => .inr (.inl h) | .inr (.inl h) => .inl h | .inr (.inr h) => .inr (.inr h),
      fun | .inl h => .inr (.inl h) | .inr (.inl h) => .inl h | .inr (.inr h) => .inr (.inr h)⟩
  | .twice d ds => fun a => by simp only [namesAll, List.mem_append]; exact ⟨fun | .inl h => .inl h | .inr h => h, .inr⟩
  | .just n r u t ds => fun a => by simp only [namesAll, Dif.names, List.mem_append]; exact ⟨fun | .inl h => .inl h | .inr h => .inr (.inr h), fun | .inl h => .inl h | .inr h => h⟩
  | .cons q r u h h' => fun a => by simp only [namesAll, Dif.names, List.mem_append, List.mem_cons, Target.Same.names h a, SameAll.names h' a]
end

theorem Target.Same.look (c : Colours) {s t : Target} (h : s.Same t) : s.look c = t.look c := (h.both c).1

/-! ## With the words written out

A word is written out once, when it is made; those that are made of it take over what it came down to. -/

/-- The colour of a name by itself. -/
def hue : Colours := fun n => hash n

/-- What a word comes down to: its first genus and all its differentiae, with every word in them written out, and how they look. -/
structure Whole where
  genus : Name
  difs : List Dif
  looks : List UInt64
  right : looks = lookAll hue difs

abbrev Known := Name → Option Whole

mutual
/-- With every word that is made of others written out. -/
def Target.filled (k : Known) : Target → Target
  | .word n => match k n with | some w => .con w.genus w.difs | none => .word n
  | .con g ds => match k g with | some w => .con w.genus (w.difs ++ filledAll k ds) | none => .con g (filledAll k ds)
  | .said n a d s t => .said n a d (s.filled k) (t.filled k)
  | t => t
def Dif.filled (k : Known) : Dif → Dif
  | .mk q r u t => .mk q r u (t.filled k)
def filledAll (k : Known) : List Dif → List Dif
  | [] => []
  | d :: ds => d.filled k :: filledAll k ds
end

mutual
/-- The number of a concept as it is written, without writing it out. -/
def Target.seen (k : Known) : Target → UInt64
  | .word n => match k n with | some w => inOne [5, hue w.genus, inAny w.looks] | none => inOne [5, hue n, inAny []]
  | .con g ds => match k g with | some w => inOne [5, hue w.genus, inAny (w.looks ++ seenAll k ds)] | none => inOne [5, hue g, inAny (seenAll k ds)]
  | .said n a d s t => sentence n a d (s.seen k) (t.seen k) (s.seenApart k ++ t.seenApart k)
  | .itself => 2
  | .outer i _ => inOne [8, hash i]
  | .lit n => inOne [3, hash n]
def Target.seenApart (k : Known) : Target → List UInt64
  | .word n => match k n with | some w => inOne [hue w.genus] :: w.looks | none => [inOne [hue n]]
  | .con g ds => match k g with | some w => inOne [hue w.genus] :: (w.looks ++ seenAll k ds) | none => inOne [hue g] :: seenAll k ds
  | _ => []
def Dif.seen (k : Known) : Dif → List UInt64
  | .mk q r u t => amounts (hue r) (hash u) (t.seen k) q
def seenAll (k : Known) : List Dif → List UInt64
  | [] => []
  | d :: ds => d.seen k ++ seenAll k ds
end

mutual
theorem Target.seen_right (k : Known) : (t : Target) → t.seen k = (t.filled k).look hue
  | .word n => by
    simp only [Target.seen, Target.filled]
    cases k n with
    | none => rfl
    | some w => simp only [Target.look, w.right]
  | .con g ds => by
    simp only [Target.seen, Target.filled]
    cases k g with
    | none => simp only [Target.look, seenAll_right k ds]
    | some w => simp only [Target.look, w.right, lookAll_append, seenAll_right k ds]
  | .said n a d s t => by simp only [Target.seen, Target.filled, Target.look, Target.seen_right k s, Target.seen_right k t, Target.seenApart_right k s, Target.seenApart_right k t]
  | .itself | .outer .. | .lit _ => rfl
theorem Target.seenApart_right (k : Known) : (t : Target) → t.seenApart k = (t.filled k).apart hue
  | .word n => by
    simp only [Target.seenApart, Target.filled]
    cases k n with
    | none => rfl
    | some w => simp only [Target.apart, w.right]
  | .con g ds => by
    simp only [Target.seenApart, Target.filled]
    cases k g with
    | none => simp only [Target.apart, seenAll_right k ds]
    | some w => simp only [Target.apart, w.right, lookAll_append, seenAll_right k ds]
  | .said .. | .itself | .outer .. | .lit _ => rfl
theorem Dif.seen_right (k : Known) : (d : Dif) → d.seen k = (d.filled k).look hue
  | .mk q r u t => by simp only [Dif.seen, Dif.filled, Dif.look, Target.seen_right k t]
theorem seenAll_right (k : Known) : (ds : List Dif) → seenAll k ds = lookAll hue (filledAll k ds)
  | [] => rfl
  | d :: ds => by simp only [seenAll, filledAll, lookAll, Dif.seen_right k d, seenAll_right k ds]
end

/-- What a word of this form comes down to. -/
def Whole.of (k : Known) (g : Name) (ds : List Dif) : Whole := match k g with
  | some w => ⟨w.genus, w.difs ++ filledAll k ds, w.looks ++ seenAll k ds, by rw [lookAll_append, w.right, seenAll_right]⟩
  | none => ⟨g, filledAll k ds, seenAll k ds, seenAll_right k ds⟩

/-- A word stands for what it comes down to and for nothing else. -/
theorem Whole.of_right (k : Known) (g : Name) (ds : List Dif) : (Target.con g ds).filled k = .con (Whole.of k g ds).genus (Whole.of k g ds).difs := by
  simp only [Target.filled, Whole.of]
  cases k g <;> rfl

/-- Two that are the same content once written out have one number. So where the numbers differ, the contents do. -/
theorem same_found (k : Known) {s t : Target} (h : (s.filled k).Same (t.filled k)) : s.seen k = t.seen k := by
  rw [Target.seen_right, Target.seen_right, h.look hue]

/-! ## The words that were made -/

/-- The number of a word or a record, and for a word what it comes down to. -/
structure Digest where
  number : UInt64
  whole : Option Whole := none

/-- For words and records made of morphisms only. Two of them have the same content just when the numbers agree. -/
initialize digests : SimplePersistentEnvExtension (Name × Option Digest) (Std.HashMap Name Digest) ←
  let add (m : Std.HashMap Name Digest) (e : Name × Option Digest) := match e.2 with | some s => m.insert e.1 s | none => m.erase e.1
  registerSimplePersistentEnvExtension { addEntryFn := add, addImportedFn := fun a => a.foldl (fun m l => l.foldl add m) {} }

abbrev Digests := Std.HashMap Name Digest
def Digests.known (m : Digests) : Known := fun n => m[n]? >>= (·.whole)

mutual
/-- Is it said with morphisms only, and is what each word in it comes down to known? Then what is written the same is the same content, and what is
written otherwise is another. -/
def Target.plain (b : Book) (m : Digests) : Target → Bool
  | .said _ _ _ x y => x.plain b m && y.plain b m
  | .word n => (m.known n).isSome || (b.form? n).isNone
  | .con g ds => ((m.known g).isSome || (b.form? g).isNone) && plainAll b m ds
  | _ => true
def Dif.plain (b : Book) (m : Digests) : Dif → Bool
  | .mk _ r _ t => ((b.find? (·.name == r)).any (·.ends.isSome)) && t.plain b m
def plainAll (b : Book) (m : Digests) : List Dif → Bool
  | [] => true
  | d :: ds => d.plain b m && plainAll b m ds
end

/-- A word of this form. -/
def Digests.word (m : Digests) (b : Book) (g : Name) (ds : List Dif) : Option Digest :=
  if (Target.con g ds).plain b m then some ⟨(Target.con g ds).seen m.known, some (Whole.of m.known g ds)⟩ else none

/-- An object, which is made of no other word. -/
def Digests.object (m : Digests) (n : Name) : Digest := ⟨(Target.word n).seen m.known, none⟩

/-- A record of this statement. -/
def Digests.claim (m : Digests) (b : Book) (s : Statement) : Option Digest :=
  let form : Target → Bool | .word _ | .con .. => true | _ => false
  let t : Target := .said s.norm s.all s.denied s.subject s.says
  if form s.subject && form s.says && t.plain b m then some ⟨t.seen m.known, none⟩ else none

end Cscl
