import Evidence.Trait.Digester

/-! Takes what is laid down and gives a way to swap names that leaves it as it is, if there is one: what is swapped is told apart by nothing but
its name.

What such a way is, is said first, without the search; at the end stands the proof that the search misses none (`swapped_found`). -/

set_option autoImplicit false

open Lean

namespace Cscl

/-- One thing laid down: what a morphism goes from and to, or a claim. All words that have a form are written out. -/
inductive Told where
  | ends (f : Name) (x y : Target)
  | claim (s : Target)

/-! ## What it is to be the same but for the names -/

mutual
def Target.rename (p : Name → Name) : Target → Target
  | .word n => .word (p n)
  | .con g ds => .con (p g) (renameAll p ds)
  | .itself => .itself
  | .outer k n => .outer k n
  | .lit n => .lit n
  | .said n a d s t => .said n a d (s.rename p) (t.rename p)
def Dif.rename (p : Name → Name) : Dif → Dif
  | .mk q r u t => .mk q (p r) u (t.rename p)
def renameAll (p : Name → Name) : List Dif → List Dif
  | [] => []
  | d :: ds => d.rename p :: renameAll p ds
end

def Told.rename (p : Name → Name) : Told → Told
  | .ends f x y => .ends (p f) (x.rename p) (y.rename p)
  | .claim s => .claim (s.rename p)

inductive Told.Same : Told → Told → Prop where
  | ends (f : Name) {x x' y y' : Target} : x.Same x' → y.Same y' → Told.Same (.ends f x y) (.ends f x' y')
  | claim {s s' : Target} : s.Same s' → Told.Same (.claim s) (.claim s')

/-- Names can be swapped by `p`: it takes names to names, each to its own; those of `ns` stay among these, a morphism stays a morphism; and what is
laid down is, all in all, what was laid down before. -/
structure Swaps (ns : List Name) (kind : Name → Bool) (laid : List Told) (p : Name → Name) : Prop where
  own : ∀ a b, p a = p b → a = b
  among : (ns.map p).Perm ns
  kinds : ∀ n, kind (p n) = kind n
  goes : ∃ to' : Told → Told, (∀ t, t ∈ laid → (t.rename p).Same (to' t)) ∧ (laid.map to').Perm laid

/-! ## The search

Each name gets a number, its colour, by where it stands in what is laid down, until no more are told apart. Of two names of the same colour it is then
tried whether one can be put for the other: each is marked, and so on with the names that are still alike. -/

def Told.look (c : Colours) : Told → UInt64
  | .ends f x y => inOne [6, c f, x.look c, y.look c]
  | .claim s => inOne [7, s.look c]

def Told.names : Told → List Name
  | .ends f x y => f :: (x.names ++ y.names)
  | .claim s => s.names

/-- What is laid down, with the names in it at hand. -/
structure Laid where
  told : Told
  names : Std.HashSet Name

def Told.laid (t : Told) : Laid := ⟨t, .ofList t.names⟩

def mark (c : Colours) (n : Name) (v : UInt64) : Colours := fun m => if m = n then v else c m

/-- The colours of the names, worked out once. -/
abbrev Table := Std.HashMap Name UInt64
def Table.of (t : Table) : Colours := fun n => t.getD n 1
def table (ns : List Name) (f : Colours) : Table := ns.foldl (fun m n => m.insert n (f n)) {}

/-- What a name looks like: what is laid down of it, seen with the name marked. -/
def seenAs (laid : List Laid) (c : Colours) (n : Name) : UInt64 :=
  inOne (c n :: inOrder' ((laid.filter (·.names.contains n)).map (·.told.look (mark c n (mixHash 11 (c n))))))

def palette (ns : List Name) (c : Colours) : List UInt64 := inOrder' (ns.map c)
def sights (laid : List Laid) (c : Colours) : List UInt64 := inOrder' (laid.map (·.told.look c))

def settledIn (laid : List Laid) (ns : List Name) : Nat → Table → Table
  | 0, c => c
  | k + 1, c =>
    let c' := table ns (seenAs laid c.of)
    if (once' (palette ns c.of)).length < (once' (palette ns c'.of)).length then settledIn laid ns k c' else c

/-- Ways to go on from two colourings that look alike: `left` are the names that are still to be looked at. -/
def carriesOn (laid : List Laid) (ns : List Name) : List Name → Table → Table → Option (List (Name × Name))
  | [], c, d => some (ns.filterMap fun n => (ns.find? fun m => d.of m == c.of n).map (n, ·))
  | n :: left, c, d =>
    if (ns.filter fun m => c.of m == c.of n).length ≤ 1 then carriesOn laid ns left c d else
    (ns.filter fun m => d.of m == c.of n).findSome? fun m =>
      let c' := settledIn laid ns ns.length (c.insert n (mixHash 13 (c.of n)))
      let d' := settledIn laid ns ns.length (d.insert m (mixHash 13 (c.of n)))
      if palette ns c'.of = palette ns d'.of ∧ sights laid c'.of = sights laid d'.of then carriesOn laid ns left c' d' else none

/-- A way to swap names that moves some name: each with the one it is taken to. -/
def swapped (ns : List Name) (kind : Name → Bool) (told : List Told) : Option (List (Name × Name)) :=
  let laid := told.map Told.laid
  let c := settledIn laid ns ns.length (table ns fun n => if kind n then 21 else 20)
  ns.findSome? fun n => (ns.filter fun m => m != n && c.of m == c.of n).findSome? fun m =>
    let c' := settledIn laid ns ns.length (c.insert n 17)
    let d' := settledIn laid ns ns.length (c.insert m 17)
    if palette ns c'.of = palette ns d'.of ∧ sights laid c'.of = sights laid d'.of then carriesOn laid ns ns c' d' else none

/-! ## The search misses none -/

mutual
theorem Target.look_rename (p : Name → Name) (c : Colours) : (t : Target) → (t.rename p).look c = t.look fun n => c (p n)
  | .word n => rfl
  | .con g ds => by simp only [Target.rename, Target.look, look_renameAll p c ds]
  | .itself | .outer .. | .lit _ => rfl
  | .said n a d s t => by simp only [Target.rename, Target.look, Target.look_rename p c s, Target.look_rename p c t, Target.apart_rename p c s, Target.apart_rename p c t]
theorem Target.apart_rename (p : Name → Name) (c : Colours) : (t : Target) → (t.rename p).apart c = t.apart fun n => c (p n)
  | .word _ => rfl
  | .con g ds => by simp only [Target.rename, Target.apart, look_renameAll p c ds]
  | .said .. | .itself | .outer .. | .lit _ => rfl
theorem Dif.look_rename (p : Name → Name) (c : Colours) : (d : Dif) → (d.rename p).look c = d.look fun n => c (p n)
  | .mk q r u t => by simp only [Dif.rename, Dif.look, Target.look_rename p c t]
theorem look_renameAll (p : Name → Name) (c : Colours) : (ds : List Dif) → lookAll c (renameAll p ds) = lookAll (fun n => c (p n)) ds
  | [] => rfl
  | d :: ds => by simp only [renameAll, lookAll, Dif.look_rename p c d, look_renameAll p c ds]
end

mutual
theorem Target.names_rename (p : Name → Name) : (t : Target) → (t.rename p).names = t.names.map p
  | .word n => rfl
  | .con g ds => by simp only [Target.rename, Target.names, names_renameAll p ds, List.map]
  | .itself | .outer .. | .lit _ => rfl
  | .said n a d s t => by simp only [Target.rename, Target.names, Target.names_rename p s, Target.names_rename p t, List.map_append]
theorem Dif.names_rename (p : Name → Name) : (d : Dif) → (d.rename p).names = d.names.map p
  | .mk q r u t => by simp only [Dif.rename, Dif.names, Target.names_rename p t, List.map]
theorem names_renameAll (p : Name → Name) : (ds : List Dif) → namesAll (renameAll p ds) = (namesAll ds).map p
  | [] => rfl
  | d :: ds => by simp only [renameAll, namesAll, Dif.names_rename p d, names_renameAll p ds, List.map_append]
end

/-- Seen after the names are swapped, a thing looks as it did before with the colours swapped back. -/
theorem Told.same_look {p : Name → Name} {t t' : Told} (h : (t.rename p).Same t') (c : Colours) : t'.look c = t.look fun n => c (p n) := by
  cases h' : t <;> subst h' <;> cases h
  · next h h' => simp only [Told.look, ← h.look c, ← h'.look c, Target.look_rename]
  · next h => simp only [Told.look, ← h.look c, Target.look_rename]

theorem Told.same_names {p : Name → Name} (own : ∀ a b, p a = p b → a = b) {t t' : Told} (h : (t.rename p).Same t') (n : Name) :
    t'.laid.names.contains (p n) = t.laid.names.contains n := by
  have back (l : List Name) : p n ∈ l.map p ↔ n ∈ l :=
    ⟨fun h => let ⟨_, h, e⟩ := List.mem_map.1 h; own _ _ e ▸ h, List.mem_map_of_mem⟩
  have : p n ∈ t'.names ↔ n ∈ t.names := by
    cases h' : t <;> subst h' <;> cases h
    · next h h' => simp only [Told.names, List.mem_cons, List.mem_append, ← h.names, ← h'.names, Target.names_rename, back, own _ _ |> fun h => (⟨h, congrArg p⟩ : _ ↔ _)]
    · next h => simp only [Told.names, ← h.names, Target.names_rename, back]
  simp only [Told.laid, Std.HashSet.contains_ofList, List.contains_eq_mem, this]

theorem table_get (ns : List Name) (f : Colours) (n : Name) : (table ns f).of n = if n ∈ ns then f n else 1 := by
  have go (l : List Name) (m : Std.HashMap Name UInt64) : (l.foldl (fun m n => m.insert n (f n)) m).getD n 1 = if n ∈ l then f n else m.getD n 1 := by
    induction l generalizing m with
    | nil => simp
    | cons a l ih =>
      rw [List.foldl_cons, ih, Std.HashMap.getD_insert]
      by_cases h : n ∈ l
      · simp only [h, ite_true, List.mem_cons, or_true]
      · by_cases e : a = n
        · subst e; simp [h]
        · have e' : ¬n = a := fun x => e x.symm
          simp [h, e, e']
  have := go ns {}
  simp only [Std.HashMap.getD_empty] at this
  exact this

section
variable {ns : List Name} {kind : Name → Bool} {told : List Told} {p : Name → Name}

/-- Two colourings that are one and the same but for the swapping. -/
def Agree (p : Name → Name) (c d : Colours) : Prop := ∀ n, d (p n) = c n

theorem Swaps.mem (s : Swaps ns kind told p) (n : Name) : p n ∈ ns ↔ n ∈ ns := by
  rw [← s.among.mem_iff]
  exact ⟨fun h => let ⟨_, h, e⟩ := List.mem_map.1 h; s.own _ _ e ▸ h, List.mem_map_of_mem⟩

theorem Swaps.marks (s : Swaps ns kind told p) {c d : Colours} (h : Agree p c d) (n : Name) (v : UInt64) : Agree p (mark c n v) (mark d (p n) v) := by
  intro m
  by_cases e : m = n
  · simp [mark, e]
  · have e' : ¬p m = p n := fun h => e (s.own _ _ h)
    simp only [mark, e, e', ite_false, h m]

theorem of_insert (c : Table) (n : Name) (v : UInt64) : Table.of (c.insert n v) = mark c.of n v := by
  funext m
  simp only [Table.of, mark, Std.HashMap.getD_insert]
  by_cases e : n = m
  · simp [e]
  · have e' : ¬m = n := fun h => e h.symm
    simp [e, e']

theorem Swaps.palettes (s : Swaps ns kind told p) {c d : Colours} (h : Agree p c d) : palette ns c = palette ns d := by
  have : ns.map c = (ns.map p).map d := by rw [List.map_map]; exact List.map_congr_left fun n _ => (h n).symm
  exact inOrder_perm (this ▸ s.among.map d)

/-- What is laid down, or what is picked from it alike on both sides, looks the same on both, up to the order. -/
theorem Swaps.looks (s : Swaps ns kind told p) {c d : Colours} (h : Agree p c d) (q r : Laid → Bool)
    (alike : ∀ t t' : Told, (t.rename p).Same t' → r t'.laid = q t.laid) :
    (((told.map Told.laid).filter q).map (·.told.look c)).Perm (((told.map Told.laid).filter r).map (·.told.look d)) := by
  obtain ⟨to', same, all⟩ := s.goes
  have here (l : List Told) (hl : ∀ t, t ∈ l → (t.rename p).Same (to' t)) :
      ((l.map Told.laid).filter q).map (·.told.look c) = (((l.map to').map Told.laid).filter r).map (·.told.look d) := by
    induction l with
    | nil => rfl
    | cons t l ih =>
      have st := hl t (.head _)
      have look : (to' t).laid.told.look d = t.laid.told.look c := (Told.same_look st d).trans (congrArg (t.look ·) (funext h))
      have rest := ih fun t h => hl t (.tail _ h)
      simp only [List.map_cons, List.filter_cons, alike t _ st]
      split
      · simp only [List.map_cons, look, rest]
      · exact rest
  rw [here told same]
  exact ((all.map _).filter _).map _

theorem Swaps.sights (s : Swaps ns kind told p) {c d : Colours} (h : Agree p c d) :
    Cscl.sights (told.map Told.laid) c = Cscl.sights (told.map Told.laid) d := by
  have := s.looks h (fun _ => true) (fun _ => true) fun _ _ _ => rfl
  rw [List.filter_eq_self.2 fun _ _ => rfl] at this
  exact inOrder_perm this

theorem Swaps.seen (s : Swaps ns kind told p) {c d : Colours} (h : Agree p c d) (n : Name) :
    seenAs (told.map Told.laid) d (p n) = seenAs (told.map Told.laid) c n := by
  unfold seenAs
  rw [h n]
  exact congrArg (fun l => inOne (c n :: l)) (inOrder_perm (s.looks (s.marks h n _) (·.names.contains n) (·.names.contains (p n))
    fun _ _ st => Told.same_names s.own st n)).symm

theorem Swaps.fixes (s : Swaps ns kind told p) {f g : Colours} (h : ∀ n, g (p n) = f n) : Agree p (table ns f).of (table ns g).of := by
  intro n
  simp only [table_get, s.mem, h]

theorem Swaps.settles (s : Swaps ns kind told p) (k : Nat) {c d : Table} (h : Agree p c.of d.of) :
    Agree p (settledIn (told.map Told.laid) ns k c).of (settledIn (told.map Told.laid) ns k d).of := by
  induction k generalizing c d with
  | zero => exact h
  | succ k ih =>
    have h' := s.fixes (s.seen h)
    unfold settledIn
    simp only [s.palettes h, s.palettes h']
    split
    · exact ih h'
    · exact h

theorem Swaps.insert (s : Swaps ns kind told p) (k : Nat) {c d : Table} (h : Agree p c.of d.of) (n : Name) (v : UInt64) :
    Agree p (settledIn (told.map Told.laid) ns k (c.insert n v)).of (settledIn (told.map Told.laid) ns k (d.insert (p n) v)).of :=
  s.settles k (by rw [of_insert, of_insert]; exact s.marks h n v)

theorem Swaps.carries (s : Swaps ns kind told p) (left : List Name) (within : ∀ n, n ∈ left → n ∈ ns) {c d : Table} (h : Agree p c.of d.of) :
    (carriesOn (told.map Told.laid) ns left c d).isSome = true := by
  induction left generalizing c d with
  | nil => rfl
  | cons n left ih =>
    have rest := fun m h => within m (.tail _ h)
    unfold carriesOn
    split
    · exact ih rest h
    · refine List.findSome?_isSome_iff.2 ⟨p n, List.mem_filter.2 ⟨(s.mem n).2 (within n (.head _)), by simp [h n]⟩, ?_⟩
      have h' := s.insert ns.length h n (mixHash 13 (c.of n))
      simp only [s.palettes h', s.sights h', and_self, ite_true]
      exact ih rest h'

/-- Where names can be swapped so that one of `ns` is moved, and all that is laid down stays what it was, the search finds a way. So where it finds
none, nothing is told apart by its name alone. -/
theorem swapped_found (s : Swaps ns kind told p) {n : Name} (here : n ∈ ns) (moved : p n ≠ n) : (swapped ns kind told).isSome = true := by
  have start : Agree p (table ns fun n => if kind n then 21 else 20).of (table ns fun n => if kind n then 21 else 20).of :=
    s.fixes fun n => by rw [s.kinds]
  have h := s.settles ns.length start
  unfold swapped
  refine List.findSome?_isSome_iff.2 ⟨n, here, List.findSome?_isSome_iff.2 ⟨p n, List.mem_filter.2 ⟨(s.mem n).2 here, by simp [moved, h n]⟩, ?_⟩⟩
  have h' := s.insert ns.length h n 17
  simp only [s.palettes h', s.sights h', and_self, ite_true]
  exact s.carries ns (fun _ h => h) h'

end

end Cscl
