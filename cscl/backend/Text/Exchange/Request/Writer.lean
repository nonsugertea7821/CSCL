import Evidence.Model.Decider
import Evidence.Model.Joiner
import Evidence.Model.Holder
import Evidence.Model.Stager
import Evidence.Reason.Solver
import Text.Exchange.Request.Certifier

/-! Takes a description of a file and writes the one file that falls under it.

A file that has not run is a state, so it is described like any other: which bytes it has, where each stands and what it is worth. If the
description leaves one file only, writing it takes no choice; if it leaves more, it is refused. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- Why the conditions below leave one file only. `d` are the places and values that are told, `p` says of a byte that it is in the
file. If no place is told twice, each told byte is there, a byte has one place and one value, and there are no more bytes than told,
then every byte of the file is one that is told. -/
theorem told_is_all {A : Type} (p : A → Prop) (place worth : A → Nat → Prop)
    (onePlace : ∀ x, p x → ∀ i j, place x i → place x j → i = j) (oneWorth : ∀ x, p x → ∀ i j, worth x i → worth x j → i = j)
    (d : List (Nat × Nat)) (apart : (d.map (·.1)).Nodup) (told : ∀ t ∈ d, ∃ x, p x ∧ place x t.1 ∧ worth x t.2)
    (most : ¬ ∃ l : List A, l.length = d.length + 1 ∧ l.Nodup ∧ ∀ x ∈ l, p x) :
    ∀ x, p x → ∀ i v, place x i → worth x v → (i, v) ∈ d := by
  have pick : ∀ d : List (Nat × Nat), (d.map (·.1)).Nodup → (∀ t ∈ d, ∃ x, p x ∧ place x t.1 ∧ worth x t.2) →
      ∃ l : List A, l.length = d.length ∧ l.Nodup ∧ ∀ x ∈ l, p x ∧ ∃ t ∈ d, place x t.1 ∧ worth x t.2 := by
    intro d
    induction d with
    | nil => intro _ _; exact ⟨[], rfl, List.nodup_nil, fun x h => absurd h (List.not_mem_nil)⟩
    | cons t d ih =>
      intro ha ht
      rw [List.map_cons, List.nodup_cons] at ha
      obtain ⟨l, hn, hd, hl⟩ := ih ha.2 fun t h => ht t (List.mem_cons_of_mem _ h)
      obtain ⟨x, hx, hp, hw⟩ := ht t List.mem_cons_self
      refine ⟨x :: l, by simp [hn], List.nodup_cons.mpr ⟨fun hm => ?_, hd⟩, fun y hy => ?_⟩
      · obtain ⟨_, u, hu, hq, _⟩ := hl x hm
        exact ha.1 (List.mem_map.mpr ⟨u, hu, (onePlace x hx _ _ hq hp)⟩)
      · cases List.mem_cons.mp hy with
        | inl h => subst h; exact ⟨hx, t, List.mem_cons_self, hp, hw⟩
        | inr h => obtain ⟨a, u, hu, b⟩ := hl y h; exact ⟨a, u, List.mem_cons_of_mem _ hu, b⟩
  obtain ⟨l, hn, hd, hl⟩ := pick d apart told
  intro x hx i v hi hv
  by_cases h : x ∈ l
  · obtain ⟨_, t, ht, hp, hw⟩ := hl x h
    have e : (i, v) = t := Prod.ext (onePlace x hx _ _ hi hp) (oneWorth x hx _ _ hv hw)
    exact e ▸ ht
  · exact absurd ⟨x :: l, by simp [hn], List.nodup_cons.mpr ⟨h, hd⟩, fun y hy =>
      (List.mem_cons.mp hy).elim (fun e => e ▸ hx) fun h => (hl y h).1⟩ most

theorem worth_there {S : Type} (rests : S → S → Prop) (odd : S → Prop) : (n : Nat) → (s : S) → Wide rests n s → ∃ v, Worth rests odd n s v
  | 0, s, _ => (Classical.em (odd s)).elim (fun h => ⟨1, .inl ⟨h, rfl⟩⟩) fun h => ⟨0, .inr ⟨h, rfl⟩⟩
  | n + 1, s, ⟨t, ht, hw⟩ =>
    let ⟨w, h⟩ := worth_there rests odd n t hw
    (Classical.em (odd s)).elim (fun o => ⟨_, t, w, ht, h, .inl ⟨o, rfl⟩⟩) fun o => ⟨_, t, w, ht, h, .inr ⟨o, rfl⟩⟩

/-- What the four rules of the next row say, taken together: it stands for the next number. -/
theorem next_worth {S : Type} (rests next : S → S → Prop) (odd : S → Prop) (one : ∀ s t u, rests s t → rests s u → t = u)
    (up : ∀ s t, next s t → ¬ odd s → odd t) (kept : ∀ s t r, next s t → ¬ odd s → rests s r → rests t r)
    (down : ∀ s t, next s t → odd s → ¬ odd t) (carried : ∀ s t, next s t → odd s → ∃ r r', rests s r ∧ next r r' ∧ rests t r') :
    ∀ n s t v, Wide rests n s → Wide rests n t → next s t → Worth rests odd n t v → ∃ w, Worth rests odd n s w ∧ v = w + 1 := by
  intro n
  induction n with
  | zero =>
    intro s t v hs _ hn hv
    by_cases o : odd s
    · obtain ⟨r, _, hr, _⟩ := carried s t hn o; exact absurd ⟨r, hr⟩ hs
    · refine ⟨0, .inr ⟨o, rfl⟩, ?_⟩
      rcases hv with h | h
      · exact h.2
      · exact absurd (up s t hn o) h.1
  | succ n ih =>
    intro s t v ⟨r, hr, hw⟩ ⟨q, hq, hx⟩ hn ⟨p, a, hp, ha, hv⟩
    cases one t q p hq hp
    by_cases o : odd s
    · obtain ⟨r', q', h1, h2, h3⟩ := carried s t hn o
      cases one s r' r h1 hr
      cases one t q' q h3 hq
      obtain ⟨w, hw', e⟩ := ih r q a hw hx h2 ha
      refine ⟨2 * w + 1, ⟨r, w, hr, hw', .inl ⟨o, rfl⟩⟩, ?_⟩
      rcases hv with h | h
      · exact absurd h.1 (down s t hn o)
      · omega
    · cases one t q r hq (kept s t r hn o hr)
      refine ⟨2 * a, ⟨_, a, hr, ha, .inr ⟨o, rfl⟩⟩, ?_⟩
      rcases hv with h | h
      · exact h.2
      · exact absurd (up s t hn o) h.1

/-- The same for bytes that follow one another. `follows y x`: `x` comes right after `y`. The places are rows of digits, all as wide, so
that one cannot go back for ever: from each byte one comes to the first. There is one byte at the first place, each has one after it at
most, and the last told has none: so every byte is one that is told. -/
theorem chain_is_all {A S : Type} (p : A → Prop) (place : A → S → Prop) (follows : A → A → Prop) (first : S → Prop)
    (rests next : S → S → Prop) (odd : S → Prop) (width : Nat) (one : ∀ s t u, rests s t → rests s u → t = u)
    (up : ∀ s t, next s t → ¬ odd s → odd t) (kept : ∀ s t r, next s t → ¬ odd s → rests s r → rests t r)
    (down : ∀ s t, next s t → odd s → ¬ odd t) (carried : ∀ s t, next s t → odd s → ∃ r r', rests s r ∧ next r r' ∧ rests t r')
    (wide : ∀ x s, place x s → Wide rests width s)
    (placed : ∀ x, p x → ∃ s, place x s) (onePlace : ∀ x s t, place x s → place x t → s = t)
    (oneAfter : ∀ x y z, follows x y → follows x z → y = z)
    (step : ∀ x, p x → (∃ y, follows y x) → ∃ y s t, p y ∧ follows y x ∧ place y s ∧ next s t ∧ place x t)
    (loose : ∀ x, p x → (¬ ∃ y, follows y x) → ∃ s, place x s ∧ first s)
    (oneFirst : ∀ x y s t, p x → p y → place x s → first s → place y t → first t → x = y)
    (d : List A) (h : A) (head : d.head? = some h) (inside : p h) (at' : ∃ s, place h s ∧ first s)
    (on : ∀ i x, d[i]? = some x → (¬ ∃ y, follows x y) ∨ ∃ y, d[i + 1]? = some y ∧ follows x y) : ∀ x, p x → x ∈ d := by
  have all : ∀ v x s, p x → place x s → Worth rests odd width s v → x ∈ d := by
    intro v
    induction v with
    | zero =>
      intro x s hx hs hv
      by_cases f : ∃ y, follows y x
      · obtain ⟨y, a, b, _, _, ha, hn, hb⟩ := step x hx f
        cases onePlace x s b hs hb
        obtain ⟨w, _, e⟩ := next_worth rests next odd one up kept down carried width a _ 0 (wide y a ha) (wide x s hs) hn hv
        omega
      · obtain ⟨a, ha, h1⟩ := loose x hx f
        obtain ⟨b, hb, h2⟩ := at'
        cases oneFirst x h a b hx inside ha h1 hb h2
        exact List.mem_of_mem_head? head
    | succ v ih =>
      intro x s hx hs hv
      by_cases f : ∃ y, follows y x
      · obtain ⟨y, a, b, hy, hf, ha, hn, hb⟩ := step x hx f
        cases onePlace x s b hs hb
        obtain ⟨w, hw, e⟩ := next_worth rests next odd one up kept down carried width a _ _ (wide y a ha) (wide x s hs) hn hv
        cases Nat.succ.inj e
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (ih y a hy ha hw)
        rcases on i y hi with n | ⟨z, hz, hg⟩
        · exact absurd ⟨x, hf⟩ n
        · cases oneAfter y x z hf hg
          exact List.mem_of_getElem? hz
      · obtain ⟨a, ha, h1⟩ := loose x hx f
        obtain ⟨b, hb, h2⟩ := at'
        cases oneFirst x h a b hx inside ha h1 hb h2
        exact List.mem_of_mem_head? head
  intro x hx
  obtain ⟨s, hs⟩ := placed x hx
  obtain ⟨v, hv⟩ := worth_there rests odd width s (wide x s hs)
  exact all v x s hx hs hv

/-- One time through the rules, each acting on what those before it left. -/
def through {R D : Type} (act : R → D → D) (rs : List R) (d : D) : D := rs.foldl (fun d r => act r d) d
/-- Time and again, as long as it goes on. -/
def repeated {R D : Type} (act : R → D → D) (on : D → D → Bool) (rs : List R) : Nat → D → D
  | 0, d => d
  | n + 1, d => let e := through act rs d; if on d e then repeated act on rs n e else e
/-- A rule is idle in a run if, each time its turn comes, it leaves all as it is. -/
def idleOnce {R D : Type} (act : R → D → D) (r : R) : List R → D → Prop
  | [], _ => True
  | x :: xs, d => (x = r → act x d = d) ∧ idleOnce act r xs (act x d)
def idle {R D : Type} (act : R → D → D) (on : D → D → Bool) (r : R) (rs : List R) : Nat → D → Prop
  | 0, _ => True
  | n + 1, d => idleOnce act r rs d ∧ (on d (through act rs d) = true → idle act on r rs n (through act rs d))
theorem idle_once {R D : Type} [DecidableEq R] (act : R → D → D) (r : R) : (rs : List R) → (d : D) → idleOnce act r rs d →
    through act (rs.filter (· ≠ r)) d = through act rs d
  | [], _, _ => rfl
  | x :: xs, d, h => by
    by_cases e : x = r
    · have k := idle_once act r xs (act x d) h.2
      rw [h.1 e] at k
      simp only [through] at k ⊢
      simp [e] at k ⊢
      rw [k, ← e, h.1 e]
    · have k := idle_once act r xs (act x d) h.2
      simp only [through] at k ⊢
      simp [e] at k ⊢
      exact k
/-- What comes out is the same without a rule that was idle: it need not be done again to be known. -/
theorem idle_left_out {R D : Type} [DecidableEq R] (act : R → D → D) (on : D → D → Bool) (r : R) (rs : List R) :
    (n : Nat) → (d : D) → idle act on r rs n d → repeated act on (rs.filter (· ≠ r)) n d = repeated act on rs n d
  | 0, _, _ => rfl
  | n + 1, d, h => by
    simp only [repeated, idle_once act r rs d h.1]
    split
    · next g => exact idle_left_out act on r rs n _ (h.2 g)
    · rfl

/-- What comes of rules, each of which tells something once all that it needs is there. -/
inductive Comes {A : Type} (rs : List (List A × A)) : A → Prop where
  | by' (r : List A × A) : r ∈ rs → (∀ a ∈ r.1, Comes rs a) → Comes rs r.2
theorem comes_of_more {A : Type} {rs ss : List (List A × A)} (h : ∀ r ∈ rs, r ∈ ss) {a : A} (c : Comes rs a) : Comes ss a := by
  induction c with | by' r m _ ih => exact .by' r (h r m) ih
/-- If without many of them the same comes as with all, then also without any few of those many. -/
theorem same_between {A : Type} {few some' all : List (List A × A)} (h : ∀ r ∈ few, r ∈ some') (h' : ∀ r ∈ some', r ∈ all)
    (same : ∀ a, Comes all a → Comes few a) (a : A) : Comes some' a ↔ Comes all a :=
  ⟨comes_of_more h', fun c => comes_of_more h (same a c)⟩

/-- Those of them that can be left out all at once: one that is alone is not looked at here. Where they cannot, those that do not hold in what comes without them are
left to be looked at alone; where that tells nothing, they are halved. Told is also the most of what each look took (`same`: are they left out, what it took, and which do not hold). -/
partial def leftOut (same : Array Record → Bool × Nat × Array Name) (l : Array Record) : Array Name × Nat :=
  if l.size < 2 then (#[], 0) else
  let (so, n, refuted) := same l
  if so then (l.map (·.name), n) else
  let others := l.filter fun r => !refuted.contains r.name
  if others.size < l.size then let (a, m) := leftOut same others; (a, max n m) else
  let ((a, n1), (b, n2)) := (leftOut same (l.extract 0 (l.size / 2)), leftOut same (l.extract (l.size / 2) l.size))
  (a ++ b, max n (max n1 n2))

/-- What came by rules that are all still there comes anyway: to go on from it leads to the same as to begin anew. -/
theorem same_since {A : Type} {rs : List (List A × A)} (there : List A) (h : ∀ a ∈ there, Comes rs a) (a : A) :
    Comes (there.map (([], ·)) ++ rs) a ↔ Comes rs a := by
  constructor
  · intro c
    induction c with
    | by' r m _ ih =>
      rcases List.mem_append.1 m with m | m
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m; exact h x hx
      · exact .by' r m ih
  · exact comes_of_more fun _ m => List.mem_append_right _ m

/-- Of which of these is it known without building again that the model is the same without them? Those under which nothing ever came, by `idle_left_out`:
building is to go through the rules time and again, and such a one does nothing at its turn. One that gives a limit, or tells of what is shared, is asked
of by the others too, so it is not counted here. -/
def Book.speaksOfShared (b : Book) (t : Target) : Bool := match b.deep t with
  | .con _ es => es.any fun (.mk _ _ _ x) => (match x with | .con _ fs => fs.any fun (.mk _ _ _ y) => (match y with | .outer .. => true | _ => false) | _ => false)
  | _ => false
def Book.idleIn (b : Book) (facts : Array Record) (d : PartialModel) : Array Name :=
  let ruling := facts.filter fun r => r.what.all && !r.what.denied
  let others := (Book.rules facts b true).zipIdx.filterMap fun ((s, ds), k) =>
    if d.met.contains k || b.speaksOfShared s || ds.any (fun (.mk q ..) => q.bounds.2.isSome) then none else ruling[k]?.map (·.name)
  others.toArray

/-- Those that told nothing which was not there yet, and that give no limit by which a thing was made: most likely the model is the same without them. -/
def Book.quietIn (b : Book) (facts : Array Record) (d : PartialModel) : Array Record :=
  (facts.filter fun r => r.what.all && !r.what.denied).zipIdx.filterMap fun (r, k) => if d.acted.contains k ||
    (b.flat r.what.says).2.any (fun (.mk q x y _) => q.bounds.2.isSome && d.made.contains (x, y)) then none else some r

/-- The model of `w` by all of them, with what was there before each first told something. -/
def Book.modelOfAll (b : Book) (w : Name) (facts : Array Record) : Option PartialModel :=
  b.findModelBy b.roots.sight [.word w] ((Book.rules facts b true).map fun (s, ds) => (b.deep s, ds.map b.deepDif)) (traced := true) (more := b.toldByLaws w facts)

/-- The rules of them, written out. -/
def Book.laid (b : Book) (l : Array Record) : Array (Target × List Dif) := ((Book.rules l b true).map fun (s, ds) => (b.deep s, ds.map b.deepDif)).toArray

/-- One that only limits how many there are is asked of only by what speaks of the same morphisms: until the first of these rules told something, nothing came by it. -/
def Book.limitedBy (b : Book) (w : Name) (all : Array (Target × List Dif)) (k : Nat) (r : Record) : Option (List Nat) := do
  let (_, ds) ← all[k]?
  let limited := ds.map fun (.mk _ r' _ _) => r'
  let speaks (t : Target) := (b.morphismsOf t).any limited.contains
  guard (!b.speaksOfShared r.what.subject && b.isWord r.what.subject && ds.all (fun (.mk q _ _ t) => q.bounds.1 == 0 && b.isWord t) && !speaks (.word w))
  return (List.range all.size).filter fun j => j != k && (all[j]?).any fun (s, ds) => speaks s || speaks (.con .anonymous ds)

/-- The model of `w` built without this one. `d`, the one with all, is `traced`: what was there before this one first told something came by the others, so
it is gone on from there, by `same_since`; if it never told anything, it is the same model. Others of the same subject look for a thing by what this one tells
of it too: then it is gone on from before these first told something. One that gives a limit, or tells of what is shared, is asked of by the others at any
time: there it is built anew. -/
def Book.retraction (b : Book) (w : Name) (facts : Array Record) (d : PartialModel) (r : Record) : Option PartialModel :=
  let (all, left) := (b.laid facts, b.laid (facts.filter (·.name != r.name)))
  let more := b.toldByLaws w facts
  let build (rules : Array (Target × List Dif)) (since : Option Snapshot) :=
    b.findModelBy b.roots.sight [.word w] rules.toList (bound := some (2 * d.elements.size)) (since := since) (more := more)
  let k := (facts.filter fun r => r.what.all && !r.what.denied).findIdx (·.name == r.name)
  match all[k]? with
  | none => build left none
  | some (s, ds) =>
    if let some about := b.limitedBy w all k r then
      let limited := ds.map fun (.mk _ r' _ _) => r'
      -- What the limits tell of the neighbours of a thing is asked of all at once: where another law speaks so of the same, it is built anew.
      let tied := about.any fun j => (all[j]?).any fun (s, ds) => b.isWord s && ds.any fun (.mk q r' _ _) => q.bounds.2.isSome && limited.contains r'
      if tied then build left none else
      match d.first.find? fun (j, _) => about.contains j with
      | some (_, p) => build left (some ({ toSnapshot := p } : PartialModel).anew.toSnapshot)
      | none => build left none
    else if b.speaksOfShared r.what.subject || ds.any (fun (.mk q ..) => q.bounds.2.isSome) then build left none else
    -- It keeps its place, and tells nothing.
    let left := left.extract 0 k ++ #[(s, [])] ++ left.extract k left.size
    let told (ds : List Dif) := Target.con .anonymous ds
    let others := (List.range all.size).filter fun j => j != k && match all[j]?, left[j]? with | some (_, x), some (_, y) => !(told x).beq (told y) | _, _ => true
    -- They are in the order in which they came.
    match d.first.find? fun (j, _) => j == k || others.contains j with
    | some (_, p) => build left (some (if others.isEmpty then p else ({ toSnapshot := p } : PartialModel).anew.toSnapshot))
    | none => if others.isEmpty then some d else build left none

/-- The place of the rule among all (`laid`) where a model only grows by it: it gives no limit, tells nothing of what is shared, and no other rule is made of it. -/
def Book.monotoneRule (b : Book) (facts : Array Record) (all : Array (Target × List Dif)) (r : Record) : Option Nat := do
  guard (r.what.all && !r.what.denied && !b.speaksOfShared r.what.subject)
  let k := (facts.filter fun r => r.what.all && !r.what.denied).findIdx (·.name == r.name)
  let (s, ds) ← all[k]?
  guard (!ds.any (fun (.mk q ..) => q.bounds.2.isSome) && (b.inferredFrom b.roots.sight s ds).isEmpty)
  let left := b.laid (facts.filter (·.name != r.name))
  let alike (x y : Target × List Dif) := x.1.beq y.1 && (Target.con .anonymous x.2).beq (.con .anonymous y.2)
  guard (left.size + 1 == all.size && (List.range left.size).all fun j => match left[j]?, all[if j < k then j else j + 1]? with | some x, some y => alike x y | _, _ => false)
  return k

/-- The same for many, one left out at a time. What comes without all of them comes without each: that is built once, and the others are added to it by
halves, one half where the other is left out. So each is laid down again as often as they can be halved, not as often as there are others. Only those are
taken that give no limit and tell nothing of what is shared, and of which no other rule is made: by these a model only grows, and it can be gone on from,
by `same_since`. `stage`: they are left out of this stage only, where `d` was built in stages. -/
def Book.retractions (b : Book) (w : Name) (facts : Array Record) (all : Array (Target × List Dif)) (d : PartialModel) (rs : Array (Name × Nat)) (stage : Option Checkpoint := none) : Array (Name × Option PartialModel) := Id.run do
  let sight := b.roots.sight
  let more := b.toldByLaws w facts
  if rs.size < (if stage.isSome then 1 else 2) then return #[]
  let waiting := stage.elim [] fun p => p.waiting ++ p.sends
  let first := stage.elim d.first (·.first)
  let build (out : Array Nat) (since : Option Snapshot) :=
    b.findModelBy sight [.word w] (all.mapIdx fun k (s, ds) => if out.contains k || waiting.contains k then (s, []) else (s, ds)).toList
      (bound := if stage.isSome then none else some (2 * d.elements.size)) (since := since) (more := more) (partway := stage.isSome || 1 < out.size)
  let places (l : Array (Name × Nat)) := l.map (·.2)
  let some base := build (places rs) (((first.find? fun (j, _) => (places rs).contains j).map (·.2)).or (stage.bind fun p => p.since.map (·.reopened p.now))) | return #[]
  let add (d : PartialModel) (out new : Array Nat) : Option PartialModel := build out (some (d.toSnapshot.reopened new.toList))
  let mut found := #[]
  let mut waiting := [(rs, some base)]
  for _ in [0:2 * rs.size] do
    let (l, d) :: rest := waiting | return found
    waiting := rest
    if l.size ≤ 1 then found := found ++ l.map fun (n, _) => (n, d) else
      let (one, two) := (l.extract 0 (l.size / 2), l.extract (l.size / 2) l.size)
      let go (keep new : Array (Name × Nat)) := (keep, d.bind fun d => add d (places keep) (places new))
      waiting := go one two :: go two one :: waiting
  return found

/-- How many things and lines there are in it. -/
def PartialModel.size (d : PartialModel) : Nat × Nat := (d.elements.size, d.lines.foldl (· + ·.size) 0)

/-- The model built in stages, without one of them. By a law by which it only grows nothing came before the stage in which it first told something: it is gone on from
there, by `same_since`, so what joins two parts of a file is not asked for the parts before these. Those that first told something in the same stage have its model in common,
by `retractions`. Told is also how many bytes the largest stage had. -/
def Book.stagedRetraction (b : Book) (w has at' worth : Name) (facts : Array Record) (strata : Stratification) (r : Record)
    (since : Option (Nat × Checkpoint × Option PartialModel)) :
    Option (PartialModel × Nat) :=
  let built := if since.isSome then b.stagedFrom w facts has at' worth since true (some strata) else b.stagedFrom w (facts.filter (·.name != r.name)) has at' worth none true
  built.map fun (d, n, _) => (d, n)

/-- The rule of each of them by which a model only grows, and the last stage that began before it told something. -/
def Book.stagesOf (b : Book) (facts : Array Record) (all : Array (Target × List Dif)) (stages : Array Checkpoint) (rs : Array Record) : Array (Name × Nat × Nat) := rs.filterMap fun r => do
  let k ← b.monotoneRule facts all r
  return (r.name, k, ← (List.range stages.size).reverse.find? fun i => (stages[i]?).any fun p => !p.acted.contains k)

/-- Where it is gone on from without one that only limits, in the last stage that began before one that speaks of the same told something: all is looked at anew. -/
def Book.stageOfLimit (b : Book) (w : Name) (facts : Array Record) (all : Array (Target × List Dif)) (stages : Array Checkpoint) (r : Record) : Option (Nat × Checkpoint × Option PartialModel) := do
  guard (r.what.all && !r.what.denied)
  let k := (facts.filter fun r => r.what.all && !r.what.denied).findIdx (·.name == r.name)
  let about ← b.limitedBy w all k r
  let limited := (← all[k]?).2.map fun (.mk _ r' _ _) => r'
  guard !(about.any fun j => (all[j]?).any fun (s, ds) => b.isWord s && ds.any fun (.mk q r' _ _) => q.bounds.2.isSome && limited.contains r')
  let p ← stages.toList.reverse.find? fun p => !about.any p.acted.contains
  let since := ((p.first.find? fun (j, _) => about.contains j).map (·.2)).or p.since
  return (k, { p with since := since.map fun s => ({ toSnapshot := s } : PartialModel).anew.toSnapshot }, none)

/-- The model of `w` built without some of them, if it is as large as `d`, the one with all. -/
def Book.asLargeWithout (b : Book) (w : Name) (facts l : Array Record) (d : PartialModel) : Option PartialModel := do
  let left := facts.filter fun (r : Record) => !l.any (·.name == r.name)
  let (e, _) ← b.findModel (.word w) (Book.rules left b true) (bound := some (2 * d.elements.size)) (more := b.toldByLaws w facts)
  if e.size == d.size then some e else none

/-- Is the statement one of those laid down, as it stands or by going into what they are defined by? Else a proof is looked for. -/
def laidOrProved (rs : Array Record) (s : Statement) : CommandElabM Bool := do
  let b : Book := entries.getState (← getEnv)
  if rs.any fun r => r.what.all && !r.what.denied && b.under s.subject r.what.subject && b.under (.con (b.flat s.subject).1 ((b.flat s.subject).2 ++ (b.flat r.what.says).2)) s.says then return true
  if (b.singleBy rs s).isSome then return true
  return (← grounds (← bearing rs s) (← s.term) (b.hasCountermodel · s)).isSome

/-- Is the model that is built in stages the same as the one built at once? Told is how many bytes the largest stage had, or what differs: the
place or the value of a byte, how many there are of a kind of thing or of line, how much is told to be lacking, or which law holds in one only. -/
def equivalenceCheck (w has at' worth : Name) : CommandElabM Unit := do
  let b := entries.getState (← getEnv)
  let facts := (records.getState (← getEnv)).filter (!·.what.norm)
  let some whole := b.modelOfAll w facts | throwError "[FAIL] word:{w.said} / code:not_drawn"
  let some (parts, most) := b.stagedModel w facts has at' worth | logInfo m!"[INFO] stages_of:{w.said} / stages:1"
  let counted (d : PartialModel) : Std.HashMap String Nat :=
    let add (m : Std.HashMap String Nat) (k : String) := m.alter k fun n => some (n.getD 0 + 1)
    let things := d.elements.foldl (fun m x => match x with | .thing n => if n.isAnonymous then m else add m n.said | .number _ => add m "number") {}
    let lines := d.lines.foldl (fun m l => l.foldl (fun m (r, u, _) => if u then m else add m r.said) m) things
    d.none'.fold (fun m (_, r, _) => add m s!"without {r.said}") lines
  let (x, y) := (counted whole, counted parts)
  let keys := (x.toList ++ y.toList).map (·.1) |>.eraseDups
  let other := keys.filter (fun k => x.getD k 0 != y.getD k 0) ++ (facts.toList.filter fun r => b.holdsIn whole r.what != b.holdsIn parts r.what).map (·.name.said)
  let read (d : PartialModel) : List (Option Nat × Option Nat) := ((d.at' 0).toList.filterMap fun (r, u, i) =>
    let of (r : Name) (digits : Nat) := ((d.at' i).find? fun (r', u', _) => r' == r && !u').bind fun (_, _, j) => b.valueIn d j digits
    if r == has && u then some (of at' placeDigits, of worth valueDigits) else none).mergeSort fun x y => x.1.getD 0 ≤ y.1.getD 0
  let other := if read whole == read parts then other else "bytes" :: other
  -- By which ways the lines were found is what it is then asked of whether there is one only: none of them may be lost from one stage to the next.
  let ways (d : PartialModel) := (d.steps.map fun (r, u) => s!"{r.said} {u}") ++ d.kinds.map fun (r, u, k) => s!"{r.said} {u} {repr (b.flat k).1}"
  let other := if (ways whole).all (ways parts).contains then other else "ways" :: other
  unless other.isEmpty do throwError "[FAIL] stages_of:{w.said} / code:not_the_same / of:[{", ".intercalate other}]"
  logInfo m!"[OK] stages_of:{w.said} / same_as_at_once:yes / bytes:{((whole.at' 0).filter fun (r, u, _) => r == has && u).size} / bytes_at_once:{most}"

/-- The bytes of the one file that falls under the word, each with where it stands in the model. `has`, `at'` and `worth` are the morphisms from a byte to its file, to its
place and to its value, `follows` that to the byte after it. What is not told is found by the rules laid down, each time only where
one thing is left. `staged`: the model where it was built in stages; whether the laws hold in it is then not looked at here, as that would be to go through all of the file at once. -/
def bytesOf (w has at' worth : Name) (follows : Option Name) (staged : Option PartialModel := none) : CommandElabM (Array (Nat × Nat) × PartialModel × Array Record) := do
  let b := entries.getState (← getEnv)
  let fail {α : Type} (m : String) : CommandElabM α := throwError "[FAIL] word:{w.said} / {m}"
  let ends (r : Name) : CommandElabM (Name × Name) := do
    let some e := (b.entry? r).bind (·.ends) | fail s!"code:not_a_morphism / of:{r.said}"
    return e
  let ((byte, file), (byte', place), (byte'', value)) := (← ends has, ← ends at', ← ends worth)
  let root (n : Name) := (b.flat (.word n)).1
  unless root w == root file && root byte' == root byte && root byte'' == root byte do
    fail s!"code:wrong_kind / expected:[\"byte to file\", \"byte to numeral\", \"byte to numeral\"]"
  let some places := b.numeralsOf (root place) | fail s!"code:no_numerals / of:{place.said}"
  let some values := b.numeralsOf (root value) | fail s!"code:no_numerals / of:{value.said}"
  let facts := (records.getState (← getEnv)).filter (!·.what.norm)
  let some d := staged.orElse fun _ => b.modelOfAll w facts | fail "code:not_drawn"
  let each (s t : Name) (dif : Dif) : Statement := { norm := false, all := true, denied := false, subject := .word (root s), says := .con (root t) [dif] }
  let needed (s : Statement) (m : String) : CommandElabM Unit := do unless ← laidOrProved facts s do fail m
  -- Each way a line was found by leads to one thing only.
  for (r, u) in d.steps do
    let (x, y) ← ends r
    let (x, y) := if u then (y, x) else (x, y)
    needed (each x x (.mk (.most 1) r u (.word y))) s!"code:may_have_two / of:{r.said} / at:{(root x).said}"
  for (r, u, k) in d.kinds do
    let (x, y) ← ends r
    needed (each (if u then y else x) (if u then y else x) (.mk (.most 1) r u k)) s!"code:may_have_two / of:{r.said} / at:{(root (if u then y else x)).said}"
  let along (i : Nat) (r : Name) (u : Bool) := (d.at' i).toList.filterMap fun (r', u', j) => if r == r' && u == u' then some j else none
  let number (i : Nat) (r : Name) : Option Nat := (along i r false).findSome? fun j => b.valueIn d j (if r == at' then placeDigits else valueDigits)
  -- What is told of each byte: one place and one value, as numbers.
  let mut told : Array (Nat × Nat × Nat) := #[]
  for i in along 0 has true do
    match number i at', number i worth with
    | some n, some v => told := told.push (n, v, i)
    | some n, none =>
      -- What is told to go to one that is described, where more than one may be such, goes to none: these laws are not kept.
      let open' := (facts.filter fun r => r.what.all && !r.what.denied && b.holdsIn d r.what == some false).map (·.name.said)
      fail s!"code:value_not_told / place:{n} / laws_not_kept:[{", ".intercalate open'.toList}]"
    | none, _ => fail s!"code:place_not_told / value:{((number i worth).map toString).getD "none"}"
  told := told.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 < b.2.1)
  if told.isEmpty then fail "code:no_bytes"
  for ((i, _, _), n) in told.zipIdx do
    if n < i then fail s!"code:not_told / place:{n}"
    if i < n then fail s!"code:told_twice / place:{i}"
  for r in if staged.isSome then #[] else facts do
    if b.holdsIn d r.what == some false then
      -- That there is one is not so where there is none: no other law is against it.
      unless r.what.all do fail s!"code:no_case / of:{r.name.said}"
      -- The first thing of which it does not hold, by the numbers that are told of it.
      let sight := b.sight
      let (s, t) := (b.deep r.what.subject, b.deep r.what.says)
      let at' := (List.range d.elements.size).find? fun i => sight.counts d s i [] == some true && sight.counts d t i [] == some r.what.denied
      let its := (at'.map fun i => (d.at' i).toList.filterMap fun (r, u, j) => if u then none else
        ((b.valueIn d j placeDigits).orElse fun _ => b.valueIn d j valueDigits).map fun n => s!"{r.said} {n}").getD []
      -- Of the other domains, those without which it would hold: what is wanted, and how it is interpreted, are looked at first.
      let idle := b.idleIn facts d
      -- Those without which the model is the same are left out together, by `same_between`: there it does not hold either.
      let quiet := (b.quietIn facts d).filter fun c => c.name.getPrefix != r.name.getPrefix && !idle.contains c.name
      let spared := (← meteredTask fun _ => leftOut (fun l => ((b.asLargeWithout w facts l d).any fun e => b.holdsIn e r.what == some false, 0, #[])) quiet).get.1
      let looks ← (facts.filter fun c => c.name.getPrefix != r.name.getPrefix).mapM fun c => return (c, ← meteredTask fun _ => Id.run do
        if idle.contains c.name || spared.contains c.name then return false
        let left := facts.filter (·.name != c.name)
        let some e := b.retraction w facts d c | return false
        return !e.exhausted && left.all fun x => b.holdsIn e x.what != some false)
      let against := looks.filterMap fun (c, l) => if l.get then some c else none
      let against := if against.isEmpty then "" else s!" / against:[{", ".intercalate (against.toList.map (·.name.said))}]"
      -- That it does not hold there is told only once the kernel has seen it, together with those that do hold; another may be broken as well.
      let refuted := match ← countermodel (facts.filter fun x => b.holdsIn d x.what == some true) r.what d with
        | some (n, left) => s!"does_not_hold / of:{r.name.said}{certifiedIn n left}"
        | none => s!"not_seen_to_hold / of:{r.name.said}"
      fail s!"code:{refuted}{against} / thing:[{", ".intercalate its}]"
  -- What is left open is no less refused: else it would be written as if all that is laid down held of it.
  let undecided := if staged.isSome then #[] else facts.filter fun r => b.holdsIn d r.what == none
  unless undecided.isEmpty do fail s!"code:not_seen_to_hold / of:{names undecided}"
  for (r, n) in [(at', place), (worth, value)] do
    needed (each byte byte (.mk (.most 1) r false (.word n))) s!"code:may_have_two / of:{r.said}"
  for w in if places.row == values.row then [places] else [places, values] do
    needed (each w.row w.row (.mk (.most 1) w.rests false (.word w.row))) s!"code:may_have_two / of:{w.rests.said}"
  -- No more bytes than are told; what is not written is not known to be absent.
  let counted := (b.flat (.word w)).2.any fun (.mk q r u t) => r == has && u && (match q with | .just n | .most n => n == told.size | _ => false) &&
      (match t with | .word n => n == root byte | _ => false)
  unless counted do
    let more := s!"code:may_have_more / expected:\"exactly {told.size} bytes\""
    let some f := follows | fail more
    let some last := told.back? | fail more
    unless d.none'.contains (last.2.2, f, false) do fail s!"code:may_go_on / after:{last.1}"
    let (byte, file, place) := (root byte, root file, root place)
    let after : Target := .con byte [.mk .some f true (.word byte)]
    let before (k : Nat) : Target := .con byte [.mk .some f false (.outer k byte)]
    let chained (s : Target) (t : Name) (dif : Dif) (m : String) : CommandElabM Unit :=
      needed { norm := false, all := true, denied := false, subject := s, says := .con t [dif] } s!"code:{m}"
    needed (each byte byte (.mk (.most 1) f false (.word byte))) s!"code:may_have_two / of:{f.said}"
    needed (each byte byte (.mk (.most 1) has false (.word file))) s!"code:may_have_two / of:{has.said}"
    chained after byte (.mk .some at' false (.con place [.mk .some places.next true (.con place [.mk .some at' true (before 3)])])) "places_not_in_order"
    chained after byte (.mk .some has false (.con file [.mk .some has true (before 2)])) "file_not_the_same"
    let first : Dif := .mk .some at' false (.con place (b.rowOf places 0 placeDigits))
    chained (.con byte [.mk .no f true (.word byte)]) byte first "may_be_loose"
    chained (.word file) file (.mk (.most 1) has true (.con byte [first])) "may_share_a_place"
    -- All places have as many digits.
    let wide := (List.range (placeDigits - 1)).foldl (init := Dif.mk .no places.rests false (.word place)) fun e _ => .mk .some places.rests false (.con place [e])
    chained (.con place [.mk .some at' true (.word byte)]) place wide "place_has_no_end"
    -- What the next row is, by the lowest digit of the one before it.
    let some (_, mark) := (b.entry? places.sets).bind (·.ends) | fail more
    let set (q : Quant) : Dif := .mk q places.sets false (.word mark)
    let on (t : Target) : Dif := .mk .some places.rests false t
    let next (t : Target) : Target := .con place [.mk .some places.next true t]
    let above (k : Nat) : Target := .con place [.mk .some places.rests true (.con place [.mk .some places.next false (.outer k place)])]
    let digits := "digits_not_in_order"
    chained (next (.con place [set .no])) place (set .some) digits
    chained (next (.con place [set .no, on (.word place)])) place (on (above 2)) digits
    chained (next (.con place [set .some])) place (set .no) digits
    chained (next (.con place [set .some])) place (on (next (above 3))) digits
  return (told.map (·.2), d, facts)

/-- The bytes found in a model that is built in stages, what the kernel has seen of it (`certified`: what it could not be told of, what has no case, and how many bytes it
looked at in one go), how many bytes the largest stage had, and what it took to have it seen. `none` where there is one stage only, where something is not told or not seen: then
nothing is left of it, and it is for the model of the whole to tell what is wrong. -/
def speculativelyStaged (w has at' worth : Name) (follows : Option Name) (certified : PartialModel → Array Record → Array (Nat × Nat) → CommandElabM (Array Name × Array Name × Nat)) :
    CommandElabM (Option ((Array (Nat × Nat) × PartialModel × Array Record) × (Array Name × Array Name × Nat) × Nat × Nat × Array Checkpoint)) := do
  let b := entries.getState (← getEnv)
  let facts := (records.getState (← getEnv)).filter (!·.what.norm)
  let some (d, most, stages) := b.stagedFrom w facts has at' worth | return none
  let before ← get
  try
    let (bytes, d, facts) ← bytesOf w has at' worth follows (some d)
    let start ← allocations
    let seen ← certified d facts bytes
    unless seen.1.isEmpty && !(← get).messages.hasErrors do set before; return none
    return some ((bytes, d, facts), seen, most, (← allocations) - start, stages)
  catch _ => set before; return none

/-- What the file is told to be and is not seen from it. Without such a sentence the bytes are the same, but it does not hold any more, or what another
domain wants does not: nothing but itself bears it out. A sentence without which the bytes are others, or are not told, is of what is written.
What the domain of the bytes, or that of what is told to start at them, says of its own words, and those below it of theirs, tells what these mean. `all` is the model by all of these laws, as `bytesOf` gives it.
`stages`: where it was built in stages, what each began with; then those without a law are built in stages too. Told is also the most bytes that
one of them was looked for with at once. Whether a law holds is seen of one thing after the other, each with what
is near it. -/
def grantedIn (w has at' worth : Name) (facts : Array Record) (all : PartialModel) (more : Array Name := #[]) (stages : Array Checkpoint := #[]) : CommandElabM (Array Name × Array Name × Nat) := do
  let b := entries.getState (← getEnv)
  let bytes (d : PartialModel) : List (Nat × Nat) :=
    let number (i : Nat) (r : Name) : Option Nat := (d.at' i).toList.findSome? fun (r', u, j) =>
      if r == r' && !u then b.valueIn d j (if r == at' then placeDigits else valueDigits) else none
    let of := (d.at' 0).toList.filterMap fun (r, u, i) => if r == has && u then some ((number i at').getD 0, (number i worth).getD 256) else none
    of.mergeSort fun x y => x.1 < y.1 || (x.1 == y.1 && x.2 ≤ y.2)
  let (idle, whole) := (b.idleIn facts all, bytes all)
  let base := (has :: more.toList).map (·.getPrefix) |>.eraseDups
  let below := (facts.filter (base.contains ·.name.getPrefix)).foldl (init := base) fun l r =>
    ((b.flat r.what.subject).1 :: b.morphismsOf r.what.subject ++ b.morphismsOf r.what.says).foldl (fun l n => if l.contains n.getPrefix then l else n.getPrefix :: l) l
  let far := facts.filter fun r => !below.contains r.name.getPrefix
  -- Most of the others tell nothing that is not told without them. They are left out together: where the model is the same then, it is the same without
  -- any one of them, by `same_between`. Those that told something, and those by which a thing was made as there is at most one, are looked at one by one.
  let quiet := (b.quietIn facts all).filter fun r => !idle.contains r.name && !below.contains r.name.getPrefix
  let inStages := !stages.isEmpty
  let modelWithout (l : Array Record) : Option (PartialModel × Nat) := if inStages then
      (b.stagedFrom w (facts.filter fun r => !l.any (·.name == r.name)) has at' worth none true).map fun (d, n, _) => (d, n)
    else (b.findModel (.word w) (Book.rules (facts.filter fun r => !l.any (·.name == r.name)) b true) (bound := some (2 * all.elements.size)) (more := b.toldByLaws w facts)).map fun (d, _) => (d, whole.length)
  let without (l : Array Record) : Bool × Nat × Array Name := (modelWithout l).elim (false, 0, #[]) fun (d, n) => (d.size == all.size &&
    bytes d == whole && facts.all fun r => b.holdsIn d r.what == some true || b.holdsIn d r.what == none && !l.any (·.name == r.name), n,
    (l.filter fun r => b.holdsIn d r.what == some false).map (·.name))
  let (spared, sparing) := (← meteredTask fun _ => leftOut without quiet).get
  -- Those by which the model only grows are left out one at a time all in one go.
  let many := far.filter fun r => !spared.contains r.name && !idle.contains r.name
  let strata := b.stratified w facts
  let laid := strata.all
  let apart ← meteredTask fun _ => Std.HashMap.ofList (if inStages then [] else (b.retractions w facts laid all (many.filterMap fun r => return (r.name, ← b.monotoneRule facts laid r))).toList)
  let placed := if inStages then b.stagesOf facts laid stages many else #[]
  let shared ← stages.mapIdxM fun i p => meteredTask fun _ => b.retractions w facts laid all ((placed.filter (·.2.2 == i)).map fun (n, k, _) => (n, k)) (some p)
  let since (r : Record) : Option (Nat × Checkpoint × Option PartialModel) := do
    let some (_, k, i) := placed.find? (·.1 == r.name) | b.stageOfLimit w facts laid stages r
    return (k, ← stages[i]?, (← shared[i]?).get.findSome? fun (n, d) => if n == r.name then d else none)
  let looks ← far.mapM fun r => return (r.name, ← if spared.contains r.name then pure (.pure (false, 0)) else meteredTask fun _ => Id.run do
    let left := facts.filter (·.name != r.name)
    let built := if idle.contains r.name then some (all, 0) else if inStages then b.stagedRetraction w has at' worth facts strata r (since r)
      else ((apart.get[r.name]?).getD (b.retraction w facts all r)).map (·, whole.length)
    let some (d, n) := built | return (false, 0)
    -- Not built to the end, it does not show that the same would come of it without this one: that is told as an assumption.
    if d.exhausted then return (true, n)
    let borne := b.holdsIn d r.what == some true && !left.any fun x => x.name.getPrefix != r.name.getPrefix && b.holdsIn d x.what == some false
    return ((idle.contains r.name || bytes d == whole) && !borne, n))
  let atOnce := looks.foldl (fun m (_, l) => max m l.get.2) (if inStages then sparing else whole.length)
  let found := looks.filterMap fun (n, l) => if l.get.1 then some n else none
  -- The domain in which numbers are written is no other one to speak of: a number that is wanted is told with its words.
  let writing := (b.all.filterMap (b.numeralsOf ·.name)).map (·.rests.getPrefix)
  -- One that speaks of its own domain alone tells what is wanted, and it is not seen to be so. Else it says what one domain is in another.
  let own (r : Record) := ((b.flat r.what.subject).1 :: (b.flat r.what.says).1 :: (b.morphismsOf r.what.subject ++ b.morphismsOf r.what.says)).all fun n =>
    n.isAnonymous || n.getPrefix == r.name.getPrefix || writing.contains n.getPrefix || b.numeric (.word n) || b.isGiven n
  -- One that only gives a limit asks for nothing that there would have to be: that it is kept is seen in the model, and what is told by it is told under it.
  let limiting (r : Record) := !r.what.denied && (b.flat r.what.says).2.all fun (.mk q ..) => q.bounds.1 == 0 && q.bounds.2.any (0 < ·)
  let (granted, unborne) := found.partition fun n => !(facts.find? (·.name == n)).any fun r => own r && !limiting r
  return (granted, unborne, atOnce)


end Cscl
