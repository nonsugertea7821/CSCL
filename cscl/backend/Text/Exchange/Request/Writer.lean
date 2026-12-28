import Evidence.Model.Joiner
import Evidence.Model.Holder
import Evidence.Reason.Solver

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

/-- The same for bytes that follow one another. `follows y x`: `x` comes right after `y`. The places need not be counted by hand, and
neither need the bytes: the first stands at 0, each other one right after the one it follows, and the last told has none after it. -/
theorem chain_is_all {A : Type} (p : A → Prop) (place worth : A → Nat → Prop) (follows : A → A → Prop)
    (onePlace : ∀ x, p x → ∀ i j, place x i → place x j → i = j) (oneWorth : ∀ x, p x → ∀ i j, worth x i → worth x j → i = j)
    (step : ∀ x, p x → (∃ y, follows y x) → ∃ y i, p y ∧ follows y x ∧ place y i ∧ place x (i + 1))
    (zero : ∀ x, p x → (¬ ∃ y, follows y x) → place x 0)
    (shared : ∀ x y, p x → p y → ∀ i, place x i → place y i → x = y)
    (d : List Nat) (told : ∀ i v, d[i]? = some v → ∃ x, p x ∧ place x i ∧ worth x v) (some' : 0 < d.length)
    (last : ∀ x, p x → place x (d.length - 1) → ¬ ∃ y, follows x y) :
    ∀ x, p x → ∀ i v, place x i → worth x v → d[i]? = some v := by
  have inside : ∀ i x, p x → place x i → i < d.length := by
    intro i
    induction i with
    | zero => intro _ _ _; exact some'
    | succ i ih =>
      intro x hx hi
      have pred : ∃ y, follows y x := Classical.byContradiction fun h => Nat.noConfusion (onePlace x hx _ _ hi (zero x hx h))
      obtain ⟨y, j, hy, hf, hj, hk⟩ := step x hx pred
      have e : i = j := Nat.succ.inj (onePlace x hx _ _ hi hk)
      have h := ih y hy (e ▸ hj)
      refine Classical.byContradiction fun hn => last y hy ?_ ⟨x, hf⟩
      have : d.length - 1 = j := by omega
      exact this ▸ hj
  intro x hx i v hi hv
  have h := inside i x hx hi
  obtain ⟨y, hy, hp, hw⟩ := told i d[i] (List.getElem?_eq_getElem h)
  have e := shared x y hx hy i hi hp
  rw [List.getElem?_eq_getElem h, oneWorth x hx _ _ hv (e ▸ hw)]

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

/-- Those of them that can be left out all at once, found by halves: one that is alone is not looked at here. -/
partial def leftOut (same : Array Record → Bool) (l : Array Record) : Array Name :=
  if l.size < 2 then #[] else if same l then l.map (·.name) else
  leftOut same (l.extract 0 (l.size / 2)) ++ leftOut same (l.extract (l.size / 2) l.size)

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
  b.findModelBy b.roots.sight [.word w] ((Book.rules facts b true).map fun (s, ds) => (b.deep s, ds.map b.deepDif)) (traced := true)

/-- The model of `w` built without this one. `d`, the one with all, is `traced`: what was there before this one first told something came by the others, so
it is gone on from there, by `same_since`; if it never told anything, it is the same model. Others of the same subject look for a thing by what this one tells
of it too: then it is gone on from before these first told something. One that gives a limit, or tells of what is shared, is asked of by the others at any
time: there it is built anew. -/
def Book.retraction (b : Book) (w : Name) (facts : Array Record) (d : PartialModel) (r : Record) : Option PartialModel :=
  let laid (l : Array Record) := ((Book.rules l b true).map fun (s, ds) => (b.deep s, ds.map b.deepDif)).toArray
  let (all, left) := (laid facts, laid (facts.filter (·.name != r.name)))
  let build (rules : Array (Target × List Dif)) (since : Option Snapshot) :=
    b.findModelBy b.roots.sight [.word w] rules.toList (bound := some (2 * d.elements.size)) (since := since)
  let k := (facts.filter fun r => r.what.all && !r.what.denied).findIdx (·.name == r.name)
  match all[k]? with
  | none => build left none
  | some (s, ds) =>
    if b.speaksOfShared r.what.subject || ds.any (fun (.mk q ..) => q.bounds.2.isSome) then build left none else
    -- It keeps its place, and tells nothing.
    let left := left.extract 0 k ++ #[(s, [])] ++ left.extract k left.size
    let told (ds : List Dif) := Target.con .anonymous ds
    let others := (List.range all.size).filter fun j => j != k && match all[j]?, left[j]? with | some (_, x), some (_, y) => !(told x).beq (told y) | _, _ => true
    -- They are in the order in which they came.
    match d.first.find? fun (j, _) => j == k || others.contains j with
    | some (_, p) => build left (some (if others.isEmpty then p else ({ toSnapshot := p } : PartialModel).anew.toSnapshot))
    | none => if others.isEmpty then some d else build left none

/-- The model of `w` built without some of them, if it is as large as `d`, the one with all. -/
def Book.asLargeWithout (b : Book) (w : Name) (facts l : Array Record) (d : PartialModel) : Option PartialModel := do
  let size (d : PartialModel) := (d.elements.size, d.lines.foldl (· + ·.size) 0)
  let left := facts.filter fun (r : Record) => !l.any (·.name == r.name)
  let (e, _) ← b.findModel (.word w) (Book.rules left b true) (bound := some (2 * d.elements.size))
  if size e == size d then some e else none

/-- Is the statement one of those laid down, as it stands or by going into what they are defined by? Else a proof is looked for. -/
def laidOrProved (rs : Array Record) (s : Statement) : CommandElabM Bool := do
  let b : Book := entries.getState (← getEnv)
  if rs.any fun r => r.what.all && !r.what.denied && b.under s.subject r.what.subject && b.under (.con (b.flat s.subject).1 ((b.flat s.subject).2 ++ (b.flat r.what.says).2)) s.says then return true
  if (b.singleBy rs s).isSome then return true
  return (← grounds (← bearing rs s) (← s.term) (b.hasCountermodel · s)).isSome

/-- The bytes of the one file that falls under the word. `has`, `at'` and `worth` are the morphisms from a byte to its file, to its
place and to its value, `follows` that to the byte after it. What is not told is found by the rules laid down, each time only where
one thing is left. -/
def bytesOf (w has at' worth : Name) (follows : Option Name) : CommandElabM ByteArray := do
  let b := entries.getState (← getEnv)
  let fail {α : Type} (m : String) : CommandElabM α := throwError "[FAIL] word:{w.said} / {m}"
  let ends (r : Name) : CommandElabM (Name × Name) := do
    let some e := (b.entry? r).bind (·.ends) | fail s!"code:not_a_morphism / of:{r.said}"
    return e
  let ((byte, file), (byte', place), (byte'', value)) := (← ends has, ← ends at', ← ends worth)
  let root (n : Name) := (b.flat (.word n)).1
  unless root w == root file && root byte' == root byte && root byte'' == root byte && b.numeric (.word place) && b.numeric (.word value) do
    fail s!"code:wrong_kind / expected:[\"byte to file\", \"byte to number\", \"byte to number\"]"
  let facts := (records.getState (← getEnv)).filter (!·.what.norm)
  let some d := b.modelOfAll w facts | fail "code:not_drawn"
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
  let number (i : Nat) (r : Name) : Option Nat := (along i r false).findSome? fun j => match (d.elements[j]? : Option ModelElement) with | some (ModelElement.number n) => some n | _ => none
  -- What is told of each byte: one place and one value, as numbers.
  let mut told : Array (Nat × Nat × Nat) := #[]
  for i in along 0 has true do
    match number i at', number i worth with
    | some n, some v => told := told.push (n, v, i)
    | some n, none => fail s!"code:value_not_told / place:{n}"
    | none, _ => fail s!"code:place_not_told / value:{((number i worth).map toString).getD "none"}"
  told := told.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 < b.2.1)
  if told.isEmpty then fail "code:no_bytes"
  for ((i, v, _), n) in told.zipIdx do
    if n < i then fail s!"code:not_told / place:{n}"
    if i < n then fail s!"code:told_twice / place:{i}"
    if v > 255 then fail s!"code:not_a_byte / place:{i} / value:{v}"
  for r in facts do
    if b.holdsIn d r.what == some false then
      -- The first thing of which it does not hold, by the numbers that are told of it.
      let sight := b.sight
      let (s, t) := (b.deep r.what.subject, b.deep r.what.says)
      let at' := (List.range d.elements.size).find? fun i => sight.counts d s i [] == some true && sight.counts d t i [] == some r.what.denied
      let its := (at'.map fun i => (d.at' i).toList.filterMap fun (r, u, j) => match d.elements[j]? with
        | some (ModelElement.number n) => if u then none else some s!"{r.said} {n}" | _ => none).getD []
      -- Of the other domains, those without which it would hold: what is wanted, and how it is interpreted, are looked at first.
      let idle := b.idleIn facts d
      -- Those without which the model is the same are left out together, by `same_between`: there it does not hold either.
      let quiet := (b.quietIn facts d).filter fun c => c.name.getPrefix != r.name.getPrefix && !idle.contains c.name
      let spared := (← meteredTask fun _ => leftOut (fun l => (b.asLargeWithout w facts l d).any fun e => b.holdsIn e r.what == some false) quiet).get
      let looks ← (facts.filter fun c => c.name.getPrefix != r.name.getPrefix).mapM fun c => return (c, ← meteredTask fun _ => Id.run do
        if idle.contains c.name || spared.contains c.name then return false
        let left := facts.filter (·.name != c.name)
        let some e := b.retraction w facts d c | return false
        return left.all fun x => b.holdsIn e x.what != some false)
      let against := looks.filterMap fun (c, l) => if l.get then some c else none
      let against := if against.isEmpty then "" else s!" / against:[{", ".intercalate (against.toList.map (·.name.said))}]"
      fail s!"code:does_not_hold / of:{r.name.said}{against} / thing:[{", ".intercalate its}]"
  for (r, n) in [(at', place), (worth, value)] do
    needed (each byte byte (.mk (.most 1) r false (.word n))) s!"code:may_have_two / of:{r.said}"
  -- No more bytes than are told; what is not written is not known to be absent.
  let counted := (b.flat (.word w)).2.any fun (.mk q r u t) => r == has && u && (match q with | .just n | .most n => n == told.size | _ => false) &&
      (match t with | .word n => n == root byte | _ => false)
  unless counted do
    let more := s!"code:may_have_more / expected:\"exactly {told.size} bytes\""
    let some f := follows | fail more
    let some next := b.all.find? (·.successor) | fail more
    let some last := told.back? | fail more
    unless d.none'.contains (last.2.2, f, false) do fail s!"code:may_go_on / after:{last.1}"
    let (byte, file, place) := (root byte, root file, root place)
    let after : Target := .con byte [.mk .some f true (.word byte)]
    let before (k : Nat) : Target := .con byte [.mk .some f false (.outer k byte)]
    let chained (s : Target) (t : Name) (dif : Dif) (m : String) : CommandElabM Unit :=
      needed { norm := false, all := true, denied := false, subject := s, says := .con t [dif] } s!"code:{m}"
    needed (each byte byte (.mk (.most 1) f true (.word byte))) s!"code:may_have_two / of:{f.said}"
    needed (each byte byte (.mk (.most 1) has false (.word file))) s!"code:may_have_two / of:{has.said}"
    chained after byte (.mk .some at' false (.con place [.mk .some next.name true (.con place [.mk .some at' true (before 3)])])) "places_not_in_order"
    chained after byte (.mk .some has false (.con file [.mk .some has true (before 2)])) "file_not_the_same"
    chained (.con byte [.mk .no f true (.word byte)]) byte (.mk .some at' false (.lit 0)) "may_be_loose"
    chained (.word file) file (.mk .no has true (.con byte [.mk .some at' false (.con place [.mk (.least 2) at' true
      (.con byte [.mk .some has false (.outer 3 file)])])])) "may_share_a_place"
  return ⟨told.map fun (_, v, _) => v.toUInt8⟩

/-- What the file is told to be and is not seen from it. Without such a sentence the bytes are the same, but it does not hold any more, or what another
domain wants does not: nothing but itself bears it out. A sentence without which the bytes are others, or are not told, is of what is written.
What the domain of the bytes, or that of what is told to start at them, says of its own words, and those below it of theirs, tells what these mean. -/
def grantedIn (w has at' worth : Name) (more : Array Name := #[]) : CommandElabM (Array Name × Array Name) := do
  let b := entries.getState (← getEnv)
  let facts := (records.getState (← getEnv)).filter (!·.what.norm)
  let bytes (d : PartialModel) : List (Nat × Nat) :=
    let number (i : Nat) (r : Name) : Option Nat := (d.at' i).toList.findSome? fun (r', u, j) =>
      if r == r' && !u then match (d.elements[j]? : Option ModelElement) with | some (ModelElement.number n) => some n | _ => none else none
    let of := (d.at' 0).toList.filterMap fun (r, u, i) => if r == has && u then some ((number i at').getD 0, (number i worth).getD 256) else none
    of.mergeSort fun x y => x.1 < y.1 || (x.1 == y.1 && x.2 ≤ y.2)
  let some whole := b.modelOfAll w facts | return (#[], #[])
  let (idle, all, whole) := (b.idleIn facts whole, whole, bytes whole)
  let base := (has :: more.toList).map (·.getPrefix) |>.eraseDups
  let below := (facts.filter (base.contains ·.name.getPrefix)).foldl (init := base) fun l r =>
    ((b.flat r.what.subject).1 :: b.morphismsOf r.what.subject ++ b.morphismsOf r.what.says).foldl (fun l n => if l.contains n.getPrefix then l else n.getPrefix :: l) l
  let far := facts.filter fun r => !below.contains r.name.getPrefix
  -- Most of the others tell nothing that is not told without them. They are left out together: where the model is the same then, it is the same without
  -- any one of them, by `same_between`. Those that told something, and those by which a thing was made as there is at most one, are looked at one by one.
  let quiet := (b.quietIn facts all).filter fun r => !idle.contains r.name && !below.contains r.name.getPrefix
  let without (l : Array Record) : Bool := (b.asLargeWithout w facts l all).any fun d =>
    bytes d == whole && facts.all fun r => b.holdsIn d r.what == some true || b.holdsIn d r.what == none && !l.any (·.name == r.name)
  let spared := (← meteredTask fun _ => leftOut without quiet).get
  let looks ← far.mapM fun r => return (r.name, ← if spared.contains r.name then pure (.pure false) else meteredTask fun _ => Id.run do
    let left := facts.filter (·.name != r.name)
    let some d := if idle.contains r.name then some all else b.retraction w facts all r | return false
    return bytes d == whole && (b.holdsIn d r.what != some true ||
      left.any fun x => x.name.getPrefix != r.name.getPrefix && b.holdsIn d x.what == some false))
  let found := looks.filterMap fun (n, l) => if l.get then some n else none
  -- One that speaks of its own domain alone tells what is wanted, and it is not seen to be so. Else it says what one domain is in another.
  let own (r : Record) := ((b.flat r.what.subject).1 :: (b.flat r.what.says).1 :: (b.morphismsOf r.what.subject ++ b.morphismsOf r.what.says)).all fun n =>
    n.isAnonymous || n.getPrefix == r.name.getPrefix || b.numeric (.word n) || b.isGiven n
  return found.partition fun n => !(facts.find? (·.name == n)).any own


end Cscl
