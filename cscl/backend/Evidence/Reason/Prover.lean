import Evidence.Reason.Solver

/-! Takes a few statements and one more, and proves that it follows from them, each used on the very thing that is spoken of. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

mutual
/-- The words of it that stand for something longer. What a link that is `shut` goes to is not looked into. -/
partial def Book.longer (b : Book) (t : Target) (shut : Name → Bool := fun _ => false) : List Name := match t with
  | .word n => if (b.form? n).isSome then [n] else []
  | .con g ds => b.longer (.word g) ++ ds.flatMap (b.longerDif shut)
  | .said _ _ _ s t => b.longer s shut ++ b.longer t shut
  | _ => []
partial def Book.longerDif (b : Book) (shut : Name → Bool) : Dif → List Name | .mk _ r _ t => if shut r then [] else b.longer t shut
end

mutual
/-- These words written out, but for those that a link which is `shut` goes to. -/
partial def Book.open' (b : Book) (ws : List Name) (t : Target) (shut : Name → Bool := fun _ => false) : Target := match t with
  | .word n => if ws.contains n then match b.form? n with | some (g, ds) => b.open' ws (.con g ds) shut | none => .word n else .word n
  | .con g ds =>
    let ds := ds.map (b.openDif ws shut)
    match (if ws.contains g then b.open' ws (.word g) shut else .word g) with | .con g es => .con g (es ++ ds) | .word g => .con g ds | t => t
  | .said n a d s t => .said n a d (b.open' ws s shut) (b.open' ws t shut)
  | t => t
partial def Book.openDif (b : Book) (ws : List Name) (shut : Name → Bool) : Dif → Dif
  | .mk q r u t => .mk q r u (if shut r then t else b.open' ws t shut)
end

/-- A word that is said in one place only ties nothing to anything while it stands as it is, so it is written out; one that is said in
several places is left as it is. -/
partial def Book.apart (b : Book) (ss : List Statement) : List Statement :=
  let all := ss.flatMap fun s => b.longer s.subject ++ b.longer s.says
  let once := all.filter fun w => all.count w == 1
  if once.isEmpty then ss else b.apart (ss.map fun s => { s with subject := b.open' once s.subject, says := b.open' once s.says })

def AtLeast (k : Nat) : Element → Prop | .number n => k ≤ n | _ => False
theorem before_it (x : Element) (P : Element → Prop) : (∃ y, Successor y x ∧ P y) ↔ ∃ n, x = .number (n + 1) ∧ P (.number n) :=
  ⟨fun ⟨_, ⟨n, e, h⟩, p⟩ => ⟨n, h, e ▸ p⟩, fun ⟨n, h, p⟩ => ⟨_, ⟨n, rfl, h⟩, p⟩⟩
theorem after_it (x : Element) (P : Element → Prop) : (∃ y, Successor x y ∧ P y) ↔ ∃ n, x = .number n ∧ P (.number (n + 1)) :=
  ⟨fun ⟨_, ⟨n, e, h⟩, p⟩ => ⟨n, e, h ▸ p⟩, fun ⟨n, h, p⟩ => ⟨_, ⟨n, h, rfl⟩, p⟩⟩
theorem at_least (x : Element) (k : Nat) : (∃ n, x = .number (n + k)) ↔ AtLeast k x := by
  cases x with
  | number a => simp only [AtLeast, Element.number.injEq]; exact ⟨fun ⟨n, e⟩ => by omega, fun h => ⟨a - k, by omega⟩⟩
  | _ => simp [AtLeast]
theorem at_least_more (x : Element) (k j : Nat) : (∃ n, x = .number (n + k) ∧ AtLeast j (.number n)) ↔ AtLeast (j + k) x := by
  cases x with
  | number a => simp only [AtLeast, Element.number.injEq]; exact ⟨fun ⟨n, e, h⟩ => by omega, fun h => ⟨a - k, by omega, by omega⟩⟩
  | _ => simp [AtLeast]
theorem next_is (x y : Element) : ((Number x ∧ Number y) ∧ Successor x y) ↔ Successor x y :=
  ⟨fun h => h.2, fun ⟨n, e, h⟩ => ⟨⟨e ▸ rfl, h ▸ rfl⟩, n, e, h⟩⟩
theorem below_is (x y : Element) : ((Number x ∧ Number y) ∧ Below x y) ↔ Below x y :=
  ⟨fun h => h.2, fun ⟨m, n, e, h, l⟩ => ⟨⟨e ▸ rfl, h ▸ rfl⟩, m, n, e, h, l⟩⟩
theorem goes_below (m n : Nat) : Below (.number m) (.number n) ↔ m < n :=
  ⟨fun ⟨_, _, e, h, l⟩ => by cases e; cases h; exact l, fun l => ⟨m, n, rfl, rfl, l⟩⟩
theorem is_number (n : Nat) : Number (.number n) := rfl
theorem number_form (x : Element) (h : Number x) : ∃ n, x = .number n := by cases x <;> simp_all [Number, objectOf]
theorem at_num (k n : Nat) : AtLeast k (.number n) ↔ k ≤ n := Iff.rfl

/-- A reason, used on a thing: it bears on it, or the thing is not one of those it speaks of. -/
theorem used {a b : Prop} (h : a → b) : (a ∧ b) ∨ ¬ a := (Classical.em a).imp (fun x => ⟨x, h x⟩) id

theorem goes_next (n : Nat) : Successor (.number n) (.number (n + 1)) := ⟨n, rfl, rfl⟩
theorem came_from {m k : Element} {n : Nat} (h : Successor m k) (e : k = .number (n + 1)) : m = .number n := by
  obtain ⟨a, rfl, rfl⟩ := h; simp_all

/-- What is so at every number is shown from one number to the next: every number is come to that way from the first. -/
theorem at_every {r : Element → Element → Prop} {A P : Element → Prop} (h : ∀ (n : Nat) x, r x (.number n) → A x → P x)
    (some' : ∀ x, A x → ∃ y, Number y ∧ r x y) : ∀ x, A x → P x := fun x a =>
  let ⟨y, k, e⟩ := some' x a
  let ⟨n, f⟩ := number_form y k
  h n x (f ▸ e) a

/-- Does it follow from these few, each used on the very thing that is spoken of? First with the words as they are, as far as they tie one
to another, then with what they stand for in their place. Nothing is looked for beyond the reasons that are given. `asked`: a
question is to be answered by it, so what is told of other things than the one spoken of is gone through as well; `quick`: in no other way. -/
def joins (rs : Array Statement) (goal : Statement) (long : Bool := false) (asked quick : Bool := false) : CommandElabM Bool := do
  let b : Book := entries.getState (← getEnv)
  let hs := (List.range rs.size).toArray.map fun i => mkIdent (.mkSimple s!"h{i}")
  let x := mkIdent `x
  let uses ← hs.mapM fun h => `(tactic| try rcases used ($h $x) with u | u)
  let said ← hs.mapM fun h => `(tactic| try have := used ($h $x))
  let start ← `(tactic| intro $hs:ident* $x:ident)
  let try' (ss : List Statement) (last : TSyntax `tactic) : CommandElabM Bool := do
    let goal := ss.getLastD goal
    let all ← ss.dropLast.foldrM (fun s g => do `($(← s.term) → $g)) (← goal.term)
    if ← attempt (← `(set_option maxHeartbeats 20000 in example : $all := by $start; $last)) then return true
    -- Every reason is laid before it as "it bears on this and says so, or it does not bear on it"; which of the two is split only as needed.
    if ← attempt (← `(set_option maxHeartbeats 20000 in example : $all := by $start; $[$said]*; $last)) then return true
    if 5 < hs.size then return false
    let mut tail := last
    for u in uses.reverse do tail := ← `(tactic| ($u <;> $tail))
    attempt (← `(set_option maxHeartbeats 20000 in example : $all := by $start; $tail))
  let ss := rs.toList ++ [goal]
  -- Where the thing is told by a number, it is also tried from one number to the next.
  let turns := (b.flat goal.subject).2.filterMap fun (.mk q r u t) => match q with
    | .some => if !u && b.numeric t && b.isWord t && !b.isNext r then some r else none
    | _ => none
  let follow := ((words.getState (← getEnv)).filter fun w => (b.entry? w).any fun e => e.successor || e.order || e.number).map (mkCIdent ·)
  let onward (ss : List Statement) : CommandElabM Bool := turns.anyM fun r => do
    let all ← ss.dropLast.foldrM (fun s g => do `($(← s.term) → $g)) (← (ss.getLastD goal).term)
    attempt (← `(set_option maxHeartbeats 40000 in example : $all := by
      intro $hs:ident*
      refine at_every (r := $(mkCIdent r)) ?_ ?_
      · intro n
        -- The next number is told of this one alone: told of every number, there would be no end of numbers.
        induction n with
        | zero => simp only [exists_imp, and_imp, $[$follow:ident],*, next_is, below_is, goes_below, is_number, true_and] at *; grind (branches := 30) [is_number, goes_below]
        | succ n ih => have := goes_next n; simp only [exists_imp, and_imp, $[$follow:ident],*, next_is, below_is, goes_below, is_number, true_and] at *; grind (branches := 30) [is_number, → came_from]
      · simp only [$[$follow:ident],*]; grind))
  let write (ws : List Name) (ss : List Statement) := b.apart (ss.map fun s => { s with subject := b.open' ws s.subject, says := b.open' ws s.says })
  let ids := ((words.getState (← getEnv)).filter fun w => (b.entry? w).any fun e => e.successor || e.order).map (mkCIdent ·)
  let deep := ss.map fun s => { s with subject := b.deep s.subject, says := b.deep s.says }
  let nums := ((words.getState (← getEnv)).filter fun w => (b.entry? w).any (·.number)).map (mkCIdent ·)
  let byNumbers := try' deep (← `(tactic| (simp only [$[$(ids ++ nums):ident],*, next_is, below_is, goes_below, before_it, after_it, is_number, at_least, at_least_more, Element.number.injEq, true_and, and_true] at *; grind (branches := 30) [at_num, is_number, goes_below, → number_form])))
  let mut now := b.apart ss
  -- What is told of things that are there is told of each of them, one after the other: that takes longer, and goes further.
  let far (within : Nat) : CommandElabM Bool := do
    -- A word that two of them speak of ties them together as it is. One that only one of them speaks of says nothing until it is written out.
    let mut ss := ss
    for _ in List.range 8 do
      let told := ss.map fun s => (b.longer s.subject ++ b.longer s.says).eraseDups
      let alone := told.flatten.filter fun w => (told.filter (·.contains w)).length == 1
      if alone.isEmpty then break
      ss := ss.map fun s => { s with subject := b.open' alone s.subject, says := b.open' alone s.says }
    -- "Every such thing is such a thing that ...": what is told of it twice is told once.
    ss := (b.apart ss).map fun s => match s.says with
      | .con g ds => if s.all && !s.denied then
          let has := match s.subject with | .con _ es => es | _ => []
          let left := ds.filter fun d => !has.any fun e => (Target.con g [d]).beq (.con g [e])
          let same := match s.subject with | .word h | .con h _ => h == g | _ => false
          if same && !left.isEmpty then { s with says := .con g left } else s
        else s
      | _ => s
    let goal := ss.getLastD goal
    let all ← ss.dropLast.foldrM (fun s g => do `($(← s.term) → $g)) (← goal.term)
    attempt (← `(set_option maxHeartbeats $(Syntax.mkNumLit (toString within)) in example : $all := by
      $start; simp only [exists_imp, and_imp, not_exists, not_and, ne_eq, Classical.not_not] at *; grind (branches := 30) (instances := 10000)))
  -- From the outside in, one layer after the other, and taken apart: most are proved so at a small part of what the ways below take where they fail.
  -- A word that is not reached stays a word: words that stand on one another say the same many times over when all are written out. Where that
  -- makes little more of any of them, all is written out at once.
  if asked then
    let size (s : Statement) := s.subject.parts + s.says.parts
    -- Each is looked at for itself: one that grows much is not made up for by others that do not.
    let mut ss := if (ss.zip deep).all fun (s, d) => size d ≤ 3 * size s then deep else ss
    -- The cone of influence: what is to follow speaks of some links, and what a reason says of one of these bears on it, and so does what that
    -- speaks of. Each thing a reason says is looked at for itself. What another link goes to has no part in it, so it stays as it is. It is written
    -- out last, for what is told of a thing may also be told against itself; not in the quick way, where many that prove nothing are tried.
    let links (t : Target) := (b.morphismsOf t).filter fun n => !b.written n
    let parts := rs.toList.flatMap fun s =>
      let (g, ds) := b.flat s.says
      ds.map fun d => (links (.con g [d]), links s.subject)
    let spoken := (List.range 8).foldl (init := links goal.says) fun l _ =>
      (l ++ (parts.filter fun (says, _) => says.isEmpty || says.any l.contains).flatMap fun (says, of) => says ++ of).eraseDups
    let mut aside := true
    for _ in List.range 16 do
      let all ← ss.dropLast.foldrM (fun s g => do `($(← s.term) → $g)) (← (ss.getLastD goal).term)
      if ← attempt (← `(set_option maxHeartbeats 20000 in example : $all := by
        $start; simp only [exists_imp, and_imp, not_exists, not_and, ne_eq, Classical.not_not] at *; grind (branches := 30) (instances := 10000))) then return true
      let leftBy (shut : Name → Bool) := (ss.flatMap fun s => b.longer s.subject shut ++ b.longer s.says shut).eraseDups
      let apart (r : Name) := !b.isGiven r && !spoken.contains r
      if aside && (leftBy apart).isEmpty then
        if quick then return false
        aside := false
      let shut := if aside then apart else fun _ => false
      let left := leftBy shut
      -- A word waits for all that it is within, so it is written out in every place at the same time.
      let inner := Id.run do
        let mut (all, now) := (([] : List Name), left)
        for _ in List.range 60 do
          now := (now.flatMap fun w => match b.form? w with | some (g, ds) => b.longer (.con g ds) shut | none => []).eraseDups.filter (!all.contains ·)
          if now.isEmpty then break
          all := all ++ now
        return all
      let outer := left.filter fun w => !inner.contains w
      if outer.isEmpty then break
      ss := ss.map fun s => { s with subject := b.open' outer s.subject shut, says := b.open' outer s.says shut }
    if quick then return false
    if ← far 20000 then return true
  if ← try' now (← `(tactic| grind (branches := 30))) then return true
  -- Where there is little to put together, all is written out at once.
  if rs.size ≤ 1 then if ← byNumbers then return true
  -- Whether a reason bears on the thing is seen from what it is said of: what that stands for is written out next.
  let heads := now.filterMap fun s => match s.subject with | .word n | .con n _ => if (b.form? n).isSome then some n else none | _ => none
  now := write heads.eraseDups now
  -- Then from the outside in, one layer after the other: what is not reached stays a word.
  for _ in List.range 6 do
    if ← try' now (← `(tactic| grind (branches := 30))) then return true
    if ← onward now then return true
    let left := (now.flatMap fun s => b.longer s.subject ++ b.longer s.says).eraseDups
    let inner := left.flatMap fun w => match b.form? w with | some (g, ds) => b.longer (.con g ds) | none => []
    let outer := left.filter fun w => !inner.contains w
    if outer.isEmpty then break
    now := write outer now
    if long then if ← far 200000 then return true
  if rs.size ≤ 1 then return false
  byNumbers

/-- What it would be for nothing to be there that this claims there is: what "some" says is there, and what "every" is said of. -/
def Statement.nowhere (b : Book) (s : Statement) : Statement :=
  if s.all then { norm := false, all := true, denied := true, subject := s.subject, says := .word (b.flat s.subject).1 }
  else { norm := false, all := true, denied := !s.denied, subject := s.subject, says := s.says }

/-- Do these leave no room for what one of them claims to be there? The last is looked at first, as the others were held against each other before. -/
def crowdedOut (rs : Array Record) : CommandElabM (Option Name) := do
  let b : Book := entries.getState (← getEnv)
  let laws := (rs.filter (·.what.all)).map (·.what)
  if laws.isEmpty || crowd < laws.size then return none
  for r in rs.reverse do if ← joins laws (r.what.nowhere b) then return some r.name
  return none
where
  /-- With more of them the search is not worth its time. -/
  crowd := 12

end Cscl
