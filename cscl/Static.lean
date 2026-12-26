import Instance

/-! Describing without running: statements about what is outside Lean. A statement is a content of its own, so the same thing
cannot be laid down twice under two names, and what follows from the statements is found by proof. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- A statement laid down under a name. -/
structure Record where
  name : Name
  what : Statement
  deriving Inhabited

initialize records : SimplePersistentEnvExtension Record (Array Record) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }

/-! ## Texts -/

/-- All statements a text can be. -/
def Book.hear (b : Book) (s : String) (free : Bool := false) : List Statement :=
  ((b.hearSaid (b.normal s free).toList { free }).filter b.sound).filterMap fun t => match t with
    | .said norm all denied subject says => some { norm, all, denied, subject, says }
    | _ => none

def Target.whole (b : Book) (t : Target) : Target := match b.openTarget t with
  | .word n => .con n []
  | t => t

/-- The text of a statement, if it is read back as this statement and as nothing else. -/
def Book.say (b : Book) (s : Statement) : Except String String := do
  let t := b.surface (← b.tellSaid s.norm s.all s.denied s.subject s.says)
  let same (r : Statement) := r.norm == s.norm && r.all == s.all && r.denied == s.denied &&
    Target.beq r.subject (s.subject.whole b) && Target.beq r.says (s.says.whole b)
  match b.hear t with
  | [r] => if same r then return t else throw s!"read_differently / text:\"{t}\""
  | l => throw s!"readings / count:{l.length} / text:\"{t}\""

/-! ## Contents and proofs -/

def fits (t : Target) (x : Term) : CommandElabM Term := do
  match t with
  | .word n => `($(mkCIdent n) $x)
  | .con g ds => conTerm g ds x 1
  | _ => throwError "[FAIL] code:not_a_concept"

def Statement.term (s : Statement) : CommandElabM Term := do
  let x := mkIdent `x
  let a ← fits s.subject x
  let b ← fits s.says x
  let b ← if s.denied then `(¬ $b) else pure b
  if s.all then `(∀ $x:ident, $a → $b) else `(∃ $x:ident, $a ∧ $b)

/-- Does `goal` follow from the statements given, as far as a proof is found? The search is bounded: norms like "each decision has
its reason in a record" go on for ever. -/
def follows (rs : Array Record) (goal : Term) (more : Array Term := #[]) : CommandElabM Bool := do
  let env ← getEnv
  let ws := (words.getState env).filter fun w => (env.find? w).any fun i => i.type.isForall && i.type.getForallBody.isProp
  let ids := (ws ++ #[``object, ``Number, ``Sentence]).map (mkCIdent ·)
  let hyps := (← rs.mapM (·.what.term)) ++ more
  let all ← hyps.foldrM (fun h g => `($h → $g)) goal
  attempt (← `(set_option maxHeartbeats 30000 in example : $all := by intros; simp only [$[$ids:ident],*] at *; grind (instances := 300) [objectOf]))

/-- What a law comes down to, like the form of a word: where that differs, the content is another. -/
def Statement.digest (s : Statement) (b : Book) (k : Colour) : Option UInt64 :=
  let form : Target → Bool | .word _ | .con .. => true | _ => false
  if s.all && !s.denied && !s.norm && form s.subject && form s.says && b.plain k s.subject && b.plain k s.says then
    let c := b.foldl (fun c e => c.insert e.name (hash e.name)) {}
    some (together [9, seenCon b c s.subject k, seenCon b c s.says k])
  else none

/-- The statements that can bear on another: those that share a morphism with it, or with one that does. Without a morphism in
common, two statements can neither disagree nor follow from one another, unless they say nothing. -/
def bearing (rs : Array Record) (s : Statement) : CommandElabM (Array Record) := do
  let b : Book := entries.getState (← getEnv)
  let links (s : Statement) := b.morphismsOf s.subject ++ b.morphismsOf s.says
  let all := rs.map fun r => (r, links r.what)
  let mut seen := links s
  let mut hit : Array Name := #[]
  for _ in rs do
    let new := all.filter fun (r, l) => !hit.contains r.name && l.any seen.contains
    if new.isEmpty then break
    hit := hit ++ new.map (·.1.name)
    seen := seen ++ new.toList.flatMap (·.2)
  return rs.filter fun r => hit.contains r.name

/-- The morphisms that a statement itself speaks of, not those its words are made of. -/
def Statement.direct (s : Statement) : List Name :=
  let own (t : Target) := match t with | .con _ ds => ds.map fun (.mk _ r _ _) => r | _ => []
  own s.subject ++ own s.says

/-- The fewest statements from which it follows, taking away one after the other. `never`: from these it does not, a case against it is known. `of`:
the statement it is asked of. Where there are many, one alone is tried only if it speaks of the same as that. -/
def grounds (rs : Array Record) (goal : Term) (never : Array Record → Bool := fun _ => false) (of' : Option Statement := none) : CommandElabM (Option (Array Record)) := do
  let mut rs := rs
  unless ← follows rs goal do
    -- Premises that have no part in it can use up the search, so the few are tried for themselves.
    let l := rs.toList.filter fun r => rs.size ≤ 40 || of'.all fun s => r.what.direct.any s.direct.contains
    let few := l.map (#[·]) ++ (if l.length ≤ 6 then l.zipIdx.flatMap fun (a, i) => (l.drop (i + 1)).map (#[a, ·]) else [])
    let mut hit := none
    for f in (if rs.size < 2 then [] else few.filter (·.size < rs.size)) do
      if never f then continue
      if ← follows f goal then hit := some f; break
    let some f := hit | return none
    rs := f
  let mut keep := rs
  for r in rs do
    let less := keep.filter (·.name != r.name)
    if ← follows less goal then keep := less
  return some keep

def names (rs : Array Record) : String := "[" ++ ", ".intercalate (rs.toList.map (·.name.said)) ++ "]"

/-! ## A drawing in which all that is laid down holds -/

def Book.rules (rs : Array Record) (b : Book) (each : Bool := false) : List (Target × List Dif) :=
  let all := (rs.toList.filter fun r => r.what.all && !r.what.denied).map fun r => (r.what.subject, (b.flat r.what.says).2)
  -- Where there is at most one thing to go to, all that is told of it is told of the same: it is looked for by all of it together.
  let one (r : Name) (u : Bool) := all.any fun (_, ds) => ds.any fun (.mk q r' u' t) => r == r' && u == u' && b.isWord t && q.bounds.2 == some 1
  -- `each`: after that by each alone, where nothing is chosen: what one of them finds is the one of which the others are asked.
  let joined := all.map fun (s, ds) => (s, ds.flatMap fun
    | .mk .some r u (.con g es) => if !one r u then [.mk .some r u (.con g es)] else
      let whole := all.flatMap fun (s', ds') => if !s.beq s' then [] else ds'.flatMap fun
        | .mk .some r' u' (.con g' es') => if r == r' && u == u' && (b.flat (.word g)).1 == (b.flat (.word g')).1 then (b.flat (.con g' es')).2 else []
        | _ => []
      .mk .some r u (.con g whole) :: if !each || whole.length == (b.flat (.con g es)).2.length then [] else [.mk .some r u (.con g es)]
    | d => [d])
  joined

/-- Does the statement, its words written out, hold in the drawing? -/
def Sight.holdsIn (b : Sight) (d : Drawing) (s : Statement) : Option Bool := do
  let each ← (List.range d.spots.size).mapM fun i => do
    if !(← b.counts d s.subject i []) then return s.all
    return (← b.counts d s.says i []) != s.denied
  return if s.all then each.all id else each.any id

/-- Does the statement hold in the drawing? -/
def Book.holdsIn (b : Book) (d : Drawing) (s : Statement) : Option Bool :=
  b.sight.holdsIn d { s with subject := b.deep s.subject, says := b.deep s.says }

/-- Do they all hold in it? What the words stand for is looked up once for all of them. -/
def Sight.allHold (sight : Sight) (d : Drawing) (rs : List Record) : Option Bool := rs.allM fun r => sight.holdsIn d r.what
def Book.allHold (b : Book) (d : Drawing) (rs : List Record) : Option Bool := b.sight.allHold d rs

/-- How many things and numbers it speaks of. -/
partial def Target.parts : Target → Nat
  | .con _ ds => ds.foldl (fun n (.mk _ _ _ t) => n + t.parts) 1
  | _ => 1

mutual
/-- What is told, with "some" in place of "no". -/
partial def Target.unbarred : Target → Target
  | .con g ds => .con g (ds.map Dif.unbarred)
  | t => t
partial def Dif.unbarred : Dif → Dif
  | .mk q r u t => .mk (if q == .no then .some else q) r u t.unbarred
end

/-- Where laws tell two cases apart of which one denies what the other says, a drawing falls into the one that denies, as nothing is drawn
that is not asked for. These are the other ones: what is of the genus is of that kind. -/
def Book.cases (b : Book) (rs : Array Record) : List (Target × List Dif) :=
  let heads := (rs.toList.filter (·.what.all)).filterMap fun r => match r.what.subject with
    | .word n | .con n _ => (b.form? n).map fun (g, ds) => (g, ds)
    | _ => none
  heads.filterMap fun (g, ds) =>
    let one := Target.con g ds
    if heads.any fun (h, es) => !one.beq (.con h es) && one.beq (Target.con h es).unbarred then some (.word g, ds) else none

/-- Is there a drawing of a thing that is `s`, in which all of them hold, and what else is asked? `false` says nothing. `suppose` only
guides the drawing: that it holds is not asked. -/
def Book.drawnWith (b : Book) (rs : Array Record) (s : Target) (more : Drawing → Option Bool := fun _ => some true) (fresh : Bool := false)
    (suppose : List (Target × List Dif) := []) : Bool :=
  let b := b.bare
  ((b.drawing s (suppose ++ Book.rules rs b) (grown := true) (fresh := fresh)).bind fun (d, _) => do return (← b.allHold d rs.toList) && (← more d)).getD false

/-- What does not hold in the case that comes nearest: those of `rs`, and whether what else is asked does not. Nothing, if none can be drawn. -/
def Book.breaks (b : Book) (rs : Array Record) (s : Target) (also : Statement) : Option (List Name × Bool × Drawing) :=
  let b := b.bare
  let found := [false, true].filterMap fun fresh => (b.drawing s (Book.rules rs b) (grown := true) (fresh := fresh) (apart := true)).map fun (d, _) =>
    ((rs.toList.filter fun r => b.holdsIn d r.what != some true).map (·.name), b.holdsIn d also != some true, d)
  found.foldl (fun least x => match least with | some y => if x.1.length < y.1.length then some x else least | none => some x) none

def Statement.there (s : Statement) : CommandElabM Term := do
  let x := mkIdent `x; `(∃ $x:ident, $(← fits s.subject x))

/-- Is there a drawing in which the premises hold and `s`, said of every thing, does not? Then it does not follow from them. -/
def Book.drawnAgainst (b : Book) (rs : Array Record) (s : Statement) : Bool :=
  s.all && (b.denying s.subject s.says s.denied).any fun x => [false, true].any fun fresh => b.drawnWith rs x (fresh := fresh) fun d => (b.holdsIn d s).map (!·)

/-- "Every number": there are numbers in every drawing, so none has to be made for it. -/
def Book.anyNumber (b : Book) (s : Target) : Bool := b.numeric s && (b.flat s).2.isEmpty

/-- One drawing in which all of them hold, and each is about something. -/
def Book.drawnTogether (b : Book) (rs : Array Record) : Bool :=
  let b := b.bare
  [false, true].any fun fresh =>
    ((b.drawingOf ((rs.toList.map (·.what.subject)).filter fun s => !b.anyNumber s) (Book.rules rs b) (grown := true) (fresh := fresh)).bind fun d => b.allHold d rs.toList).getD false

mutual
/-- Does what is told of the things themselves stay as it is, when another drawing that shares nothing but the numbers is laid beside it?
A number then has more lines than before, so what is counted along them has to be tied, thing by thing, to one that is spoken of already:
what is tied to it so is in its own drawing. -/
partial def Book.alone (b : Book) (t : Target) : Bool := match t with
  | .con .. => (b.flat t).2.all fun d => b.aloneDif d
  | .word _ => (b.flat t).2.all fun d => b.aloneDif d
  | .said .. => false
  | _ => true
partial def Book.aloneDif (b : Book) : Dif → Bool
  | .mk q r u t =>
    let ofNumber := u && ((b.find? (·.name == r)).bind (·.ends)).any fun (_, y) => b.numeric (.word y)
    b.alone t && (!ofNumber || b.isGiven r || b.tied t)
partial def Book.tied (b : Book) (t : Target) : Bool := match t with
  | .outer _ n => n != .anonymous && !b.numeric (.word n)
  | .con .. => !b.numeric t && (b.flat t).2.any fun (.mk q _ _ t) => 0 < q.bounds.1 && b.tied t
  | _ => false
end

mutual
partial def Target.speaksOf (ns : List Name) : Target → Bool
  | .word n => ns.contains n
  | .con g ds => ns.contains g || ds.any (Dif.speaksOf ns)
  | _ => false
partial def Dif.speaksOf (ns : List Name) : Dif → Bool
  | .mk _ _ _ t => t.speaksOf ns
end

/-- Do all hold in the drawing, and is there an `s` in it? -/
def Book.stillCase (b : Book) (rs : Array Record) (s : Target) (d : Drawing) : Bool :=
  let s := b.deep s
  let sight := b.bare.sight
  ((List.range d.spots.size).any fun i => sight.counts d s i [] == some true) && b.bare.allHold d rs.toList == some true

/-- Is there a case of `s` in which all hold? Drawn for itself first; else as a part of what is defined by it, the last defined first: what
stands in a row with others may have no case but there. -/
def Book.caseFor (b : Book) (rs : Array Record) (s : Target) : Option Drawing :=
  let bare := b.bare
  let rules := Book.rules rs bare
  let alone := [false, true].findSome? fun fresh => (bare.drawing s rules (grown := true) (fresh := fresh)).bind fun (d, _) =>
    if bare.allHold d rs.toList == some true then some d else none
  alone.orElse fun _ => Id.run do
    let head := match s with | .word n | .con n _ => n | _ => .anonymous
    let wider := b.foldl (init := [head]) fun ns e => match e.form with
      | some (g, ds) => if (Target.con g ds).speaksOf ns then e.name :: ns else ns
      | none => ns
    return (wider.filter (· != head)).take 2 |>.findSome? fun w => [false, true].findSome? fun grown =>
      (bare.drawing (.word w) rules (grown := grown)).bind fun (d, _) => if b.stillCase rs s d then some d else none

/-- The same words, telling the same: a name can be given again after what had it was refused. -/
def Record.same (r q : Record) : Bool :=
  r.name == q.name && r.what.norm == q.what.norm && r.what.all == q.what.all && r.what.denied == q.what.denied &&
    r.what.subject.beq q.what.subject && r.what.says.beq q.what.says

/-- Cases that were drawn before, by the word they were drawn for. Each is held against all that is laid down whenever it is used. -/
initialize drawnBefore : IO.Ref (Std.HashMap String (Drawing × List Record)) ← IO.mkRef {}

/-- Those of them that are not among what was seen. -/
def unseen (rs : Array Record) (seen : List Record) : List Record :=
  let by' : Std.HashMap Name (List Record) := seen.foldl (fun m r => m.insert r.name (r :: m.getD r.name [])) {}
  rs.toList.filter fun r => !(by'.getD r.name []).any r.same

/-- Has each of them a case in which all hold, and can these cases be laid side by side? Then there is one of all. -/
def Book.drawnBeside (b : Book) (rs : Array Record) : CommandElabM Bool := do
  let before ← drawnBefore.get
  unless rs.all (fun r => (before[toString r.name]?.any fun (_, seen) => seen.any r.same) || r.what.all && !r.what.denied && !b.numeric r.what.subject && b.alone r.what.subject && b.alone r.what.says) do return false
  let sight := b.bare.sight
  -- What was seen to hold in a case holds: only what is laid down since is looked at.
  let mut good : Array Drawing := #[]
  let mut left : Array Record := #[]
  for r in rs do
    match (← drawnBefore.get)[toString r.name]? with
    | some (d, seen) =>
      let new := unseen rs seen
      if sight.allHold d new == some true then
        unless new.isEmpty do
          drawnBefore.modify (·.insert (toString r.name) (d, seen ++ new))
          good := good.push d
      else left := left.push r
    | none => left := left.push r
  -- What the longest word stands for is drawn as it is, with nothing chosen: if all holds in it, it is a case of all that it is about.
  if 1 < left.size then
    let sizes := (b.filter (·.form.isSome)).map fun e => ((b.deep (.word e.name)).parts, e.name)
    if let some (_, w) := sizes.foldl (init := none) fun (m : Option (Nat × Name)) x => if m.any (x.1 ≤ ·.1) then m else some x then
      if let some (d, _) := b.bare.drawing (.word w) (Book.rules rs b.bare true) then
        if sight.allHold d rs.toList == some true then good := good.push d
  -- One case has room for many: the last laid down is drawn first, for it stands on the most, and the others are looked for in it.
  for r in left.reverse do
    let there (d : Drawing) := (List.range d.spots.size).any fun i => sight.counts d r.what.subject i [] == some true
    let some d := (good.find? there).orElse fun _ => b.caseFor rs r.what.subject | return false
    unless good.any there do good := good.push d
    drawnBefore.modify (·.insert (toString r.name) (d, rs.toList))
  return true

/-- Is there a case in which all of them hold, and each is about something? Then they do not go against each other. -/
def agree (rs : Array Record) : CommandElabM Bool := do
  let b : Book := entries.getState (← getEnv)
  let there (w : World) := rs.toList.mapM fun r => do return Holds.or (← (w.things r.what.subject).mapM (w.fits r.what.subject))
  -- Each for itself first: that is one small case more, and one large case only where they cannot be laid side by side.
  if (← b.drawnBeside rs) || b.drawnTogether rs then return true
  return (World.find b (rs.map (·.what)) there []).isSome

/-! ## What a statement rests on

A statement rests on another if, with that one taken away and all others kept, there is a case in which it does not hold. Such a case
breaks the one that was taken away, so it is drawn from that. What is found this way is in every set of reasons; if it is reason
enough, there is no other set. -/

/-- The numbers at the edges of what all of these allow: what is to fall under it (`true`) and what is not. None, if one of them speaks of
more than numbers. -/
def Book.edgesOf (b : Book) (ts : List (Target × Bool)) : List Nat :=
  let lits := ts.filterMap fun | (.lit n, _) => some n | _ => none
  let top := lits.foldl max 9 + 3
  let d : Drawing := (List.range (top + 1)).foldl (fun d n => (d.number n).1) {}
  let s := b.sight
  let ok (n : Nat) := ts.all fun | (.lit m, yes) => (n == m) == yes | (t, yes) => s.counts d t n [] == some yes
  let all := (List.range top).map ok
  let at' (n : Nat) := all.getD n false
  (List.range top).filter fun n => at' n && (n == 0 || !at' (n - 1) || (n + 1 < top && !at' (n + 1)))

/-- Is it told that there is a line and that there is none? -/
def Target.against (t : Target) (b : Book) : Bool := match t with
  | .con _ ds => ds.any fun (.mk q r u t) => q == .no && b.isWord t && ds.any fun (.mk q' r' u' _) => r == r' && u == u' && 0 < q'.bounds.1
  | _ => false

/-- "It goes to none that is such" is told by where it goes: to one that lacks a differentia of these. A number that is only told of is
taken at the edges, or left open for what else is told to settle. Each way is one case of what was told, not all of it. -/
partial def Book.ways (b : Book) (t : Target) : List Target := match t with
  | .con g ds =>
    -- "None that is so" is also said of the one that is told of already: that one is not so.
    let same := ds.zipIdx.findSome? fun (d, i) => match d with
      | .mk .no r u (.con h es) => ds.zipIdx.findSome? fun (d', j) => match d' with
        | .mk .some r' u' (.con h' fs) => if r == r' && u == u' && h == h' && !es.isEmpty && !b.numeric (.con h es) then
            some ((es.flatMap Dif.denials).map fun e => Target.con g ((ds.set j (.mk .some r u (.con h (fs ++ [e])))).eraseIdx i)) else none
        | _ => none
      | _ => none
    let same := (same.getD []).filter fun t => match t with | .con _ ds => !ds.any (fun | .mk .some _ _ t => t.against b | _ => false) | _ => true
    (same.flatMap b.ways) ++
    -- All that is told of the numbers one line goes to is met by one number.
    let ofNumber : Dif → Option (Name × Target × Bool) := fun (.mk q r u t) =>
      if u || b.isGiven r || b.isWord t || !(q == .no || q == .some) || !(match t with | .lit _ => true | t => b.numeric t) then none else some (r, t, q == .some)
    let told := ds.filterMap ofNumber
    let lines := (told.map (·.1)).eraseDups.filterMap fun r =>
      match b.edgesOf ((told.filter (·.1 == r)).map (·.2)) with | [] => none | ns => some (r, ns)
    let ds := ds.filter fun d => !(ofNumber d).any fun (r, _) => lines.any (·.1 == r)
    let first := lines.foldl (init := [[]]) fun ls (r, ns) => ls.flatMap fun l => ns.map fun n => l ++ [Dif.mk .some r false (.lit n)]
    (ds.foldl (init := first) fun ls d => ls.flatMap fun l => ((dif d).map ([·]) ++ two d).map (l ++ ·)).map (.con g)
  | t => [t]
where
  -- Two numbers are any two, so the first two will do.
  two : Dif → List (List Dif)
    | .mk q r u t => if q == .least 2 && !u && b.isWord t && b.numeric t then [[.mk .some r u (.lit 0), .mk .some r u (.lit 1)]] else []
  dif : Dif → List Dif
    | .mk q r u t =>
      let d := Dif.mk q r u t
      if b.isWord t || b.isGiven r || b.numeric t || (match t with | .con .. => false | _ => true) then [d] else
      if q == .no then
        let (g, es) := b.flat t
        ((es.flatMap Dif.denials).flatMap fun e => (b.ways (.con g [e])).map fun t => .mk .some r u t) ++ [.mk .some r u (.word g), d]
      else if q == .some then (b.ways t).map fun t => .mk .some r u t
      else [d]

/-- Tell of a thing of the concept `g` that is spoken of in `t` what else is told: of the thing itself, or of one it goes to. -/
def Target.telling (t : Target) (g : Name) (more : List Dif) : List Target := match t with
  | .con h ds => (if g == h then [.con h (ds ++ more)] else []) ++ (List.range ds.length).filterMap fun i => match (ds[i]? : Option Dif) with
    | some (Dif.mk .some r u (Target.con k es)) => if k == g then some (.con h (ds.set i (.mk .some r u (.con k (es ++ more))))) else none
    | _ => none
  | _ => []

/-- What a thing is of which the statement does not hold. -/
def Book.against (b : Book) (s : Statement) : List Target :=
  if !s.all then [] else
  let (g, ds) := b.flat (b.deep s.subject)
  let (_, es) := b.flat (b.deep s.says)
  if s.denied then [.con g (ds ++ es)] else (es.flatMap Dif.denials).map fun e => .con g (ds ++ [e])

/-- The same drawing with every number one later. -/
def Drawing.later (d : Drawing) : Drawing :=
  { d with spots := d.spots.map fun | .number n => .number (n + 1) | s => s }

/-- The same drawing with one line going to another number. -/
def Drawing.moved (d : Drawing) (b : Book) : List Drawing :=
  let near := d.nearby 1 1
  (List.range d.spots.size).flatMap fun i => (d.at' i).toList.flatMap fun (r, u, j) => match d.spots[j]? with
    | some (Spot.number n) => if u || b.isGiven r then [] else (near.filter (· != n)).map fun m =>
      let less := { d with lines := (d.lines.modify i (·.erase (r, false, j))).modify j (·.erase (r, true, i)) }
      let (e, k) := less.number m
      e.line r i k
    | _ => []

/-- Is it told that a line is there and that none is, or that it goes to two numbers, where `one` says that it goes to one at most? -/
partial def Book.cannotBe (b : Book) (one : Name → Bool) : Target → Bool
  | .con _ ds =>
    let lits (r : Name) := (ds.filterMap fun (d : Dif) => match d with | .mk .some r' false (.lit n) => if r == r' then some n else none | _ => none).eraseDups
    ds.any fun (.mk q r u t) => (q == .no && b.isWord t && ds.any fun (.mk q' r' u' _) => r == r' && u == u' && 0 < q'.bounds.1) ||
      (!u && one r && 1 < (lits r).length) || (0 < q.bounds.1 && b.cannotBe one t)
  | _ => false


/-- The numbers that are told outright. -/
partial def Target.exact : Target → List Nat
  | .lit n => [n]
  | .con _ ds => ds.flatMap fun (.mk _ _ _ t) => t.exact
  | .said _ _ _ s t => s.exact ++ t.exact
  | _ => []

/-- The number `n` in the place of the thing that is `k` things further out. -/
partial def Target.at (n : Nat) (k : Nat) : Target → Target
  | .outer j g => if j == k then .lit n else .outer j g
  | .con g ds => .con g (ds.map fun (.mk q r u t) => .mk q r u (t.at n (k + 1)))
  | t => t

/-- What is told of a number is told, for one number, of the things that go to it, and of those they go to. -/
def Book.ofNumber (b : Book) (ns : List Nat) (t : Target) : List Target := match t with
  | .con g ds => if !b.numeric (.word g) then [t] else t :: ns.flatMap fun n => ds.flatMap fun d => match d with
    | .mk .some r true (.con h es) =>
      let es := es.map fun (.mk q r u t) => Dif.mk q r u (t.at n 1)
      .con h (es ++ [.mk .some r false (.lit n)]) :: es.filterMap fun e => match e with
        | .mk .some _ _ (.con h' fs) => some (.con h' fs)
        | _ => none
    | _ => []
  | t => [t]

/-- A case in which `rs` hold and `s` does not, drawn from what breaks `gone`. -/
@[specialize] def Book.withoutM {m : Type → Type} [Monad m] (stop : m Bool) (b : Book) (rs : Array Record) (gone : Option Record) (s : Statement) (tries : Nat := 40) : m (Option Drawing) :=
  let b := b.bare
  let rules := Book.rules rs b
  let starts := (b.against s).flatMap b.ways
  -- What breaks the statement, also with what a rule then asks for: there the rest can be told.
  let wider (t : Target) : List Target := match t with
    | .con g ds => rules.filterMap fun (s, es) =>
      let (h, cs) := b.flat (b.deep s)
      if h == g && es.any (fun | .mk .some _ _ (.con ..) => true | _ => false) then some (.con g (ds ++ cs ++ es.map b.deepDif)) else none
    | _ => []
  let near := b.against s
  let far := near.flatMap wider
  let against (r : Record) := (b.against r.what).flatMap (b.ofNumber (s.subject.exact ++ s.says.exact).eraseDups)
  let told : List (List Target) := match gone with
    -- Any case will do, so those are tried too that another statement speaks of; and a number is looked for in the case of something else.
    | none => if b.numeric s.subject then rs.toList.filterMap fun r => if b.numeric r.what.subject then none else some [r.what.subject] else
      starts :: rs.toList.map fun r => match b.deep r.what.subject with
        | .con g ds => starts.flatMap fun (t : Target) => t.telling g ds
        | _ => []
    | some r => ((against r).map fun (v : Target) => (b.ways v).flatMap fun (v : Target) => match v with
      | .con g ds => starts.flatMap fun (t : Target) => t.telling g ds
      | _ => [])
  -- Told together first, and the numbers chosen then. These are larger, so they are looked at last.
  let more : List (List Target) := match gone with
    | none => []
    | some r => (against r).map fun (v : Target) => match v with
        | .con g ds => ((near ++ far).flatMap fun (t : Target) => t.telling g ds).flatMap b.ways
        | _ => []
  let sight := b.sight
  let whole := rules.map fun (s, ds) => (b.deep s, ds.map b.deepDif)
  let roots := b.roots.sight
  let laid (s : Statement) := ({ s with subject := b.deep s.subject, says := b.deep s.says }, b.numeric s.subject)
  let goal := (laid s).1
  let rests := rs.map fun (r : Record) => laid r.what
  -- `first`: what is most likely not to hold is looked at first.
  let broken (d : Drawing) (first : Array (Statement × Bool) := #[]) : Option Drawing := do
    let e := d.numbered
    -- One thing that is spoken of and of which it is not so.
    let fails (s : Statement) := s.all && (List.range e.spots.size).any fun i =>
      sight.counts e s.subject i [] == some true && sight.counts e s.says i [] == some s.denied
    guard (fails goal)
    -- Of the numbers themselves only what is drawn is told.
    guard (← first.allM fun (r, ofNumber) => sight.holdsIn (if ofNumber then d else e) r)
    guard (← rests.allM fun (r, ofNumber) => sight.holdsIn (if ofNumber then d else e) r)
    -- The numbers that were put in to count over break nothing either.
    guard (!rests.any fun (r, ofNumber) => ofNumber && fails r)
    return d
  -- Of what there is at most one, all that is told of it is told together; what is told against itself is not drawn.
  let one (r : Name) (u : Bool) := rules.any fun (_, ds) => ds.any fun (.mk q r' u' t) => r == r' && u == u' && b.isWord t && q.bounds.2 == some 1
  let sorted (told : List (List Target)) := told.flatMap fun ts =>
    let ts := ((ts.take (tries * 10)).map (Target.joined one)).filter fun t => !b.cannotBe (one · false) t
    (ts.foldl (fun out t => if out.any t.beq then out else out ++ [t]) []).take tries
  -- As it is drawn; or, where several numbers would do, with another one in one place. Each is drawn once.
  let rec look (ts : List (Target × Bool)) (drawn : List Drawing) : m (Option Drawing) := match ts with
    | [] => pure (drawn.reverse.findSome? fun d => (broken d.later).orElse fun _ => 
      -- With one number moved, what did not hold before is what has to hold now.
      let bad := rests.filter fun (r, ofNumber) => sight.holdsIn (if ofNumber then d else d.numbered) r != some true
      (d.moved b).findSome? (broken · bad))
    | (t, fresh) :: ts => do
      if ← stop then return none
      match b.bare.drawingBy roots [t] whole (grown := true) (fresh := fresh) (steps := 100) with
      | none => look ts drawn
      | some d => match broken d with
        | some d => return some d
        | none => look ts (d :: drawn)
  let search (told : List (List Target)) := look ((sorted told).flatMap fun t => [(t, false), (t, true)]) []
  do
    if let some d ← search told then return some d
    search more

def Book.without (b : Book) (rs : Array Record) (gone : Option Record) (s : Statement) (tries : Nat := 40) : Option Drawing :=
  Id.run (b.withoutM (pure false) rs gone s tries)

/-- What is claimed in one source can be held against each other when all of it is laid down: one case then serves many. Here is what
waits for that, each with what it was laid down after; `none` where each is held against what is before it at once. -/
initialize waiting : IO.Ref (Option (Array (Ident × Record × Array Record))) ← IO.mkRef none

/-- Does it follow from what was laid down before it? -/
def spare (i : Ident) (same : Array Record) (r : Record) : CommandElabM Unit := do
  let b : Book := entries.getState (← getEnv)
  if let some g ← grounds same (← r.what.term) (b.drawnAgainst · r.what) (of' := some r.what) then
    logWarning m!"[WARN] record:{i.getId} / code:already_follows / from:{names g}"

/-- Lay a statement down and give its text: its content must be new, and must not disagree with what is laid down. -/
def enter (i : Ident) (what : Statement) : CommandElabM (Option String) := do
  let new : Record := { name := ← fresh i, what }
  let b : Book := entries.getState (← getEnv)
  let text ← match b.say what with
    | .ok t => pure t
    | .error m => throwError "[FAIL] record:{i.getId} / code:{m}"
  let before ← getEnv
  let t ← what.term
  if let some d := what.digest b (digests.getState before) then modifyEnv (digests.addEntry · (new.name, d))
  -- The content is a word of its own, so a second one of the same content is refused.
  elabCommand (← `(@[word] def $i : Prop := $(← if what.norm then `(ToHold $t) else pure t)))
  unless (words.getState (← getEnv)).contains new.name do
    setEnv before
    return none
  let near ← bearing (records.getState (← getEnv)) what
  let same := near.filter (·.what.norm == what.norm)
  if let some l := (← waiting.get) then if !what.norm && !near.any (·.what.norm) then
    waiting.set (some (l.push (i, new, same)))
    modifyEnv (records.addEntry · new)
    return some text
  -- First whether its denial follows, which is found where the longer way below gives out; then against what is said in the same mood,
  -- every subject taken to be there, or "every" would never disagree.
  let no ← `(False)
  let denied ← `(¬ $t)
  let against (rs : Array Record) : CommandElabM Bool := do
    if (← grounds rs denied (of' := some what)).isSome then return true
    follows (rs.push new) no (← (rs.push new).mapM (·.what.there))
  let fine ← agree (same.push new)
  if ← (do if fine then return false else against same) then
    let mut keep := same
    for r in same do
      let less := keep.filter (·.name != r.name)
      if ← against less then keep := less
    setEnv before
    throwError "[FAIL] record:{i.getId} / code:contradicts / of:{names keep}"
  -- Where there is a case against it, it does not follow.
  -- What is found out here is but a warning. Where no case of the many was found, none is looked for against one of them: it would be as large.
  -- Nor are they looked for long where there are many: only what follows from one of them alone is told then.
  let many := 40 < same.size
  let new' := (!fine && many) || b.drawnAgainst same what || !many && (b.without same none what).isSome
  if let some g ← (if new' then pure none else grounds same t (b.drawnAgainst · what) (of' := some what)) then
    logWarning m!"[WARN] record:{i.getId} / code:already_follows / from:{names g}"
  unless what.norm do
    let norms := near.filter (·.what.norm)
    if let some g ← (do if norms.isEmpty then return none else grounds norms (← `(¬ $t))) then
      logWarning m!"[WARN] record:{i.getId} / code:breaks / of:{names g}"
  modifyEnv (records.addEntry · new)
  return some text

def Statement.homs (b : Book) (s : Statement) : List Name := b.morphismsOf s.subject ++ b.morphismsOf s.says

/-- A case in which the premises hold, and `s` does (`holds`) or does not. Where there is one, no proof of the opposite can be. -/
def case (rs : Array Record) (s : Statement) (holds : Bool) : CommandElabM (Option (Nat × List String)) := do
  let b : Book := entries.getState (← getEnv)
  return World.find b (rs.map (·.what)) (fun w => do let f ← w.says s; return [if holds then f else .not f]) (s.homs b) [s.subject, s.says]

/-- Look for a case against the statement and for one of it; a proof is looked for only where there is none.
`UNPROVED`: no proof was found, which does not say that there is none, unless there is a case in which it fails. -/
def question (s : Statement) : CommandElabM Unit := do
  let b : Book := entries.getState (← getEnv)
  let text ← match b.say s with | .ok t => pure t | .error m => throwError "[FAIL] code:{m}"
  let near ← bearing ((records.getState (← getEnv)).filter (·.what.norm == s.norm)) s
  let t ← s.term
  let against ← case near s false
  if against.isNone then
    if let some g ← grounds near t then logInfo m!"[YES] {text} / from:{names g}"; return
  if (← case near s true).isNone then
    if let some g ← grounds near (← `(¬ $t)) then logInfo m!"[NO] {text} / from:{names g}"; return
  match against with
    | some (_, ls) => logInfo m!"[UNPROVED] {text} / fails_when:[{", ".intercalate ls}]"
    | none => logInfo m!"[UNPROVED] {text}"

/-- The lines of a drawing, each thing by its concept and its place among those of the concept. -/
def Drawing.told (d : Drawing) : List String :=
  let name (i : Nat) := match d.spots[i]? with
    | some (.thing g) => s!"{g.said}.{((List.range i).filter fun j => d.spots[j]? == some (Spot.thing g)).length + 1}"
    | some (.number n) => toString n
    | none => ""
  (List.range d.spots.size).flatMap fun i => (d.at' i).toList.filterMap fun (r, u, j) => if u then none else some s!"{r.said}({name i}, {name j})"

mutual
/-- The words of it that stand for something longer. -/
partial def Book.longer (b : Book) : Target → List Name
  | .word n => if (b.form? n).isSome then [n] else []
  | .con g ds => b.longer (.word g) ++ ds.flatMap b.longerDif
  | .said _ _ _ s t => b.longer s ++ b.longer t
  | _ => []
partial def Book.longerDif (b : Book) : Dif → List Name | .mk _ _ _ t => b.longer t
end

mutual
/-- These words written out. -/
partial def Book.open' (b : Book) (ws : List Name) : Target → Target
  | .word n => if ws.contains n then match b.form? n with | some (g, ds) => b.open' ws (.con g ds) | none => .word n else .word n
  | .con g ds =>
    let ds := ds.map (b.openDif ws)
    match (if ws.contains g then b.open' ws (.word g) else .word g) with | .con g es => .con g (es ++ ds) | .word g => .con g ds | t => t
  | .said n a d s t => .said n a d (b.open' ws s) (b.open' ws t)
  | t => t
partial def Book.openDif (b : Book) (ws : List Name) : Dif → Dif | .mk q r u t => .mk q r u (b.open' ws t)
end

/-- A word that is said in one place only ties nothing to anything while it stands as it is, so it is written out; one that is said in
several places is left as it is. -/
partial def Book.apart (b : Book) (ss : List Statement) : List Statement :=
  let all := ss.flatMap fun s => b.longer s.subject ++ b.longer s.says
  let once := all.filter fun w => all.count w == 1
  if once.isEmpty then ss else b.apart (ss.map fun s => { s with subject := b.open' once s.subject, says := b.open' once s.says })

/-! What comes so many steps after a number is a number that is so many at least: counting back step by step is put into one. -/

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
to another, then with what they stand for in their place. Nothing is looked for beyond the reasons that are given. -/
def joins (rs : Array Statement) (goal : Statement) (long : Bool := false) : CommandElabM Bool := do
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
  let follow := ((words.getState (← getEnv)).filter fun w => (b.find? (·.name == w)).any fun e => e.successor || e.order || e.number).map (mkCIdent ·)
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
  let ids := ((words.getState (← getEnv)).filter fun w => (b.find? (·.name == w)).any fun e => e.successor || e.order).map (mkCIdent ·)
  let deep := ss.map fun s => { s with subject := b.deep s.subject, says := b.deep s.says }
  let nums := ((words.getState (← getEnv)).filter fun w => (b.find? (·.name == w)).any (·.number)).map (mkCIdent ·)
  let byNumbers := try' deep (← `(tactic| (simp only [$[$(ids ++ nums):ident],*, next_is, below_is, goes_below, before_it, after_it, is_number, at_least, at_least_more, Element.number.injEq, true_and, and_true] at *; grind (branches := 30) [at_num, is_number, goes_below, → number_form])))
  let mut now := b.apart ss
  -- What is told of things that are there is told of each of them, one after the other: that takes longer, and goes further.
  let far : CommandElabM Bool := do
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
    attempt (← `(set_option maxHeartbeats 200000 in example : $all := by
      $start; simp only [exists_imp, and_imp, not_exists, not_and, ne_eq, Classical.not_not] at *; grind (branches := 30) (instances := 10000)))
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
    if long then if ← far then return true
  if rs.size ≤ 1 then return false
  byNumbers

/-- The least sets that have one of each of these. -/
def oneOfEach (ps : List (Name × Name)) : List (List Name) :=
  let all := ps.foldl (init := [[]]) fun ls (a, b) => ls.flatMap fun l => if l.contains a || l.contains b then [l] else [l ++ [a], l ++ [b]]
  let within (l k : List Name) := l.all k.contains
  (all.filter fun l => !all.any fun k => within k l && !within l k).foldl (fun out l => if out.any (fun k => within k l && within l k) then out else out ++ [l]) []

/-- What was found to follow already, and from which reasons. -/
abbrev Found := Array (Record × List Name)

/-- What a reason is sought among: a case against the statement is drawn from what was asked so far, and of what it breaks the one that is
nearest to what is spoken of already is asked for next, until no case is found soon. -/
def Book.askedOf (b : Book) (near : Array Record) (s : Statement) : BaseIO (Array Record) := do
  let links (s : Statement) := b.morphismsOf s.subject ++ b.morphismsOf s.says
  let mut asked : Array Record := #[]
  let mut seen := links s
  for _ in near do
    let look ← BaseIO.asTask (prio := .dedicated) (b.withoutM IO.checkCanceled asked none s 2)
    let mut waited := 0
    while waited < 40 && !(← IO.hasFinished look) do IO.sleep 25; waited := waited + 1
    if !(← IO.hasFinished look) then IO.cancel look; break
    let some d := look.get | break
    let broken := near.filter fun r => !asked.any (·.name == r.name) &&
      b.bare.holdsIn (if b.numeric r.what.subject then d else d.numbered) r.what == some false
    let far (r : Record) := ((links r.what).filter (!seen.contains ·)).length
    let next := broken.foldl (init := none) fun (m : Option Record) r => match m with
      | some m => if far r < far m then some r else some m
      | none => some r
    let some r := next | break
    asked := asked.push r
    seen := seen ++ links r.what
  return asked

/-- Is there one set of reasons for it, and which? What was found before is used where its own reasons are among those that are looked at. -/
def reasons (s : Statement) (found : Found) : CommandElabM Found := do
  let b : Book := entries.getState (← getEnv)
  let text ← match b.say s with | .ok t => pure t | .error m => throwError "[FAIL] code:{m}"
  let near ← bearing ((records.getState (← getEnv)).filter fun r => r.what.norm == s.norm && r.what.all) s
  let less (ns : List Name) := near.filter fun r => !ns.contains r.name
  let refuse (tries : Nat) : CommandElabM Unit := do
    if let some d := b.without near none s tries then
      throwError "[FAIL] why:\"{text}\" / code:does_not_follow / case:[{", ".intercalate d.told}]"
  -- Each is looked at for itself, so they are drawn at the same time.
  let each (rs : Array Record) (tries : Nat := 40) : Array (Record × Drawing) :=
    (rs.map fun r => (r, Task.spawn fun _ => b.without (rs.filter (·.name != r.name)) (some r) s tries)).filterMap fun (r, d) => d.get.map (r, ·)
  let enough (rs : Array Record) (long : Bool := false) : CommandElabM Bool := do
    let ns := rs.toList.map (·.name)
    let before := (found.filter (·.2.all ns.contains)).map (·.1.what)
    let rs := rs.map (·.what)
    -- What was found of the same concept is put together first, without going back to its reasons.
    let same := before.filter fun f => (b.flat f.subject).1 == (b.flat s.subject).1
    if rs.size == 1 then if ← joins rs s then return true
    if 1 < same.size then if ← joins same s then return true
    if !before.isEmpty then if ← joins (rs ++ before) s long then return true
    joins rs s long
  let tell (cases : Array (Record × Drawing)) : CommandElabM Unit := for (r, d) in cases do
    logInfo m!"[INFO] without:{r.name.said} / case:[{", ".intercalate d.told}]"
  let byTurn := (b.flat s.subject).2.any fun (.mk _ r u t) => !u && b.numeric t && b.isWord t && !b.isNext r
  -- Each of those that have a case is in every set of reasons. So if it follows from those that are found so far, they are the one set, and
  -- there is no case for any other, nor against the sentence: what is still being looked for is dropped.
  if byTurn && !found.isEmpty then refuse 2 else
    -- All go on side by side, so that what is found soon does not wait for what is not there; while a proof is tried, they rest.
    let proving ← IO.mkRef false
    let stop : BaseIO Bool := do
      while (← proving.get) && !(← IO.checkCanceled) do IO.sleep 20
      IO.checkCanceled
    let start (gone : Option Record) : BaseIO (Task (Option Drawing)) := BaseIO.asTask (prio := .dedicated) do
      let rs := match gone with | some r => near.filter (·.name != r.name) | none => near
      for tries in [2, 12] do
        if let some d ← b.withoutM stop rs gone s tries then return some d
      return none
    let asked ← b.askedOf near s

    let whole ← start none
    let mut looks ← asked.mapM fun r => do return (r, ← start (some r))
    let drop (looks : Array (Record × Task (Option Drawing))) : BaseIO Unit := do IO.cancel whole; looks.forM fun (_, l) => IO.cancel l
    let mut tried := 0
    let mut seen := 0
    let mut open' := true
    let mut calm := 0
    while open' do
      if (← IO.hasFinished whole) then if let some d := whole.get then
        drop looks
        throwError "[FAIL] why:\"{text}\" / code:does_not_follow / case:[{", ".intercalate d.told}]"
      let ended ← looks.filterM fun (_, l) => IO.hasFinished l
      let cases := near.filterMap fun r => (ended.find? (·.1.name == r.name)).bind fun (_, l) => l.get.map (r, ·)
      open' := ended.size < looks.size || !(← IO.hasFinished whole)
      -- A proof is tried when no new case has come for a moment.
      calm := if cases.size == seen then calm + 1 else 0
      -- The long one is tried once, when none has come for longer.
      let long := calm == 30 || !open' && calm < 30
      if cases.size == seen && tried < seen || !open' && tried < cases.size || long && 5 < cases.size then
        tried := cases.size
        let own := cases.map (·.1)
        proving.set true
        let e ← enough own (long && 5 < own.size)
        proving.set false
        if e then
          drop looks
          tell cases
          logInfo m!"[YES] why:\"{text}\" / reason:{names own}"
          return found.push ({ name := .anonymous, what := s }, own.toList.map (·.name))
      seen := cases.size
      -- Those that were asked for are not enough: the others are looked at too.
      if ended.size == looks.size && looks.size < near.size && tried == cases.size then
        let rest := near.filter fun r => !looks.any (·.1.name == r.name)
        looks := looks ++ (← rest.mapM fun r => do return (r, ← start (some r)))
        open' := true
      if open' then IO.sleep 100
  refuse 40
  let cases := each near
  let own := cases.map (·.1)
  -- A sentence that was found stands for its reasons. Which of them are asked for is seen from the cases: each time what the case breaks is added.
  let settled := (found.filter fun f => !f.1.what.norm && f.1.what.all).filterMap fun (r, ns) => match b.say r.what with
    | .ok t => some (({ r with name := .mkSimple s!"'{t}'" } : Record), ns)
    | .error _ => none
  let byFound (few : Bool) : CommandElabM (Option Found) := do
    let mut asked : Array (Record × List Name) := #[]
    let mut again : List Name := []
    let mut open' := true
    for _ in List.range 12 do
      let gone := (if asked.isEmpty then settled else asked).toList.flatMap (·.2)
      let less := near.filter fun r => !gone.contains r.name || again.contains r.name
      let some d := b.without (less ++ asked.map (·.1)) none s | open' := asked.isEmpty; break
      let breaks (r : Record) := b.bare.holdsIn (if b.numeric r.what.subject then d else d.numbered) r.what == some false
      if let some f := settled.reverse.find? fun f => breaks f.1 && !asked.any (·.1.name == f.1.name) then asked := asked.push f
      else if let some r := near.find? fun r => breaks r && !less.any (·.name == r.name) then again := r.name :: again
      else break
    if open' then return none
    if few && !asked.any (fun f => f.2.any fun n => !own.any (·.name == n)) then return none
    let stood := asked.toList.flatMap (·.2)
    let all := (near.filter fun r => !stood.contains r.name || again.contains r.name) ++ asked.map (·.1)
    let cases := each all
    let own := cases.map (·.1)
    if ← joins (own.map (·.what)) s then
      for (r, d) in cases do logInfo m!"[INFO] without:{r.name.said} / case:[{", ".intercalate d.told}]"
      logInfo m!"[YES] why:\"{text}\" / reason:{names own}"
      let rests := own.toList.flatMap fun r => (asked.find? (·.1.name == r.name)).elim [r.name] (·.2)
      return some (found.push ({ name := .anonymous, what := s }, rests.eraseDups))
    return none
  -- Where a reason of theirs has no case of its own, those that have one are too few: the sentences come first.
  if byTurn then if let some f ← byFound true then return f
  tell cases
  if ← enough own then
    logInfo m!"[YES] why:\"{text}\" / reason:{names own}"
    return found.push ({ name := .anonymous, what := s }, own.toList.map (·.name))
  if let some f ← byFound false then return f
  -- Two of which one is enough: without both there is a case, without one of them there is none.
  let rest := (near.filter fun r => !own.any (·.name == r.name)).toList
  let pairs := (rest.zipIdx.flatMap fun (r, i) => (rest.drop (i + 1)).map (r, ·)).filter fun (r, r') => (b.without (less [r.name, r'.name]) (some r) s).isSome
  let sets := (oneOfEach (pairs.map fun (r, r') => (r.name, r'.name))).map fun ns => own ++ (rest.filter fun r => ns.contains r.name).toArray
  if pairs.isEmpty then logInfo m!"[OPEN] why:\"{text}\" / in_every_reason:{names own}"; return found
  let sure ← sets.filterM fun rs => enough rs
  let said := ", ".intercalate (sets.map names)
  if 2 ≤ sure.length then throwError "[FAIL] why:\"{text}\" / code:more_than_one_reason / reasons:[{", ".intercalate (sure.map names)}]"
  logInfo m!"[OPEN] why:\"{text}\" / one_of:[{said}]"
  return found

end Cscl
