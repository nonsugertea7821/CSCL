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
  attempt (← `(example : $all := by intros; simp only [$[$ids:ident],*] at *; grind (instances := 300) [objectOf]))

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

/-- The fewest statements from which it follows, taking away one after the other. -/
def grounds (rs : Array Record) (goal : Term) : CommandElabM (Option (Array Record)) := do
  let mut rs := rs
  unless ← follows rs goal do
    -- Premises that have no part in it can use up the search, so the few are tried for themselves.
    let l := rs.toList
    let few := l.map (#[·]) ++ (if l.length ≤ 6 then l.zipIdx.flatMap fun (a, i) => (l.drop (i + 1)).map (#[a, ·]) else [])
    let mut hit := none
    for f in (if rs.size < 2 then [] else few.filter (·.size < rs.size)) do
      if ← follows f goal then hit := some f; break
    let some f := hit | return none
    rs := f
  let mut keep := rs
  for r in rs do
    let less := keep.filter (·.name != r.name)
    if ← follows less goal then keep := less
  return some keep

def names (rs : Array Record) : String := "[" ++ ", ".intercalate (rs.toList.map (·.name.getString!)) ++ "]"

/-! ## A drawing in which all that is laid down holds -/

def Book.rules (rs : Array Record) (b : Book) : List (Target × List Dif) :=
  let all := (rs.toList.filter fun r => r.what.all && !r.what.denied).map fun r => (r.what.subject, (b.flat r.what.says).2)
  -- Where there is at most one thing to go to, all that is told of it is told of the same: it is looked for by all of it together.
  let one (r : Name) (u : Bool) := all.any fun (_, ds) => ds.any fun (.mk q r' u' t) => r == r' && u == u' && b.isWord t && q.bounds.2 == some 1
  let joined := all.map fun (s, ds) => (s, ds.map fun
    | .mk .some r u (.con g es) => if !one r u then .mk .some r u (.con g es) else
      .mk .some r u (.con g (all.flatMap fun (s', ds') => if !s.beq s' then [] else ds'.flatMap fun
        | .mk .some r' u' (.con g' es') => if r == r' && u == u' && (b.flat (.word g)).1 == (b.flat (.word g')).1 then (b.flat (.con g' es')).2 else []
        | _ => []))
    | d => d)
  joined

/-- Does the statement hold in the drawing? -/
def Book.holdsIn (b : Book) (d : Drawing) (s : Statement) : Option Bool := do
  let s := { s with subject := b.deep s.subject, says := b.deep s.says }
  let b := b.sight
  let each ← (List.range d.spots.size).mapM fun i => do
    if !(← b.counts d s.subject i []) then return s.all
    return (← b.counts d s.says i []) != s.denied
  return if s.all then each.all id else each.any id

/-- Is there a drawing of a thing that is `s`, in which all of them hold, and what else is asked? `false` says nothing. -/
def Book.drawnWith (b : Book) (rs : Array Record) (s : Target) (more : Drawing → Option Bool := fun _ => some true) (fresh : Bool := false) : Bool :=
  let b := b.bare
  ((b.drawing s (Book.rules rs b) (grown := true) (fresh := fresh)).bind fun (d, _) => do return (← rs.allM fun r => b.holdsIn d r.what) && (← more d)).getD false

/-- What does not hold in the case that comes nearest: those of `rs`, and whether what else is asked does not. Nothing, if none can be drawn. -/
def Book.breaks (b : Book) (rs : Array Record) (s : Target) (also : Statement) : Option (List Name × Bool × Drawing) :=
  let b := b.bare
  let found := [false, true].filterMap fun fresh => (b.drawing s (Book.rules rs b) (grown := true) (fresh := fresh)).map fun (d, _) =>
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
    ((b.drawingOf ((rs.toList.map (·.what.subject)).filter fun s => !b.anyNumber s) (Book.rules rs b) (grown := true) (fresh := fresh)).bind fun d => rs.allM fun r => b.holdsIn d r.what).getD false

mutual
/-- Does what is told of the things themselves stay as it is, when another drawing that shares nothing but the numbers is laid beside it?
A number then has more lines than before: nothing may be said of how few it has, and what is asked for along them has to be tied, thing
by thing, to one that is spoken of already. -/
partial def Book.alone (b : Book) (t : Target) : Bool := match t with
  | .con .. => (b.flat t).2.all fun d => b.aloneDif d
  | .word _ => (b.flat t).2.all fun d => b.aloneDif d
  | .said .. => false
  | _ => true
partial def Book.aloneDif (b : Book) : Dif → Bool
  | .mk q r u t =>
    let ofNumber := u && ((b.find? (·.name == r)).bind (·.ends)).any fun (_, y) => b.numeric (.word y)
    b.alone t && (!ofNumber || b.isNext r || (q.bounds.2.isNone && b.tied t))
partial def Book.tied (b : Book) (t : Target) : Bool := match t with
  | .outer _ n => n != .anonymous && !b.numeric (.word n)
  | .con .. => !b.numeric t && (b.flat t).2.any fun (.mk q _ _ t) => 0 < q.bounds.1 && b.tied t
  | _ => false
end

/-- Has each of them a case in which all hold, and can these cases be laid side by side? Then there is one of all. -/
def Book.drawnBeside (b : Book) (rs : Array Record) : Bool :=
  rs.all (fun r => r.what.all && !r.what.denied && !b.numeric r.what.subject && b.alone r.what.subject && b.alone r.what.says) &&
  rs.all fun r => [false, true].any fun fresh => b.drawnWith rs r.what.subject (fresh := fresh)

/-- Is there a case in which all of them hold, and each is about something? Then they do not go against each other. -/
def agree (rs : Array Record) : CommandElabM Bool := do
  let b : Book := entries.getState (← getEnv)
  let there (w : World) := rs.toList.mapM fun r => do return Holds.or (← (w.things r.what.subject).mapM (w.fits r.what.subject))
  if b.drawnTogether rs || b.drawnBeside rs then return true
  return (World.find b (rs.map (·.what)) there []).isSome

/-- Lay a statement down and give its text: its content must be new, and must not disagree with what is laid down. -/
def enter (i : Ident) (what : Statement) : CommandElabM (Option String) := do
  let new : Record := { name := ← fresh i, what }
  let b : Book := entries.getState (← getEnv)
  let text ← match b.say what with
    | .ok t => pure t
    | .error m => throwError "[FAIL] record:{i.getId} / code:{m}"
  let before ← getEnv
  let t ← what.term
  -- The content is a word of its own, so a second one of the same content is refused.
  elabCommand (← `(@[word] def $i : Prop := $(← if what.norm then `(ToHold $t) else pure t)))
  unless (words.getState (← getEnv)).contains new.name do
    setEnv before
    return none
  let near ← bearing (records.getState (← getEnv)) what
  let same := near.filter (·.what.norm == what.norm)
  -- First whether its denial follows, which is found where the longer way below gives out; then against what is said in the same mood,
  -- every subject taken to be there, or "every" would never disagree.
  let no ← `(False)
  let denied ← `(¬ $t)
  let against (rs : Array Record) : CommandElabM Bool := do
    if (← grounds rs denied).isSome then return true
    follows (rs.push new) no (← (rs.push new).mapM (·.what.there))
  if ← (do if ← agree (same.push new) then return false else against same) then
    let mut keep := same
    for r in same do
      let less := keep.filter (·.name != r.name)
      if ← against less then keep := less
    setEnv before
    throwError "[FAIL] record:{i.getId} / code:contradicts / of:{names keep}"
  -- Where there is a case against it, it does not follow.
  let new' := b.drawnAgainst same what
  if let some g ← (if new' then pure none else grounds same t) then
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

end Cscl
