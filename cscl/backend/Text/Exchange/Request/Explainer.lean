import Evidence.Model.Denier
import Evidence.Reason.Prover
import Text.Sayer
import Text.Exchange.Request.Certifier

/-! Takes a statement and gives the statements it follows from, and whether another set of them would do. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- The least sets that have one of each of these. -/
def oneOfEach (ps : List (Name × Name)) : List (List Name) :=
  let all := ps.foldl (init := [[]]) fun ls (a, b) => ls.flatMap fun l => if l.contains a || l.contains b then [l] else [l ++ [a], l ++ [b]]
  let within (l k : List Name) := l.all k.contains
  (all.filter fun l => !all.any fun k => within k l && !within l k).foldl (fun out l => if out.any (fun k => within k l && within l k) then out else out ++ [l]) []

/-- What was found to follow already, and from which reasons. -/
abbrev Found := Array (Record × List Name)

/-- What a reason is sought among: a case against the statement is built from what was asked so far, and of what it breaks the one that is
nearest to what is spoken of already is asked for next, until no case is found among the first few that are built. -/
def Book.askedOf (b : Book) (near : Array Record) (s : Statement) : BaseIO (Array Record) := do
  let links (s : Statement) := b.morphismsOf s.subject ++ b.morphismsOf s.says
  let mut asked : Array Record := #[]
  let mut seen := links s
  for _ in near do
    let built ← IO.mkRef 0
    let some d ← b.withoutM (built.modifyGet fun n => (8 ≤ n, n + 1)) asked none s 2 | break
    let e := d.numbered
    let broken := near.filter fun r => !asked.any (·.name == r.name) &&
      b.holdsIn (if b.numeric r.what.subject then d else e) r.what == some false
    let far (r : Record) := ((links r.what).filter (!seen.contains ·)).length
    let next := broken.foldl (init := none) fun (m : Option Record) r => match m with
      | some m => if far r < far m then some r else some m
      | none => some r
    let some r := next | break
    asked := asked.push r
    seen := seen ++ links r.what
  return asked

mutual
/-- May what is told of by `t` fall under `s`, as far as it is told? Each differentia of `s` has to have one of `t` along the same line that can be unified with it. -/
partial def Book.unifies (b : Book) (s t : Target) : Bool := match s, t with
  | .lit m, .lit n => m == n
  | .con .., .con .. | .con .., .word _ | .word _, .con .. | .word _, .word _ =>
    let ((g, ds), (h, es)) := (b.flat s, b.flat t)
    b.root g == b.root h && ds.all fun d => b.unifiesDif d es
  | _, _ => true
partial def Book.unifiesDif (b : Book) (d : Dif) (es : List Dif) : Bool := match d with
  -- What is told to be lacking, or only how much there is at most, is not seen from what is told.
  | .mk q r u t => q.bounds.1 == 0 || b.isGiven r || es.any fun (.mk q' r' u' t') => 0 < q'.bounds.1 && r == r' && u == u' && b.unifies t t'
end

/-- All that is told of somewhere in it. -/
partial def Target.within (t : Target) : List Target := match t with
  | .con _ ds => t :: ds.flatMap fun (.mk _ _ _ t) => t.within
  | .word _ => [t]
  | _ => []

/-- The laws that may be applied to what the statement speaks of, and to what these then tell of: one is, where its subject can be unified with what is told of. -/
def Book.applicable (b : Book) (laws : Array Record) (s : Statement) : Array Record := Id.run do
  let mut there := ((b.deep s.subject).within ++ (b.deep s.says).within).toArray
  let mut taken : Array Record := #[]
  let mut left := laws.filter fun r => r.what.all && !r.what.denied
  for _ in laws do
    let (now, later) := left.partition fun r => let subject := b.deep r.what.subject; there.any (b.unifies subject ·)
    if now.isEmpty then break
    taken := taken ++ now
    left := later
    for r in now do
      let (subject, ds) := (b.deep r.what.subject, (b.flat (b.deep r.what.says)).2)
      -- It is told of each that it is applied to, beside what is told of that one.
      there := there.map fun t => if b.unifies subject t then let (g, es) := b.flat t; .con g (es ++ ds.filter fun d => !es.any fun e => (Target.con g [d]).beq (.con g [e])) else t
      there := there ++ ds.flatMap fun (.mk _ _ _ t) => t.within
  return taken

/-- Does it say of a thing that there is another that goes to it? With such a law each thing brings others with it, and these theirs: a search grows with the power of how far it goes. -/
def Book.generative (b : Book) (r : Record) : Bool := (b.flat (b.deep r.what.says)).2.any fun (.mk q _ u t) => u && 0 < q.bounds.1 && !b.isWord t

/-- Is the statement what these say together, that there is nothing of each? -/
def saidTogether (s : Statement) (against : List Target) : CommandElabM Bool := do
  let b : Book := entries.getState (← getEnv)
  let x := mkIdent `x
  let none' ← against.toArray.mapM fun t => do `(∀ $x:ident, ¬ $(← fits t x))
  -- Both speak of the same, so it is put together without going into what the words mean, but for the genera above its own; only where that will not
  -- do are all written out.
  let whole ← s.term
  let all ← none'.foldrM (fun h g => `($h → $g)) whole
  let genera := (((b.above (match s.subject with | .con g _ => g | .word g => g | _ => .anonymous)).filter fun g => (b.form? g).isSome).map (mkCIdent ·)).toArray
  let plainly ← attempt (← `(set_option maxHeartbeats 20000 in example : $all := by intros; first | grind | (simp only [$[$genera:ident],*] at *; grind)))
  if plainly then return true
  follows #[] whole none'

/-- The few facts from which it follows, each needed for this proof: that there is nothing of the subject for which it does not hold is proved by a
tableau, and the kernel sees that the statement is what these proofs say together. It finds long ways from one fact to the next, which `follows` gives up. -/
def minimalUnsatCore (near : Array Record) (s : Statement) : CommandElabM (Option (Array Record)) := do
  let b : Book := entries.getState (← getEnv)
  if s.norm || !s.all || s.denied || (b.flat s.subject).1 != (b.flat s.says).1 then return none
  let against := (b.denying s.subject s.says).drop 1
  if against.isEmpty then return none
  let refuted (rs : Array Record) : CommandElabM (Option (Array Record)) := do
    let left ← IO.mkRef refutingAtMost.2
    let mut needed := #[]
    for t in against do
      let some core ← refutation left rs t | return none
      needed := needed ++ core
    return some (rs.filter fun r => needed.any (·.name == r.name))
  let some first ← refuted near | return none
  let mut keep := first
  for r in first do
    if keep.any (·.name == r.name) then if let some fewer ← refuted (keep.filter (·.name != r.name)) then keep := fewer
  return if ← saidTogether s against then some keep else none

/-- Is there one set of reasons for it, and which? What was found before is used where its own reasons are among those that are looked at. -/
def reasons (s : Statement) (found : Found) : CommandElabM Found := do
  let b : Book := entries.getState (← getEnv)
  let text ← match b.say s with | .ok t => pure t | .error m => throwError "[FAIL] code:{m}"
  let bearing ← bearing ((records.getState (← getEnv)).filter fun r => r.what.norm == s.norm && r.what.all) s
  let near ← if s.all && !s.denied then reachableFor bearing (b.against s) else pure bearing
  let links (s : Statement) := b.morphismsOf s.subject ++ b.morphismsOf s.says
  let less (ns : List Name) := near.filter fun r => !ns.contains r.name
  -- A case is told apart from one that the kernel has seen to be one.
  let notSo (d : PartialModel) : CommandElabM Unit := do
    let told := match ← countermodel bearing s d with
      | some (n, left) => s!"does_not_follow{certifiedIn n left}"
      | none => "not_seen_to_follow"
    throwError "[FAIL] why:\"{text}\" / code:{told} / case:[{", ".intercalate d.told}]"
  let refuse (tries : Nat) : CommandElabM Unit := do if let some d := b.without near none s tries then notSo d
  -- Each is looked at for itself, so they are built at the same time.
  let each (rs : Array Record) (tries : Nat := 40) : CommandElabM (Array (Record × PartialModel)) := do
    let looks ← rs.mapM fun r => return (r, ← meteredTask fun _ => b.without (rs.filter (·.name != r.name)) (some r) s tries)
    return looks.filterMap fun (r, d) => d.get.map (r, ·)
  let enough (rs : Array Record) (long : Bool := false) : CommandElabM Bool := do
    -- Where a case is found in which they hold and this does not, no proof is looked for: to find none takes far longer.
    if (b.without rs none s).isSome then return false
    let ns := rs.toList.map (·.name)
    let before := (found.filter (·.2.all ns.contains)).map (·.1.what)
    let rs := rs.map (·.what)
    -- What was found of the same concept is put together first, without going back to its reasons.
    let same := before.filter fun f => (b.flat f.subject).1 == (b.flat s.subject).1
    if rs.size == 1 then if ← joins rs s (asked := true) then return true
    if 1 < same.size then if ← joins same s then return true
    if !before.isEmpty then if ← joins (rs ++ before) s long then return true
    joins rs s long (asked := true)
  let tell (cases : Array (Record × PartialModel)) : CommandElabM Unit := for (r, d) in cases do
    logInfo m!"[INFO] without:{r.name.said} / case:[{", ".intercalate d.told}]"
  -- What the words alone say needs no reason, and no case is looked for: there is none, and to find that out takes far longer.
  if s.all then if ← joins #[] s (asked := true) (quick := true) then
    logInfo m!"[YES] why:\"{text}\" / reason:[]"
    return found.push ({ name := .anonymous, what := s }, [])
  -- Many sets of these are no reasons, and to fail in every way takes long, so only the quick way is gone with them.
  let quickly (rs : Array Record) : CommandElabM Bool := joins (rs.map (·.what)) s (asked := true) (quick := true)
  -- With fewer to hold, a case against it is soon found, and what has one is not worth a proof that fails.
  let follows (rs : Array Record) : CommandElabM Bool := do
    if (← meteredTask fun _ => b.without rs none s 2).get.isSome then return false
    quickly rs
  let fewest (own rs : Array Record) : CommandElabM (Array Record) := do
    let ours (r : Record) : Bool := own.any (·.name == r.name)
    let mut keep := rs
    -- Most are idle, so many are taken away at a time, half as many with each round: what is left is soon small, and quick to prove from.
    let mut step := (rs.size + 1) / 2
    while 0 < step do
      let left := keep.filter (!ours ·)
      for i in List.range ((left.size + step - 1) / step) do
        let gone := left.extract (i * step) ((i + 1) * step)
        let fewer := keep.filter fun r => !gone.any (·.name == r.name)
        if ← follows fewer then keep := fewer
      step := step / 2
    return keep
  -- Which of these it follows from, each needed: none of `own`, which have a case, is taken away.
  let among (own rs : Array Record) (known := false) (another : Record → CommandElabM Bool := fun r => quickly (less [r.name])) : CommandElabM (Option Found) := do
    unless ← (if known then pure true else follows rs) do return none
    let reason ← if known then pure rs else fewest own rs
    for r in reason do unless own.any (·.name == r.name) do
      if ← another r then
        throwError "[FAIL] why:\"{text}\" / code:more_than_one_reason / reasons:[{names reason}, {names (← fewest own (less [r.name]))}]"
    logInfo m!"[YES] why:\"{text}\" / reason:{names reason}"
    return some (found.push ({ name := .anonymous, what := s }, reason.toList.map (·.name)))
  -- What a tableau refutes is proved without trying one set after the other. The facts that had to be asked for to do away with the cases that came
  -- up are tried first: they are few, and the way a tableau goes grows with how many it is given.
  let asked ← b.askedOf near s
  if (b.without near none s 2).isNone then
    let core ← do
      let spoken := asked.foldl (fun l r => l ++ links r.what) (links s)
      -- Beside them stand those that speak of nothing but what these do, and what is told of a kind as such: how many of each there may be.
      let beside := near.filter fun r => asked.any (·.name == r.name) || (links r.what).all spoken.contains ||
        (b.flat r.what.subject).2.isEmpty && (links r.what).any spoken.contains
      let mut core := none
      let mut before := 0
      for some' in [near.filter fun r => asked.any (·.name == r.name), beside, near] do
        if core.isNone && before < some'.size then
          before := some'.size
          core ← minimalUnsatCore some' s
      pure core
    if let some own := core then
      -- Each that has a case without it is in every set of reasons; of the others `among` sees that there is no other set.
      let looks ← own.mapM fun r => return (r, ← meteredTask fun _ => [2, 12].findSome? fun tries => b.without (less [r.name]) (some r) s tries)
      let cases := looks.filterMap fun (r, d) => d.get.map (r, ·)
      -- What a tableau needs may be more than what is needed: where no case tells that one is, it is tried without it in another way.
      let sure := cases.map (·.1)
      let own ← if cases.size == own.size then pure own else if ← joins (sure.map (·.what)) s true (asked := true) then pure sure else fewest sure own
      if let some found ← among sure own (known := true) (another := fun r => return (← minimalUnsatCore (less [r.name]) s).isSome) then
        tell cases
        return found
  let byTurn := (b.flat s.subject).2.any fun (.mk _ r u t) => !u && b.numeric t && b.isWord t && !b.isNext r
  -- Each of those that have a case is in every set of reasons. So if it follows from those that are found so far, they are the one set, and
  -- there is no case for any other, nor against the sentence: what is still being looked for is dropped.
  -- What was found before is of use only where it speaks of the case at hand: otherwise the sentence is looked at as if it were the first.
  let ofUse := byTurn && !found.isEmpty && ((b.without #[] none s 2).any fun d =>
    let e := d.numbered
    found.any fun f => b.holdsIn (if b.numeric f.1.what.subject then d else e) f.1.what == some false)
  if ofUse then refuse 2 else
    -- All go on side by side, and rest while a proof is tried.
    -- A proof is tried as soon as there is a new case. Each reason that has one is needed, so only one set of them can do, whichever comes first:
    -- the answer is the same on a fast machine and on a slow one.
    let proving ← IO.mkRef false
    let starts := b.startsOf s
    let start (gone : Option Record) : BaseIO (IO.Ref Nat × Task (Option PartialModel)) := do
      let built ← IO.mkRef 0
      let stop : BaseIO Bool := do
        built.modify (· + 1)
        while (← proving.get) && !(← IO.checkCanceled) do IO.sleep 5
        IO.checkCanceled
      let look ← BaseIO.asTask (prio := .dedicated) <| metered do
        let rs := match gone with | some r => near.filter (·.name != r.name) | none => near
        for tries in [2, 12] do
          if let some d ← b.withoutM stop rs gone s tries starts then return some d
        return none
      return (built, look)
    let whole ← start none
    let mut looks ← asked.mapM fun r => do return (r, ← start (some r))
    let mut tried := 0
    let mut triedLong := false
    let mut open' := true
    while open' do
      -- What is waited for is a new case, the end of all that were begun, or, for the long proof, that each has built many.
      let mut many := false
      let mut waiting := true
      while waiting do
        let all := (looks.map (·.2)).push whole
        let found ← looks.filterM fun (_, _, l) => do if ← IO.hasFinished l then return l.get.isSome else return false
        many := !(← all.anyM fun (built, look) => return !(← IO.hasFinished look) && (← built.get) < 32)
        let ended := !(← looks.anyM fun (_, _, l) => return !(← IO.hasFinished l))
        waiting := !(tried < found.size || many && !triedLong && 5 < found.size ||
          ended && (looks.size < near.size || (← IO.hasFinished whole.2)))
        if ← IO.hasFinished whole.2 then if whole.2.get.isSome then waiting := false
        if waiting then IO.sleep 5
      let ended ← looks.filterM fun (_, _, l) => IO.hasFinished l
      let wholeEnded ← IO.hasFinished whole.2
      let drop : BaseIO Unit := do IO.cancel whole.2; looks.forM fun (_, _, l) => IO.cancel l
      if wholeEnded then if let some d := whole.2.get then
        drop
        notSo d
      let cases := near.filterMap fun r => (ended.find? (·.1.name == r.name)).bind fun (_, _, l) => l.get.map (r, ·)
      open' := ended.size < looks.size || !wholeEnded
      -- The long proof is tried once, when many were built.
      let long := !triedLong && 5 < cases.size && (many || !open')
      if tried < cases.size || long then
        tried := cases.size
        triedLong := triedLong || long
        let own := cases.map (·.1)
        proving.set true
        let done ← enough own long
        proving.set false
        if done then
          drop
          tell cases
          logInfo m!"[YES] why:\"{text}\" / reason:{names own}"
          return found.push ({ name := .anonymous, what := s }, own.toList.map (·.name))
      -- Those that were asked for are not enough: the others are looked at too.
      if ended.size == looks.size && looks.size < near.size then
        -- They may be enough though for one of them no case was found: to look for one for each of all takes far longer than to prove from these.
        -- Where a proof is lost among those that are idle, one of them is put to those that have a case at a time: a step for each.
        let own := cases.map (·.1)
        -- What is built keeps every limit, so for a law that is one no case is seen: those for what the sentence speaks of are put to them as well.
        let spoken := own.foldl (fun l r => l ++ links r.what) (links s)
        let caps (r : Record) := (b.flat r.what.says).2.any fun (.mk q m _ _) => q.bounds.2.isSome && spoken.contains m
        let idle := (asked ++ near.filter fun r => caps r && !asked.any (·.name == r.name)).filter fun r => !own.any (·.name == r.name)
        -- Where none has a case it may follow from none of them: that is asked before any is taken for a reason.
        let mut told ← if own.isEmpty then (do if ← enough own then among own own (known := true) else return none) else pure none
        -- One at a time goes first: where it is not the one, a case is soon found, and to fail with many at once takes far longer.
        for r in idle do if told.isNone then
          let rs := near.filter fun x => x.name == r.name || own.any (·.name == x.name)
          if ← enough rs then told ← among own rs (known := true)
        if told.isNone then told ← among own asked
        if told.isNone then told ← among own (near.filter fun r => asked.any (·.name == r.name) || caps r)
        if let some f := told then
          drop
          tell cases
          return f
        let rest := near.filter fun r => !looks.any (·.1.name == r.name)
        looks := looks ++ (← rest.mapM fun r => do return (r, ← start (some r)))
        open' := true
  refuse 40
  let cases ← each near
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
      let e := d.numbered
      let breaks (r : Record) := b.holdsIn (if b.numeric r.what.subject then d else e) r.what == some false
      if let some f := settled.reverse.find? fun f => breaks f.1 && !asked.any (·.1.name == f.1.name) then asked := asked.push f
      else if let some r := near.find? fun r => breaks r && !less.any (·.name == r.name) then again := r.name :: again
      else break
    if open' then return none
    if few && !asked.any (fun f => f.2.any fun n => !own.any (·.name == n)) then return none
    let stood := asked.toList.flatMap (·.2)
    let all := (near.filter fun r => !stood.contains r.name || again.contains r.name) ++ asked.map (·.1)
    let cases ← each all
    let own := cases.map (·.1)
    if ← joins (own.map (·.what)) s (asked := true) then
      for (r, d) in cases do logInfo m!"[INFO] without:{r.name.said} / case:[{", ".intercalate d.told}]"
      logInfo m!"[YES] why:\"{text}\" / reason:{names own}"
      let rests := own.toList.flatMap fun r => (asked.find? (·.1.name == r.name)).elim [r.name] (·.2)
      return some (found.push ({ name := .anonymous, what := s }, rests.eraseDups))
    return none
  -- Where a reason of theirs has no case of its own, those that have one are too few: the sentences come first.
  if ofUse then if let some f ← byFound true then return f
  tell cases
  if ← enough own then
    logInfo m!"[YES] why:\"{text}\" / reason:{names own}"
    return found.push ({ name := .anonymous, what := s }, own.toList.map (·.name))
  if let some f ← byFound false then return f
  -- All are taken, and what is idle is taken away one after the other: that is a step for each of them, where to look at each two is a step for each pair.
  if let some f ← among own near then return f
  -- Among all of them a proof may be lost, and for one that is needed no case may be found: each of the others is put to those that have one.
  let rest := near.filter fun r => !own.any (·.name == r.name)
  match ← rest.toList.filterM fun r => quickly (own.push r) with
  | [] => pure ()
  | [r] =>
    logInfo m!"[YES] why:\"{text}\" / reason:{names (own.push r)}"
    return found.push ({ name := .anonymous, what := s }, (own.push r).toList.map (·.name))
  | rs => throwError "[FAIL] why:\"{text}\" / code:more_than_one_reason / reasons:[{", ".intercalate (rs.map fun r => names (own.push r))}]"
  -- What was proved before can take the place of several of them.
  let withFound := own ++ settled.map (·.1)
  if ← quickly withFound then
    let reason ← fewest own withFound
    logInfo m!"[YES] why:\"{text}\" / reason:{names reason}"
    let rests := reason.toList.flatMap fun r => (settled.find? (·.1.name == r.name)).elim [r.name] (·.2)
    return found.push ({ name := .anonymous, what := s }, rests.eraseDups)
  -- Two of which one is enough: without both there is a case, without one of them there is none.
  let pairs := (rest.toList.zipIdx.flatMap fun (r, i) => (rest.toList.drop (i + 1)).map (r, ·)).filter fun (r, r') => (b.without (less [r.name, r'.name]) (some r) s).isSome
  let sets := (oneOfEach (pairs.map fun (r, r') => (r.name, r'.name))).map fun ns => own ++ (rest.filter fun r => ns.contains r.name)
  if pairs.isEmpty then logInfo m!"[OPEN] why:\"{text}\" / in_every_reason:{names own}"; return found
  let sure ← sets.filterM fun rs => enough rs
  let said := ", ".intercalate (sets.map names)
  if 2 ≤ sure.length then throwError "[FAIL] why:\"{text}\" / code:more_than_one_reason / reasons:[{", ".intercalate (sure.map names)}]"
  -- One is proved. That without it a case has not been found is no proof of the others.
  if let [rs] := sure then
    logInfo m!"[YES] why:\"{text}\" / reason:{names rs}"
    return found.push ({ name := .anonymous, what := s }, rs.toList.map (·.name))
  logInfo m!"[OPEN] why:\"{text}\" / one_of:[{said}]"
  return found

end Cscl
