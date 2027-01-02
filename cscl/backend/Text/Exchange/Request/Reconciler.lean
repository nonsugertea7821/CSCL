import Evidence.Model.Observer
import Evidence.Model.Joiner
import Meaning.Concept.Quoter
import Evidence.Reason.Prover
import Text.Exchange.Request.Shower
import Text.Refusal.Clasher

/-! Takes what several records say and tells which of them cannot be so together. Records are only held to speak of what they say, so that
nothing they say is held against anything else when they are laid down; here it is all taken to be so at once. For each there has to be a case of
what it speaks of in which all the others hold too. Where none is found, the fewest are looked for of which it is proved that they leave no room. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- The fewest of these that leave no room for what one of them speaks of, if it is proved of all of them. -/
def Record.core (rs : Array Record) : CommandElabM (Option (Array Record)) := do
  if (← crowdedOut rs).isNone then return none
  let mut keep := rs
  for r in rs do
    let less := keep.filter (·.name != r.name)
    if 1 < less.size then if (← crowdedOut less).isSome then keep := less
  return some keep

/-- The fewest of these beside which no case of what `r` says is found. That none is found is no proof that there is none. -/
def Book.narrowed (b : Book) (near : Array Record) (r : Record) : Array Record := Id.run do
  let found (rs : Array Record) := (b.modelFor rs (b.seen r.what)).isSome
  let mut keep := #[r]
  if !found keep then return keep
  -- Halves first: most of them have no part in it.
  let rest := near.filter (·.name != r.name)
  let mut left := rest
  while true do
    -- The first so many with which it is found no more: the last of these has a part in it.
    if !found keep then return keep
    let mut (low, high) := (0, left.size)
    while low < high do
      let mid := (low + high) / 2
      if found (keep ++ left.extract 0 (mid + 1)) then low := mid + 1 else high := mid
    let some one := left[low]? | return keep
    keep := keep.push one
    left := left.extract 0 low
    if keep.size > 8 then return keep
  return keep

/-- The words and the statements with each sentence that is spoken of as one thing. -/
def Book.quoting (b : Book) (rs : Array Record) : Book × Array Record :=
  let forms := b.all.toList.flatMap fun e => (e.form.map fun (_, ds) => ds.foldr (Dif.plainly · ·) []).getD []
  let plain := NameSet.ofList (rs.foldr (fun r more => r.what.subject.plainly (r.what.says.plainly more)) forms)
  let ((words, told), quotes) := (do
    let words ← b.all.mapM fun e => do match e.form with
      | some (g, ds) => return { e with form := some (g, ← ds.mapM (Dif.quoted b plain)) }
      | none => return e
    let told ← rs.mapM fun r => do
      return { r with what := { r.what with subject := ← r.what.subject.quoted b plain, says := ← r.what.says.quoted b plain } }
    return (words, told) : StateM (Array (Name × Target)) (Array Entry × Array Record)).run #[]
  (words ++ b.quotes quotes, told)

/-- `rs`: what each says, taken to be so. Those that cannot be so together, and those of which it is not seen that they can. -/
def reconcile (rs : Array Record) : CommandElabM (Array (Array Record) × Array Record) := do
  let whole : Book := entries.getState (← getEnv)
  -- Cases laid side by side are one case, in which each law holds that holds in all of them, and something is there that is there in one. So
  -- what is said to be there has to be there in its own case alone, beside the laws.
  let laws := rs.filter (·.what.all)
  let nears ← rs.mapM fun r => return (← bearing (laws.filter (·.name != r.name)) r.what).push r
  -- What goes round in a ring has no case that is built from one thing on; it may have a small one.
  let (b, told) := whole.quoting rs
  let sight := b.sight
  -- Each is written out once, however many it stands beside: how many stand beside each other grows with the square of how many there are.
  let deep' (q : Record) : Statement := { q.what with subject := b.deep q.what.subject, says := b.deep q.what.says }
  let deeps : Std.HashMap Name Statement := told.foldl (fun m q => m.insert q.name (deep' q)) {}
  let deepened (rs : Array Record) : Array Statement := rs.map fun q => (deeps[q.name]?).getD (deep' q)
  let small (near : Array Record) (deep : Array Statement) (r : Record) : Option PartialModel := Id.run do
    -- Few laws bear on a small case. So it is built beside none but what `r` says, and of the others only those are taken in that fail in what was built.
    let mut few := near.filter (·.name == r.name)
    let mut in' := near.map (·.name == r.name)
    for _ in near do
      let some (w, a) := FiniteModel.solve b (few.map (·.what)) (fun w => do return [Constraint.or (← (w.things r.what.subject).mapM (w.fits r.what.subject))]) []
        | return none
      let d := w.case a r.what.subject
      let failing := (Array.range near.size).filter fun i => sight.holdsIn d deep[i]! != some true
      if failing.isEmpty then return some d
      -- What fails though it was taken in cannot be told apart this way.
      if failing.any (in'[·]!) then return none
      for i in failing do in' := in'.set! i true; few := few.push near[i]!
    return none
  let named : Std.HashMap Name Record := told.foldl (fun m q => m.insert q.name q) {}
  let as (r : Record) := (named[r.name]?).getD r
  -- Records that speak of the same things have the same laws beside them, so a case that was built for one often serves another. To look at one costs
  -- little beside building it. They are kept by what kind of thing they were built for.
  let mut built : Std.HashMap Name (Array PartialModel) := {}
  let mut looks : Array Record := #[]
  for (r, near) in rs.zip nears do
    let (r', near') := (as r, near.map as)
    let deep := deepened near'
    let subject := b.deep r'.what.subject
    let kind := (b.flat r'.what.subject).1
    let serves (d : PartialModel) : Bool :=
      sight.hasCase d subject && deep.all fun s => sight.holdsIn d s == some true
    if (built.getD kind #[]).any serves then continue
    -- A small case is looked for first: whether there is one is soon known, and where many laws bear on it none may be built from one thing on.
    match small near' deep r' with
    | some d => built := built.insert kind ((built.getD kind #[]).push d)
    -- One that is built is kept for the others as well.
    | none => match b.modelFor near' (b.seen r'.what) with
      | some d => built := built.insert kind ((built.getD kind #[]).push d)
      | none => looks := looks.push r
  let mut clashes : Array (Array Record) := #[]
  let mut open' : Array Record := #[]
  -- What kept others from having a case, that is not proved to leave no room.
  let mut held : Array (Array Record) := #[]
  for r in looks do
    if clashes.any (·.any (·.name == r.name)) then continue
    let mut near := (as r, ((rs.zip nears).find? (·.1.name == r.name)).elim #[] (·.2.map as))
    -- What clashes keeps many from having a case. It is told once: where one is found without it, nothing more is looked for, as to look for the
    -- fewest again for each of them would grow with how many they are.
    let told' := clashes.flatten.map (·.name)
    let less := near.2.filter fun q => q.name == r.name || !told'.contains q.name
    if less.size < near.2.size then
      if ((small less (deepened less) near.1).orElse fun _ => b.modelFor less (b.seen near.1.what)).isSome then
        -- It may go against one of them itself: that is another clash.
        for q in rs.filter fun q => told'.contains q.name do
          let two := #[as q, near.1]
          let apart := ((small two (deepened two) near.1).orElse fun _ => b.modelFor two (b.seen near.1.what)).isNone
          if apart then if (← crowdedOut #[q, r]).isSome then clashes := clashes.push (rs.filter fun x => x.name == q.name || x.name == r.name)
        continue
      near := (near.1, less)
    let mut few := match held.find? fun l => l.all (fun q => near.2.any (·.name == q.name)) && (b.modelFor (l.push near.1) (b.seen near.1.what)).isNone with
      | some l => #[near.1] ++ l
      | none => b.narrowed near.2 near.1
    -- What is seen to disagree by its differentiae is held against it first.
    let mut hit ← match rs.find? fun q => q.name != r.name && whole.disagree r.what q.what with
      | some q => Record.core (rs.filter fun x => x.name == q.name || x.name == r.name)
      | none => pure none
    for _ in List.range 4 do
      if hit.isSome || few.size < 2 then break
      -- What is proved is proved of what was said, and not of what stands for it here.
      let said := rs.filter fun q => few.any (·.name == q.name)
      -- What leaves room for none was found already: it is told once.
      hit := clashes.find? (·.all fun q => said.any (·.name == q.name))
      if hit.isSome then break
      hit ← Record.core said
      -- That no case was found with these may be for want of looking: without them others may be found of which it is proved.
      near := (near.1, near.2.filter fun q => q.name == r.name || !few.any (·.name == q.name))
      if hit.isNone then few := b.narrowed near.2 near.1
    match hit with
    | some core => unless clashes.any fun c => c.map (·.name) == core.map (·.name) do clashes := clashes.push core
    | none =>
      open' := open'.push r
      let others := few.filter (·.name != r.name)
      unless others.isEmpty do held := held.push others
  return (clashes, open')

end Cscl
