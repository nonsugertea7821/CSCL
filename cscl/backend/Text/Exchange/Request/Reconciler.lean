import Evidence.Model.Observer
import Evidence.Model.Joiner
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

mutual
/-- The morphisms that lead to something else than a sentence. -/
partial def Target.plainly : Target → List Name
  | .con _ ds => ds.flatMap Dif.plainly
  | _ => []
partial def Dif.plainly : Dif → List Name
  | .mk _ _ _ (.said ..) => []
  | .mk _ r _ t => r :: t.plainly
end

mutual
/-- In the place of each sentence that is spoken of, a morphism of its own to one thing: nothing is asked of a sentence here but which one it is.
`plain`: those morphisms of which more is asked, which are left as they are. -/
partial def Target.quoted (b : Book) (plain : List Name) : Target → StateM (Array (Name × Target)) Target
  | .con g ds => return .con g (← ds.mapM (Dif.quoted b plain))
  | t => return t
partial def Dif.quoted (b : Book) (plain : List Name) : Dif → StateM (Array (Name × Target)) Dif
  | .mk q r u t => do
    let .said .. := t | return .mk q r u (← t.quoted b plain)
    -- There are no two sentences that say the same, so what asks for two of them is not to be told in this way.
    if plain.contains r || 1 < q.bounds.1 then return .mk q r u t
    let t := b.whole t
    let known ← get
    let i := (known.findIdx? fun (r', t') => r == r' && t.beq t').getD known.size
    if i == known.size then set (known.push (r, t))
    return .mk q (r.num i) u (.word ((r.str "sentence").num i))
end

/-- The words and the statements with each sentence that is spoken of as one thing. -/
def Book.quoting (b : Book) (rs : Array Record) : Book × Array Record :=
  let forms := b.toList.flatMap fun e => (e.form.map fun (_, ds) => ds.flatMap Dif.plainly).getD []
  let plain := forms ++ rs.toList.flatMap fun r => r.what.subject.plainly ++ r.what.says.plainly
  let ((words, told), quotes) := (do
    let words ← b.mapM fun e => do match e.form with
      | some (g, ds) => return { e with form := some (g, ← ds.mapM (Dif.quoted b plain)) }
      | none => return e
    let told ← rs.mapM fun r => do
      return { r with what := { r.what with subject := ← r.what.subject.quoted b plain, says := ← r.what.says.quoted b plain } }
    return (words, told) : StateM (Array (Name × Target)) (Book × Array Record)).run #[]
  let new := quotes.zipIdx.flatMap fun ((r, _), i) => match (b.find? (·.name == r)).bind (·.ends) with
    | some (x, _) => let s := (r.str "sentence").num i; #[{ name := s }, { name := r.num i, ends := some (x, s) }]
    | none => #[]
  (words ++ new, told)

/-- `rs`: what each says, taken to be so. Those that cannot be so together, and those of which it is not seen that they can. -/
def reconcile (rs : Array Record) : CommandElabM (Array (Array Record) × Array Record) := do
  let whole : Book := entries.getState (← getEnv)
  -- Cases laid side by side are one case, in which each law holds that holds in all of them, and something is there that is there in one. So
  -- what is said to be there has to be there in its own case alone, beside the laws.
  let laws := rs.filter (·.what.all)
  let nears ← rs.mapM fun r => return (← bearing (laws.filter (·.name != r.name)) r.what).push r
  -- What goes round in a ring has no case that is built from one thing on; it may have a small one.
  let (b, told) := whole.quoting rs
  let small (near : Array Record) (r : Record) : Bool :=
    (FiniteModel.find b (near.map (·.what)) (fun w => do return [Constraint.or (← (w.things r.what.subject).mapM (w.fits r.what.subject))]) []).isSome
  let as (r : Record) := (told.find? (·.name == r.name)).getD r
  let looks := (rs.zip nears).map fun (r, near) => (r, Task.spawn fun _ =>
    let (r, near) := (as r, near.map as)
    if (b.modelFor near (b.seen r.what)).isSome || small near r then #[] else b.narrowed near r)
  let mut clashes : Array (Array Record) := #[]
  let mut open' : Array Record := #[]
  for (r, look) in looks do
    let mut few := look.get
    if few.isEmpty || clashes.any (·.any (·.name == r.name)) then continue
    let mut near := (as r, ((rs.zip nears).find? (·.1.name == r.name)).elim #[] (·.2.map as))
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
    | none => open' := open'.push r
  return (clashes, open')

end Cscl
