import Text.Exchange.Request.Explainer

/-! What is to follow from the laws of a domain for things in a row of any length: it is proved by well-founded induction along one of its morphisms.
It goes to where a row ends or, where each comes of the one before, to where it begins. That rows do is told by no law, so it stands in the theorem as what is supposed. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- If of each that falls under it there is one further on that does too, then none does where every row ends. -/
theorem none_of_none_last.{u} {A : Type u} {r : A → A → Prop} (ended : WellFounded fun y x => r x y) {p : A → Prop} (last : ∀ x, p x → ∃ y, r x y ∧ p y) (x : A) : ¬ p x :=
  ended.induction (C := fun x => ¬ p x) x fun x before h => let ⟨y, to, k⟩ := last x h; before y to k

/-- How many times what no law tells is taken to be so and not to be so, and how far from the thing. -/
def inductionLimits : Nat × Nat := (24, 5)

/-- The morphisms of a kind to itself. -/
def Book.endomorphisms (b : Book) (g : Name) : List Name :=
  ((b.all.filter fun e => match e.ends with | some (x, y) => x == g && y == g | none => false).map (·.name)).toList

/-- By which facts there is nothing that falls under it, and along which morphism every row has to end for that, or, with `true`, to begin; none, where it follows without. The kernel has looked at the proof. -/
def inducted (facts : Array Record) (t : Target) : CommandElabM (Option (Array Record × Option (Name × Bool))) := do
  let b : Book := entries.getState (← getEnv)
  let left ← IO.mkRef refutingAtMost.2
  if let some core ← refutation left facts t then return some (core, none)
  let (cuts, within) := inductionLimits
  let x := mkIdent `x
  -- It goes on only where a law, or what is asked, tells of a thing that there is one further on, or before it.
  let leads (r : Name) (back : Bool) := ((b.flat t).2 ++ facts.toList.flatMap fun f => if f.what.all && !f.what.denied then (b.flat f.what.says).2 else []).any fun (.mk q r' u _) =>
    r' == r && u == back && 0 < q.bounds.1
  let mut ways := ((b.endomorphisms (b.root (b.flat t).1)).flatMap fun r => [(r, false), (r, true)]).filter (fun (r, back) => leads r back) |>.flatMap fun (r, back) => [(r, back, false), (r, back, true)]
  for (most, k) in settlingRounds.zipIdx do
    -- It may follow without, where only what is not told is taken to be so and not to be so: that is soon seen, or not at all.
    if k == 0 then for fewest in [false, true] do
      left.set most
      if let some core ← refutation left facts t cuts within fewest then return some (core, none)
    for (r, back, fewest) in ways do
      let (g, ds) := match t with | .con g ds => (g, ds) | t => ((b.flat t).1, (b.flat t).2)
      let step := Target.con g (ds ++ [.mk .no r back (.con g ds)])
      left.set most
      let core ← refutation left facts step cuts within fewest
      -- Where something is left of it, to look at more would change nothing.
      if (← left.get) != 0 then ways := ways.filter (· != (r, back, fewest))
      let some core := core | continue
      let along := mkCIdent r
      let onward ← if back then `(fun x y => $along y x) else `(fun x y => $along x y)
      if ← attempt (← `(example : (∀ $x:ident, ¬ $(← fits step x)) → WellFounded (fun y x => ($onward : _ → _ → Prop) x y) → ∀ $x:ident, ¬ $(← fits (.con g ds) x) :=
          fun last ended => none_of_none_last (r := $onward) ended fun x h => Classical.byContradiction fun n => last x ⟨h, n⟩)) then return some (core, some (r, back))
  return none

/-- Is a thing of this kind spoken of anywhere in it? -/
partial def Book.mentions (b : Book) (kind : Name) (t : Target) : Bool := match t with
  | .con .. | .word _ => let (g, ds) := b.flat t; b.root g == kind || ds.any fun (.mk _ _ _ t) => b.mentions kind t
  | _ => false

/-- The morphisms by which it is told of a thing that they lead to what they lead to from another one that is related to it, each with those by which it is related. -/
def Book.agreeing (b : Book) (t : Target) : List (Name × List Name) := (b.flat t).2.filterMap fun (.mk q r u t) =>
  let inner (t : Target) : List Dif := match t with | .con .. | .word _ => (b.flat t).2 | _ => []
  let ties := (inner t).flatMap fun (.mk q' r' u' t') => if q' != .no && r' == r && u' != u then (inner t').filterMap fun (.mk _ k _ t) => match t with | .outer .. => some k | _ => none else []
  if q != .no && !ties.isEmpty then some (r, ties) else none

/-- Holds each norm of a domain against its laws: it is told from which it follows, and along what every row has to end for that; or that it is not seen to follow. `of`: what of a thing is
so told to be one only, by which the subject of the norm is told apart: where it is told of two things that one morphism leads to both, it is that one. Nothing is, where no other thing of the kind is spoken of: it is then told what one thing is, and not that two are alike.
Where it says that a morphism leads to the same from another thing, it is that morphism, unless one of the laws it follows from says just that: then it is supposed and not proved,
or it is told of some of the things only: then nothing is told of the others. -/
def settleNorms (facts norms : Array Record) : CommandElabM Unit := do
  let b : Book := entries.getState (← getEnv)
  -- What was seen to follow without any row that has to end is so wherever the laws are: what comes after it may rest on it, and then on the laws it rests on.
  let mut lemmas : Array (Record × Array Name) := #[]
  for n in norms do
    let s := n.what
    let known := facts ++ lemmas.map (·.1)
    let against := (b.denying s.subject s.says).drop 1
    -- Among the few that are asked for by the cases against it a proof is soon seen, where there is one without any row that has to end; then among those that may be applied
    -- to what it speaks of, without those that bring other things with each.
    let few ← if !s.all || s.denied || against.isEmpty then pure #[] else b.askedOf known { s with norm := false }
    let among (some' : Array Record) : CommandElabM (Option (Array (Array Record × Option (Name × Bool)))) := if some'.isEmpty then pure none else
      against.foldlM (init := some #[]) fun l t => match l with
        | none => pure none
        | some l => do
          let left ← IO.mkRef (settlingRounds.headD 0)
          return (← refutation left some' t inductionLimits.1 inductionLimits.2).map fun core => l.push (core, none)
    let mut soon ← among few
    if soon.isNone && !few.isEmpty then
      let more := (b.applicable known { s with norm := false }).filter (!b.generative ·)
      if more.size < known.size then soon ← among more
    let found ← if soon.isSome then pure soon else if !s.all || s.denied || against.isEmpty then pure none else against.foldlM (init := some #[]) fun l t => match l with
      | none => pure none
      | some l => return (← inducted known t).map (l.push ·)
    let found ← match found with
      | some l => pure (if ← saidTogether s against then some l else none)
      | none => pure none
    let used := lemmas.filter fun (f, _) => (found.getD #[]).any (·.1.any (·.name == f.name))
    let by' := facts.filter fun f => (found.getD #[]).any (·.1.any (·.name == f.name)) || used.any (·.2.contains f.name)
    -- What the laws it follows from tell of just this is told of it as well.
    let of' := b.flat s.subject
    let apart := of'.2
    let wider := apart ++ (by'.toList.filter fun f => (Target.con (b.flat f.what.subject).1 (b.flat f.what.subject).2).beq (.con of'.1 of'.2)).flatMap fun f => (b.flat f.what.says).2
    let inner := wider.map fun (.mk _ r _ t) => (r, ((match t with | .con .. | .word _ => (b.flat t).2 | _ => []).map fun (e : Dif) => match e with | .mk _ r _ _ => r).eraseDups)
    let both := ((inner.flatMap (·.2)).filter fun r => 1 < ((inner.filter (·.2.contains r)).map (·.1)).eraseDups.length).eraseDups
    let same (x y : Dif) := (Target.con .anonymous [x]).beq (.con .anonymous [y])
    let compares := ((b.flat s.says).2.filter fun d => !apart.any (same d)).any fun (.mk _ _ _ t) => b.mentions (b.root of'.1) t
    let agreeing := b.agreeing s.says
    let supposed := by'.toList.flatMap fun f => (b.agreeing f.what.says).map (·.1)
    -- All that is told of its subject is that there is another one, and that the morphism leads to something at all.
    let every (r : Name) (ties : List Name) := apart.all fun (.mk q r' _ t) => 0 < q.bounds.1 && (r' == r || ties.contains r') && match t with | .con .. | .word _ => (b.flat t).2.isEmpty | _ => false
    let of := s!"of:[{", ".intercalate ((if !agreeing.isEmpty then (agreeing.filter fun (r, ties) => !supposed.contains r && every r ties).map (·.1) else if !both.isEmpty then both else if compares then apart.map fun (.mk _ r _ _) => r else []).map (·.said)).eraseDups}]{if agreeing.isEmpty then "" else " / by:agreement"}"
    match found with
      | none =>
        -- That there is a case against it, as the kernel has seen, is told apart from that no proof was found.
        let told ← match (← meteredTask fun _ => b.without facts none s).get with
          | some d => match ← countermodel facts s d with
            | some (n, left) => pure s!"does_not_follow{certifiedIn n left} / case:[{", ".intercalate d.told}]"
            | none => pure "not_seen_to_follow"
          | none => pure "not_seen_to_follow"
        logError m!"[FAIL] norm:{n.name.said} / {of} / code:{told}"
      | some l =>
        let along := (l.toList.filterMap (·.2)).eraseDups
        let rows (back : Bool) := ", ".intercalate ((along.filter (·.2 == back)).map (·.1.said))
        let begins := if along.any (·.2) then s!" / every_row_begins:[{rows true}]" else ""
        if along.isEmpty then lemmas := lemmas.push ({ n with what := { s with norm := false } }, by'.map (·.name))
        let lemmas' := if used.isEmpty then "" else s!" / lemmas:{names (used.map (·.1))}"
        logInfo m!"[OK] norm:{n.name.said} / {of} / proved_by:{names by'}{lemmas'} / every_row_ends:[{rows false}]{begins}"

end Cscl
