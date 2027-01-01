import Text.Exchange.Request.Explainer

/-! What is to follow from the laws of a domain for things in a row of any length: it is proved by well-founded induction along one of its morphisms.
That rows end is told by no law, so it stands in the theorem as what is supposed. -/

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

/-- By which facts there is nothing that falls under it, and along which morphism every row has to end for that; none, where it follows without. The kernel has looked at the proof. -/
def inducted (facts : Array Record) (t : Target) : CommandElabM (Option (Array Record × Option Name)) := do
  let b : Book := entries.getState (← getEnv)
  let left ← IO.mkRef refutingAtMost.2
  if let some core ← refutation left facts t then return some (core, none)
  let (cuts, within) := inductionLimits
  let x := mkIdent `x
  for r in b.endomorphisms (b.root (b.flat t).1) do
    let (g, ds) := match t with | .con g ds => (g, ds) | t => ((b.flat t).1, (b.flat t).2)
    let step := Target.con g (ds ++ [.mk .no r false (.con g ds)])
    let some core ← refutation left facts step cuts within | continue
    let along := mkCIdent r
    if ← attempt (← `(example : (∀ $x:ident, ¬ $(← fits step x)) → WellFounded (fun y x => $along x y) → ∀ $x:ident, ¬ $(← fits (.con g ds) x) :=
        fun last ended => none_of_none_last ended fun x h => Classical.byContradiction fun n => last x ⟨h, n⟩)) then return some (core, some r)
  return none

/-- Holds each norm of a domain against its laws: it is told from which it follows, and along what every row has to end for that; or that it is not seen to follow. `of`: what of a thing is
so told to be one only, by which the subject of the norm is told apart: where it is told of two things that one morphism leads to both, it is that one. -/
def settleNorms (facts norms : Array Record) : CommandElabM Unit := do
  let b : Book := entries.getState (← getEnv)
  for n in norms do
    let s := n.what
    let against := (b.denying s.subject s.says).drop 1
    let found ← if !s.all || s.denied || against.isEmpty then pure none else against.foldlM (init := some #[]) fun l t => match l with
      | none => pure none
      | some l => return (← inducted facts t).map (l.push ·)
    let found ← match found with
      | some l => pure (if ← saidTogether s against then some l else none)
      | none => pure none
    let by' := facts.filter fun f => (found.getD #[]).any (·.1.any (·.name == f.name))
    -- What the laws it follows from tell of just this is told of it as well.
    let of' := b.flat s.subject
    let apart := of'.2
    let wider := apart ++ (by'.toList.filter fun f => (Target.con (b.flat f.what.subject).1 (b.flat f.what.subject).2).beq (.con of'.1 of'.2)).flatMap fun f => (b.flat f.what.says).2
    let inner := wider.map fun (.mk _ r _ t) => (r, ((match t with | .con .. | .word _ => (b.flat t).2 | _ => []).map fun (e : Dif) => match e with | .mk _ r _ _ => r).eraseDups)
    let both := ((inner.flatMap (·.2)).filter fun r => 1 < ((inner.filter (·.2.contains r)).map (·.1)).eraseDups.length).eraseDups
    let of := s!"of:[{", ".intercalate ((if both.isEmpty then apart.map fun (.mk _ r _ _) => r else both).map (·.said)).eraseDups}]"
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
        logInfo m!"[OK] norm:{n.name.said} / {of} / proved_by:{names by'} / every_row_ends:[{", ".intercalate (along.map (·.said))}]"

end Cscl
