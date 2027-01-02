import Evidence.Model.Denier
import Evidence.Model.Joiner
import Evidence.Reason.Solver

/-! Finds two words that are one concept by what is laid down.

By its definition a word is narrower than its genus. If what is laid down says that all of the genus is of the word, the two are one concept
with two names. This is not what an isomorphism is: a morphism that pairs the things of two objects one to one leaves them two objects, and what
it says can be true and worth saying. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- One of these words, and a word above it that is the same by what is laid down. -/
def sameAsAbove (ns : Array Name) : CommandElabM (Option (Name × Name × Array Record)) := do
  let env ← getEnv
  let b : Book := entries.getState env
  let facts := (records.getState env).filter fun r => !r.what.norm && r.what.all && !r.what.denied
  if facts.isEmpty then return none
  -- What is the same for every word is looked up once.
  let sight := b.sight
  let rules : Thunk (List (Target × List Dif)) := .mk fun _ => Book.rules facts b
  let heads : Std.HashMap Name Name := b.all.foldl (fun m e => match e.form with | some (g, _) => m.insertIfNew e.name g | none => m) {}
  -- Cases of all that is laid down that were built already, the largest first: in one of them there may be a thing that is the one and not the other.
  let before ← modelsFound.get
  let whole := facts.toList
  let (known, looked) := facts.foldl (init := ((#[], #[]) : Array PartialModel × Array Checked)) fun (l, looked) r => match before[toString r.name]? with
    | some (d, seen) => if l.any (fun e => e.elements.size == d.elements.size) then (l, looked) else
      let (looked, s) := Checked.of looked facts seen
      (if s.new.isEmpty then l.push d else l, looked)
    | none => (l, looked)
  let mut looked := looked
  let mut evaluated : Evaluated := {}
  let known := (known.qsort (·.elements.size > ·.elements.size)).extract 0 4
  for n in ns do
    let mut up := heads[n]?
    -- What is the word above and not this one is also what is above that: one case is enough for all of them.
    let mut found := known
    while up.isSome do
      let some m := up | break
      up := heads[m]?
      -- A case that was built before settles it, if what is laid down since holds in it too.
      let key := s!"{m} / {n}"
      if let some (d, seen) := (← modelsFound.get)[key]? then
        let (more, { new, all, .. }) := Checked.of looked facts seen
        looked := more
        let (more, held) := sight.holdOnce evaluated d new
        evaluated := more
        if held then
          unless new.isEmpty do modelsFound.modify (·.insert key (d, all))
          continue
      let apart (d : PartialModel) := sight.hasCase d (.word m) fun i => sight.counts d (.word n) i [] == some false
      if let some d := (found.find? apart).orElse fun _ => b.modelApart (.word m) (.word n) (sight.allHold · whole) rules.get then
        modelsFound.modify (·.insert key (d, whole))
        found := #[d] ++ found
        continue
      let s : Statement := { norm := false, all := true, denied := false, subject := .word m, says := .word n }
      -- What has a case against it is not proved, so a long look for one would change nothing.
      if (b.without facts none s 2).isSome then continue
      let near ← bearing facts s
      unless near.isEmpty do
        -- One alone can bear it out only if it is of the word above, or of what that is a species of: the others are not tried one by one.
        let t ← s.term
        let above := b.above m
        let one ← grounds (near.filter fun r => (genus? r.what.subject).any above.contains) t
        if let some g ← (if one.isSome then pure one else grounds near t (of' := some s)) then return some (n, m, g)
  return none

end Cscl
