import Meaning.Concept.Unfolder
import Evidence.Trait.Digester

/-! Finds records that break a norm.

A word that speaks a certain sentence is a record: the text that stands here is the thing itself. The records are finitely many, and what they do
not say of themselves they lack. So they are a model, the least one in which all that is written holds, and a norm is held against it by looking,
without a search for a proof. Of things elsewhere, a push or a person, a norm says nothing here: they are not at hand, and a breach has to be
describable. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- From a thing by a morphism, `turned` or not, to `n` things of a sort. -/
structure Edge where
  hom : Name
  turned : Bool
  goal : Target
  count : Nat

structure Model where
  book : Book
  texts : Array Name

def Model.isText (m : Model) : Target → Bool
  | .word n => m.texts.contains n
  | _ => false

def sameSaid (b : Book) (s t : Target) : Bool :=
  let c : Colour := b.foldl (fun c e => c.insert e.name (hash e.name)) {}
  let look (t : Target) := seenDif b c (.mk .some `at false t)
  look s == look t

mutual
/-- Does the thing, as far as it is written, fall under the concept? -/
partial def Model.meets (m : Model) (x c : Target) (out : List Target := []) : Bool :=
  if m.isText c then Target.beq x c else
  let (g, ds) := m.book.flat c
  match x with
  | .said .. => ds.isEmpty
  | _ => (m.book.flat x).1 == g && ds.all (m.meetsDif x · out)
partial def Model.meetsDif (m : Model) (x : Target) (d : Dif) (out : List Target := []) : Bool := match d with
  | .mk q f u t =>
    let hits (e : Edge) : Bool := match t, e.goal with
      | .itself, y => Target.beq y .itself || Target.beq y x
      | .outer k _, y => ((x :: out)[k]?).any (Target.beq y)
      | _, .outer .. => false
      | .lit a, .lit b => a == b
      | .said .., .said .. => sameSaid m.book t e.goal
      | .lit _, _ | .said .., _ => false
      | _, .lit _ => m.book.numeric t && (m.book.flat t).2.isEmpty
      | _, .itself => m.meets x t (x :: out)
      | _, y => m.meets y t (x :: out)
    let n := ((m.edges x).filter fun e => e.hom == f && e.turned == u && hits e).foldl (· + ·.count) 0
    match q with
    | .no => n == 0
    | .least k => k ≤ n
    | .most k => n ≤ k
    | .just k => n == k
/-- What is written of the thing, and of a record also what the others write of it. What is said twice, once more closely,
counts once. -/
partial def Model.edges (m : Model) (x : Target) : List Edge :=
  let own := (m.book.flat x).2.filterMap fun (.mk q f u t) => match q with
    | .least n | .just n => some { hom := f, turned := u, goal := t, count := n }
    | _ => none
  let back := if m.isText x then m.texts.toList.flatMap fun w => (m.book.flat (.word w)).2.filterMap fun (.mk q f u t) => match q with
      | .least _ | .just _ => if Target.beq t x then some { hom := f, turned := !u, goal := .word w, count := 1 } else none
      | _ => none
    else []
  let closer (e d : Edge) : Bool := e.hom == d.hom && e.turned == d.turned && d.count ≤ e.count && match d.goal, e.goal with
    | .word _, .word _ | .word _, .con .. | .con .., .word _ | .con .., .con .. | .word _, .said .. | .con .., .said .. =>
      if m.isText d.goal then Target.beq d.goal e.goal else m.meets e.goal d.goal
    | a, b => Target.beq a b || (match a, b with | .said .., .said .. => sameSaid m.book a b | _, _ => false)
  let all := (own ++ back).zipIdx
  all.filterMap fun (d, i) => if all.any fun (e, j) => i != j && closer e d && (!closer d e || j < i) then none else some d
end

def written : CommandElabM Model := do
  let b : Book := entries.getState (← getEnv)
  return { book := b, texts := (b.filter (·.record.isSome)).map (·.name) }

/-- The records and norms that do not go together, each with a code. -/
def breaches : CommandElabM (Array (Name × String × Name)) := do
  let env ← getEnv
  let m ← written
  let b := m.book
  let mut out := #[]
  for r in records.getState env do
    unless r.what.norm && r.what.all do continue
    let (top, _) := b.flat r.what.subject
    for w in m.texts do
      let x := Target.word w
      unless m.meets x r.what.subject do continue
      if r.what.denied then
        if m.meets x r.what.says then out := out.push (w, "norm_broken", r.name)
        continue
      for d in (b.flat r.what.says).2 do
        let .mk q f u t := d
        if !m.meetsDif x d then
          out := out.push (w, (match q with | .no | .most _ => "norm_broken" | _ => "norm_not_met"), r.name)
        -- A record that has to be pointed at has to be one that is there.
        else if q != .no && (b.flat t).1 == top && !(m.edges x).any (fun e => e.hom == f && e.turned == u && m.isText e.goal) then
          out := out.push (w, "points_at_none", r.name)
  return out

end Cscl
