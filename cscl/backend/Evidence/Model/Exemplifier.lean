import Evidence.Model.Viewer

/-! Makes small models from a law alone: one in which it is so of something, and for each condition it states one in which that condition, and no other,
is not so. A law that nothing can fall under, and one that nothing can break, have no such models: what is seen to agree with them agrees with nothing. -/

set_option autoImplicit false

open Lean

namespace Cscl

/-- How many ways to go on are kept at each step. -/
def waysKept : Nat := 12

abbrev Way := PartialModel → List PartialModel

def Way.all (ws : List Way) : Way := fun d => ws.foldl (fun ds w => (ds.flatMap w).take waysKept) [d]
def Way.any (ws : List Way) : Way := fun d => (ws.flatMap (· d)).take waysKept

def PartialModel.lineAt (d : PartialModel) (r : Name) (u : Bool) (i j : Nat) : PartialModel := if u then d.line r j i else d.line r i j

/-- The things such a line goes to, and whether each is one of those that are told of. -/
def Sight.ends' (b : Sight) (d : PartialModel) (r : Name) (u : Bool) (t : Target) (i : Nat) (out : List Nat) : List (Nat × Bool) :=
  let further := i :: out
  (d.at' i).toList.filterMap fun (r', u', j) => if r' != r || u' != u then none else some (j, match t with
    | .itself => j == i
    | .outer k _ => further[k]? == some j
    | .lit n => d.elements[j]? == some (.number n)
    | .said .. => false
    | t => b.counts d t j further == some true)

mutual
/-- The ways to have `i` be as `t` tells. -/
partial def Sight.become (b : Sight) (t : Target) (i : Nat) (out : List Nat) : Way := .all ((b.told t).map (b.hold · i out))
/-- The ways to have one more thing at the end of such a line. -/
partial def Sight.extend (b : Sight) (r : Name) (u : Bool) (t : Target) (i : Nat) (out : List Nat) : Way := fun d => match t with
  | .itself => [d.lineAt r u i i]
  | .outer k _ => match (i :: out)[k]? with | some j => [d.lineAt r u i j] | none => []
  | .lit n => let (d, j) := d.number n; [d.lineAt r u i j]
  | .said .. => []
  | t =>
    let others := (b.ends' d r u t i out).filterMap fun (j, is) => if is then none else some j
    let fresh : Way := fun d => let (d, j) := d.add (.thing (b.head t)); b.become t j (i :: out) (d.lineAt r u i j)
    -- One that is there already may come to be one of them.
    Way.any (fresh :: others.map fun j d => if d.elements[j]? == some (.thing (b.head t)) then b.become t j (i :: out) d else []) d
/-- The ways to have what the differentia tells of `i` be so. -/
partial def Sight.hold (b : Sight) (dif : Dif) (i : Nat) (out : List Nat) : Way := fun d =>
  let .mk q r u t := dif
  let hits := ((b.ends' d r u t i out).filter (·.2)).map (·.1)
  let more : Way := .all (List.replicate (q.bounds.1 - hits.length) (b.extend r u t i out))
  -- Those that are too many come to be none of them.
  let over := match q.bounds.2 with | some n => hits.length - n | none => 0
  let fewer : Way := .all ((hits.take over).map fun j => .any ((b.told t).map (b.deny · j (i :: out))))
  Way.all [fewer, more] d
/-- The ways to have it not be so: each way by which one part of it alone is not so stands by itself. -/
partial def Sight.deny (b : Sight) (dif : Dif) (i : Nat) (out : List Nat) : Way := .any (b.denials dif i out)
partial def Sight.denials (b : Sight) (dif : Dif) (i : Nat) (out : List Nat) : List Way :=
  let .mk q r u t := dif
  let least := q.bounds.1
  let short : Way := b.hold (.mk (.least (least - 1)) r u t) i out
  let under := if least == 0 then [] else short :: match t with
    | .word _ | .con .. =>
      let ds := b.told t
      -- One that is nearly as told: all but one thing that is told of it is so.
      ds.zipIdx.flatMap fun (e, k) =>
        let rest := (ds.zipIdx.filter (·.2 != k)).map (·.1)
        let near (j : Nat) : List Way := (b.denials e j (i :: out)).map fun w => .all [.all (rest.map (b.hold · j (i :: out))), w]
        (List.range (near 0).length).map fun n => .all [short, fun d =>
          let (d, j) := d.add (.thing (b.head t))
          ((near j)[n]?.getD fun _ => []) (d.lineAt r u i j)]
    | _ => []
  let over := match q.bounds.2 with | some n => [b.hold (.mk (.least (n + 1)) r u t) i out] | none => []
  under ++ over
end

/-- A model made from a law: whether the law is so in it of the first thing, and which of the conditions are not. -/
structure Example where
  holds : Bool
  model : PartialModel

/-- Which of the conditions a law states are not so of `i`. -/
def Sight.unmet (b : Sight) (d : PartialModel) (says : Target) (i : Nat) : List Nat :=
  (b.told says).zipIdx.filterMap fun (e, k) => if b.countsDif d e i [] false == some true then none else some k

/-- One in which the law is so, and for each way in which a condition of it is not so, one; where none was found, it is told of which condition. A
denied law has one condition: that what it denies is not so. Last, the conditions of which a part is so wherever the rest is: that part alone cannot be
broken. -/
def Sight.examples (b : Sight) (subject says : Target) (denied : Bool) : List Example × List (Option Nat) × List Nat := Id.run do
  let (d, i) := ({} : PartialModel).add (.thing (b.head subject))
  let under := b.become subject i []
  let is (d : PartialModel) (t : Target) := b.counts d t i [] == some true
  let fits (d : PartialModel) := is d subject && is d says != denied
  let breaks (d : PartialModel) := is d subject && is d says == denied
  let conditions := b.told says
  -- What the subject is told by already is no condition that the law states.
  let given := b.told subject
  let repeated (e : Dif) := given.any fun g => (Target.con .anonymous [g]).beq (.con .anonymous [e])
  let all := Way.all [under, .all (conditions.map (b.hold · i []))]
  let so' : Way := if denied then .any (under :: conditions.map fun e => .all [under, b.deny e i []]) else all
  let mut made := []
  let mut missing := []
  let mut implied := []
  match (so' d).find? fits with
  | some m => made := [{ holds := true, model := m }]
  | none => missing := [none]
  if denied then
    match (all d).find? breaks with
    | some m => made := { holds := false, model := m } :: made
    | none => missing := some 0 :: missing
  else
    for (e, k) in conditions.zipIdx do if !repeated e then
      let rest := (conditions.zipIdx.filter (·.2 != k)).map fun (e, _) => b.hold e i []
      let before := made.length
      let mut unbroken := 0
      for w in b.denials e i [] do
        let one (d : PartialModel) := breaks d && b.unmet d says i == [k]
        match (Way.any [.all [under, .all rest, w], .all [under, w, .all rest]] d).find? one with
        | some m => made := { holds := false, model := m } :: made
        | none => unbroken := unbroken + 1
      if made.length == before then missing := some k :: missing else if 0 < unbroken then implied := k :: implied
    -- One that only says again what its subject is.
    if missing.isEmpty && made.all (·.holds) then missing := [some 0]
  return (made.reverse, missing.reverse, implied.reverse)

end Cscl
