import Meaning.Concept.Unfolder

/-! Takes concepts in which sentences are spoken of, and gives them with each such sentence as one thing, so that a model can be built. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

mutual
/-- The morphisms that lead to something else than a sentence, before those of `more`: put in front one by one, none is copied again at each depth. -/
partial def Target.plainly (t : Target) (more : List Name := []) : List Name := match t with
  | .con _ ds => ds.foldr (Dif.plainly · ·) more
  | _ => more
partial def Dif.plainly (d : Dif) (more : List Name := []) : List Name := match d with
  | .mk _ _ _ (.said ..) => more
  | .mk _ r _ t => r :: t.plainly more
end

mutual
/-- In the place of each sentence that is spoken of, a morphism of its own to one thing: nothing is asked of a sentence here but which one it is.
`plain`: those morphisms of which more is asked, which are left as they are. -/
partial def Target.quoted (b : Book) (plain : NameSet) : Target → StateM (Array (Name × Target)) Target
  | .con g ds => return .con g (← ds.mapM (Dif.quoted b plain))
  | t => return t
partial def Dif.quoted (b : Book) (plain : NameSet) : Dif → StateM (Array (Name × Target)) Dif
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

/-- The entries of what was put in the place of the sentences. -/
def Book.quotes (b : Book) (found : Array (Name × Target)) : Array Entry := found.zipIdx.flatMap fun ((r, _), i) => match (b.entry? r).bind (·.ends) with
  | some (x, _) => let s := (r.str "sentence").num i; #[{ name := s }, { name := r.num i, ends := some (x, s) }]
  | none => #[]

/-- These concepts written out, with each sentence in them as one thing, and the words they are told by then. A thing that is told by more than
one sentence is left as it is: two of them could say the same. -/
def Book.folded (b : Book) (ts : List Target) : Book × List Target :=
  let deep := ts.map b.deep
  let several := deep.any fun t => match t with
    | .con _ ds => 1 < (ds.filter fun (.mk _ _ _ t) => t matches .said ..).length
    | _ => false
  if several then (b, ts) else
  let (folded, found) := (deep.mapM (Target.quoted b (.ofList (deep.foldr (Target.plainly · ·) [])))).run #[]
  if found.isEmpty then (b, ts) else (b ++ b.quotes found, folded)

end Cscl
