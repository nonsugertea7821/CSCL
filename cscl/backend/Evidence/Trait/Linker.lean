import Meaning.Concept.Unfolder
import Meaning.Statement

/-! Takes a concept or a statement and gives the morphisms and the records it speaks with. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- A word that speaks a certain sentence is a record: the text that stands here is the thing itself. -/
def Book.written (b : Book) (n : Name) : Bool := ((b.entry? n).bind (·.record)).isSome

/-- The records that the word is not built on by its genus. -/
def Book.others (b : Book) (n : Name) : Array Name :=
  let own := b.above n
  b.all.filterMap fun e => if e.record.isSome && !own.contains e.name then some e.name else none

mutual
/-- The links a target speaks with, the words in it written out. -/
partial def Book.morphismsOf (b : Book) (t : Target) (more : List Name := []) : List Name := match t with
  | .word n => if b.written n then n :: more else match b.form? n with
    | some (g, ds) => b.morphismsOf (.word g) (ds.foldr (b.morphismsIn · ·) more)
    | none => more
  | .con g ds => b.morphismsOf (.word g) (ds.foldr (b.morphismsIn · ·) more)
  | .said _ _ _ s t => b.morphismsOf s (b.morphismsOf t more)
  | _ => more
partial def Book.morphismsIn (b : Book) (d : Dif) (more : List Name := []) : List Name := match d with
  | .mk _ r _ t => r :: b.morphismsOf t more
end

/-- The first genus above a word, and what the word is told apart by: its links and the sentences it speaks of. -/
partial def Book.root (b : Book) (n : Name) : Name := match b.form? n with
  | some (g, _) => b.root g
  | none => n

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

/-- The morphisms that a statement itself speaks of, not those its words are made of. -/
def Statement.direct (s : Statement) : List Name :=
  let own (t : Target) := match t with | .con _ ds => ds.map fun (.mk _ r _ _) => r | _ => []
  own s.subject ++ own s.says

def Statement.homs (b : Book) (s : Statement) : List Name := b.morphismsOf s.subject ++ b.morphismsOf s.says

/-- Does a statement speak of nothing but what other domains brought in? Then it tells no meaning to a word of its own domain, but takes something
of the others for granted. -/
def Book.ofOthers (b : Book) (domain : Name) (s : Statement) : Bool :=
  let brought := (b.flat s.subject).1 :: (b.flat s.says).1 :: (b.morphismsOf s.subject ++ b.morphismsOf s.says)
  brought.all fun n => n.isAnonymous || n.getPrefix != domain

end Cscl
