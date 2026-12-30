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
  let written (s : Statement) := s.subject.wordsIn (s.says.wordsIn [])
  let isLink (n : Name) := b.written n || (b.entry? n).any (·.ends.isSome)
  let under (n : Name) : List Name := if isLink n then [] else match b.form? n with | some (g, ds) => g :: ds.foldr Dif.wordsIn [] | none => []
  -- By what each word is used: the words whose forms name it, and the statements.
  let mut users : Std.HashMap Name (List Name) := {}
  let mut tellers : Std.HashMap Name (List Nat) := {}
  let mut met : Std.HashSet Name := {}
  let mut left : List Name := []
  for h : k in [0:rs.size] do
    for n in written rs[k].what do
      tellers := tellers.alter n fun l => some (k :: l.getD [])
      left := n :: left
  repeat
    let n :: rest := left | break
    left := rest
    if met.contains n then continue
    met := met.insert n
    for m in under n do
      users := users.alter m fun l => some (n :: l.getD [])
      left := m :: left
  -- Down from a statement to its morphisms, up from each of these to the statements: each word is gone through once each way.
  let mut hit := Array.replicate rs.size false
  let mut (down, up) := (({} : Std.HashSet Name), ({} : Std.HashSet Name))
  let mut ways : List (Name × Bool) := (written s).map (·, false)
  repeat
    let (n, rising) :: rest := ways | break
    ways := rest
    if rising then
      if up.contains n then continue
      up := up.insert n
      for m in users.getD n [] do ways := (m, true) :: ways
      for k in tellers.getD n [] do
        unless hit[k]! do
          hit := hit.set! k true
          for m in written rs[k]!.what do ways := (m, false) :: ways
    else
      if down.contains n then continue
      down := down.insert n
      if isLink n then ways := (n, true) :: ways
      for m in under n do ways := (m, false) :: ways
  return (rs.zip hit).filterMap fun (r, there) => if there then some r else none

/-- The morphisms that a statement itself speaks of, not those its words are made of. -/
def Statement.direct (s : Statement) : List Name :=
  let own (t : Target) := match t with | .con _ ds => ds.map fun (.mk _ r _ _) => r | _ => []
  own s.subject ++ own s.says

def Statement.homs (b : Book) (s : Statement) : List Name := b.morphismsOf s.subject ++ b.morphismsOf s.says

/-- Does a statement speak of nothing but what other domains brought in? Then it tells no meaning to a word of its own domain, but takes something
of the others for granted. So does one that says what one domain is in another, `between`, where what it says and its subject is not defined by is of the others alone:
a word of its own by which the subject is told does not hide it. -/
def Book.ofOthers (b : Book) (domain : Name) (between : Bool) (s : Statement) : Bool :=
  let others (ns : List Name) := ns.all fun n => n.isAnonymous || n.getPrefix != domain
  let same (x y : Dif) := (Target.con `x [x]).beq (.con `x [y])
  let ((g, ds), (h, es)) := (b.flat s.subject, b.flat s.says)
  others (g :: h :: (b.morphismsOf s.subject ++ b.morphismsOf s.says)) ||
    between && es.any fun e => !ds.any (same e) && others ((b.deepDif e).wordsIn [])

end Cscl
