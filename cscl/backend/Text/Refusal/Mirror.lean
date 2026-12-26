import Evidence.Trait.Digester
import Evidence.Reason.Category

/-! Finds words that nothing but their names tells apart.

What is declared outside is a category given by its objects, its morphisms with their ends, and the claims about them. If it can be carried onto
itself with some names moved, nothing but the names tells the moved ones apart. A defined word is short for what it is defined by, so giving more
definitions tells nothing apart. That an object is told by its morphisms, and by nothing else, is proved in `Evidence.Reason.Category`; that what is
done here finds every automorphism of it is not proved. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- One thing laid down: the names in it, and what it looks like when they are colours. -/
structure Laid where
  names : NameSet
  look : Colour → UInt64

partial def namesIn (b : Book) (t : Target) (s : NameSet) : NameSet :=
  let difs (ds : List Dif) (s : NameSet) := ds.foldl (fun s (.mk _ r _ t) => namesIn b t (s.insert r)) s
  match t with
  | .word n => match b.form? n with
    | some (g, ds) => namesIn b (.word g) (difs ds s)
    | none => s.insert n
  | .con g ds => namesIn b (.word g) (difs ds s)
  | .said _ _ _ x y => namesIn b x (namesIn b y s)
  | _ => s

/-- What is laid down: the ends of each morphism, and each claim. -/
def laidDown (b : Book) (ends : Array (Name × Name × Name)) (rs : Array Record) : Array Laid :=
  (ends.map fun (f, x, y) => {
    names := namesIn b (.word x) (namesIn b (.word y) (NameSet.empty.insert f))
    look := fun c => together [6, c.getD f 1, seenCon b c (.word x), seenCon b c (.word y)] }) ++
  rs.map fun r => {
    names := namesIn b r.what.subject (namesIn b r.what.says {})
    look := fun c => together [7, hash r.what.norm, hash r.what.all, hash r.what.denied, seenCon b c r.what.subject, seenCon b c r.what.says] }

def classes (ns : Array Name) (c : Colour) : Nat := (ns.foldl (fun (s : Std.HashSet UInt64) n => s.insert (c.getD n 1)) {}).size

/-- Colour each name by where it stands in what is laid down, until nothing more is told apart. -/
partial def settle (laid : Array Laid) (ns : Array Name) (c : Colour) : Colour :=
  let c' : Colour := ns.foldl (fun m n =>
    let own := c.getD n 1
    let marked := c.insert n (mixHash 11 own)
    let here := (laid.filter (·.names.contains n)).map (·.look marked)
    m.insert n (together (own :: (here.qsort (· < ·)).toList))) {}
  if classes ns c' > classes ns c then settle laid ns c' else c

/-- An automorphism that takes the colours `c` to the colours `d`, if there is one: each name with the one it is carried to. -/
partial def carries (laid : Array Laid) (ns : Array Name) (c d : Colour) : Option (Array (Name × Name)) :=
  let (c, d) := (settle laid ns c, settle laid ns d)
  let all (c : Colour) := (ns.map (c.getD · 1)).qsort (· < ·)
  let seen (c : Colour) := (laid.map (·.look c)).qsort (· < ·)
  if all c != all d || seen c != seen d then none else
  match ns.find? fun n => (ns.filter fun m => c.getD m 1 == c.getD n 1).size > 1 with
  | none => some (ns.filterMap fun n => (ns.find? fun m => d.getD m 1 == c.getD n 1).map (n, ·))
  | some n => (ns.filter fun m => d.getD m 1 == c.getD n 1).findSome? fun m =>
      carries laid ns (c.insert n (mixHash 13 (c.getD n 1))) (d.insert m (mixHash 13 (c.getD n 1)))

/-- An automorphism that moves some name: each name with the one it is carried to. -/
def automorphism : CommandElabM (Option (Array (Name × Name))) := do
  let env ← getEnv
  let ns := declared.getState env
  let ends := (entries.getState env).filterMap fun e => if ns.contains e.name then e.ends.map (e.name, ·) else none
  let b : Book := entries.getState env
  let laid := laidDown b ends (records.getState env)
  let c : Colour := ns.foldl (fun m n => m.insert n (if ends.any (·.1 == n) then 21 else 20)) {}
  let c := settle laid ns c
  for n in ns do
    for m in ns do
      if n != m && c.getD n 1 == c.getD m 1 then
        if let some p := carries laid ns (c.insert n 17) (c.insert m 17) then return some (p.filter fun (a, b) => a != b)
  return none

end Cscl
