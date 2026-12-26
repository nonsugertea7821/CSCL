import Meaning.Statement

/-! Takes a concept or a statement and gives one number for what it comes down to, whatever the order and the words it is written with. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

abbrev Colour := Std.HashMap Name UInt64

def together (l : List UInt64) : UInt64 := l.foldl mixHash 7
/-- The order and the repetition of what holds together do not count. -/
def anyOrder (l : List UInt64) : UInt64 := together ((l.toArray.qsort (· < ·)).toList.eraseDups)

mutual
/-- A concept with its words written out and its names replaced by colours. -/
partial def seenCon (b : Book) (c : Colour) (t : Target) (k : Colour := {}) : UInt64 :=
  if let .word n := t then if let some d := k[n]? then d else go else go
where
  go := let (g, ds) := flat t
        together [c.getD g 1, anyOrder ds]
  flat : Target → Name × List UInt64
  | .word n => match b.form? n with
    | some (g, ds) => let (r, es) := flat (.word g); (r, es ++ ds.flatMap (seenDif b c · k))
    | none => (n, [])
  | .con g ds => let (r, es) := flat (.word g); (r, es ++ ds.flatMap (seenDif b c · k))
  | _ => (.anonymous, [])
partial def seenDif (b : Book) (c : Colour) (d : Dif) (k : Colour := {}) : List UInt64 := match d with
  | .mk q r u t =>
    let t := match t with
      | .itself => 2
      | .outer k _ => together [8, hash k]
      | .lit n => together [3, hash n]
      | .said n a d s t => together [4, hash n, hash a, hash d, seenCon b c s k, seenCon b c t k]
      | t => together [5, seenCon b c t k]
    let one (q : Nat) := together [hash q, c.getD r 1, hash u, t]
    match q with
      | .no => [one 0] | .least n => [one (2 * n + 1)] | .most n => [one (2 * n + 2)]
      -- "exactly" is "at least" and "at most".
      | .just n => [one (2 * n + 1), one (2 * n + 2)]
end

mutual
/-- Is it said with morphisms only? Then what is written the same is the same content, and what is written otherwise is another. -/
partial def Book.plain (b : Book) (k : Colour) (t : Target) : Bool := match t with
  | .said _ _ _ x y => b.plain k x && b.plain k y
  | .word n => if k.contains n then true else match b.form? n with
    | some (g, ds) => b.plain k (.word g) && ds.all (b.plainDif k)
    | none => true
  | .con g ds => b.plain k (.word g) && ds.all (b.plainDif k)
  | _ => true
partial def Book.plainDif (b : Book) (k : Colour) : Dif → Bool
  | .mk _ r _ t => ((b.find? (·.name == r)).any (·.ends.isSome)) && b.plain k t
end

/-- What a form comes down to, whatever the order and the words it is written with. -/
def Book.digest (b : Book) (k : Colour) (g : Name) (ds : List Dif) : Option UInt64 :=
  if b.plain k (.con g ds) then some (seenCon b (b.foldl (fun c e => c.insert e.name (hash e.name)) {}) (.con g ds) k) else none

/-- What a law comes down to, like the form of a word: where that differs, the content is another. -/
def Statement.digest (s : Statement) (b : Book) (k : Colour) : Option UInt64 :=
  let form : Target → Bool | .word _ | .con .. => true | _ => false
  if s.all && !s.denied && !s.norm && form s.subject && form s.says && b.plain k s.subject && b.plain k s.says then
    let c := b.foldl (fun c e => c.insert e.name (hash e.name)) {}
    some (together [9, seenCon b c s.subject k, seenCon b c s.says k])
  else none

end Cscl
