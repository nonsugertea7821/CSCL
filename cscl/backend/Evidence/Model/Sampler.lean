import Evidence.Model
import Evidence.Trait.Linker

/-! Takes statements and tries few things of each object, all ways there are. What is found is looked at once more by plain counting;
that nothing is found says nothing. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- That a morphism goes from one thing to another, by the number of the pair; or how many of some hold. -/
inductive Constraint where
  | link (v : Nat)
  | not (f : Constraint)
  | count (lo : Nat) (hi : Option Nat) (fs : List Constraint)
  deriving Inhabited

def Constraint.and (fs : List Constraint) : Constraint := .count fs.length none fs
def Constraint.or (fs : List Constraint) : Constraint := .count 1 none fs

/-- What is settled so far of each pair. -/
abbrev Assignment := Array (Option Bool)

partial def Constraint.known (a : Assignment) : Constraint → Option Bool
  | .link v => a[v]!
  | .not f => (f.known a).map (!·)
  | .count lo hi fs =>
    let (yes, open') := fs.foldl (fun (y, o) f => match f.known a with | some true => (y + 1, o) | none => (y, o + 1) | _ => (y, o)) (0, 0)
    if yes + open' < lo || hi.any (· < yes) then some false
    else if lo ≤ yes && hi.all (yes + open' ≤ ·) then some true else none

/-- Settle what has to be so for `f` to be `want`; `none` when it cannot be. -/
partial def Constraint.force (want : Bool) (a : Assignment) : Constraint → Option Assignment
  | .link v => match a[v]! with
    | none => some (a.set! v (some want))
    | some b => if b == want then some a else none
  | .not f => f.force (!want) a
  | f@(.count lo hi fs) => match f.known a with
    | some b => if b == want then some a else none
    | none =>
      let bounds := if want then some (lo, hi) else match lo, hi with
        | 0, some h => some (h + 1, none)
        | l + 1, none => some (0, some l)
        | _, _ => none
      match bounds with
      | none => some a
      | some (lo, hi) =>
        let left := fs.filter fun f => (f.known a).isNone
        let yes := (fs.filter fun f => f.known a == some true).length
        let all (w : Bool) := left.foldlM (fun a f => f.force w a) a
        if yes + left.length == lo then all true else if hi == some yes then all false else some a

/-- The pairs that `f` speaks of. -/
partial def Constraint.links (f : Constraint) (more : List Nat := []) : List Nat := match f with
  | .link v => v :: more
  | .not f => f.links more
  | .count _ _ fs => fs.foldr (fun f m => f.links m) more

/-- A pair that is still open and bears on `f`. -/
partial def Constraint.open? (a : Assignment) : Constraint → Option Nat
  | .link v => if a[v]!.isNone then some v else none
  | .not f => f.open? a
  | f@(.count _ _ fs) => if (f.known a).isSome then none else fs.findSome? (·.open? a)

partial def propagateAll (fs : List Constraint) (a : Assignment) : Option Assignment := do
  let b ← fs.foldlM (fun a f => f.force true a) a
  if b == a then return b else propagateAll fs b

/-- A way for all to hold, within so many tries. -/
partial def search (fs : List Constraint) (a : Assignment) : StateM Nat (Option Assignment) := do
  if (← get) == 0 then return none
  modify (· - 1)
  let some a := propagateAll fs a | return none
  -- What holds already holds whatever is settled after it: it is not looked at again.
  let fs := fs.filter (·.known a != some true)
  match fs.findSome? (·.open? a) with
  | none => return if fs.isEmpty then some a else none
  | some v =>
    if let some r ← search fs (a.set! v (some true)) then return some r
    search fs (a.set! v (some false))

/-- `size` things of each object, some numbers, and the pairs of each morphism. The numbers are those that are written, and as many
others as there are things: of a number that is not written, nothing is said but that it is another. -/
structure FiniteModel where
  book : Book
  size : Nat
  numbers : Array Nat := #[]
  homs : Array (Name × Name × Name)

def FiniteModel.wide (w : FiniteModel) : Nat := max w.size w.numbers.size
def FiniteModel.pair (w : FiniteModel) (h i j : Nat) : Nat := (h * w.wide + i) * w.wide + j
def FiniteModel.things (w : FiniteModel) (t : Target) : List Nat := List.range (if w.book.numeric t then w.numbers.size else w.size)

mutual
/-- That the `i`th thing falls under the concept. `none`: it speaks of sentences, which are not looked at here. -/
partial def FiniteModel.fits (w : FiniteModel) (t : Target) (i : Nat) (out : List Nat := []) : Option Constraint := do
  return .and (← (w.book.flat t).2.mapM (w.fitsDif (w.book.flat t).1 · i out))
partial def FiniteModel.fitsDif (w : FiniteModel) (own : Name) (d : Dif) (i : Nat) (out : List Nat) : Option Constraint := do
  let .mk q f turned t := d
  let h ← w.homs.findIdx? (·.1 == f)
  let line (j : Nat) := Constraint.link (if turned then w.pair h j i else w.pair h i j)
  let (lo, hi) := q.bounds
  match t with
  | .itself =>
    let (_, x, y) := w.homs[h]!
    guard ((w.book.flat (.word x)).1 == own && (w.book.flat (.word y)).1 == own)
    return .count lo hi [line i]
  | .outer k _ => return .count lo hi [line (← (i :: out)[k]?)]
  | .lit n => return .count lo hi [line (← w.numbers.findIdx? (· == n))]
  | .said .. => none
  | t => return .count lo hi (← (w.things t).mapM fun j => return .and [line j, ← w.fits t j (i :: out)])
end

/-- How much there would be to write out for a thing that falls under the concept: all ways there are, for each that is spoken of within another. -/
partial def FiniteModel.weight (w : FiniteModel) (t : Target) : Nat := match t with
  | .word _ | .con .. => (w.book.flat t).2.foldl (init := 1) fun n (.mk _ _ _ x) => n + (match x with | .word _ | .con .. => (w.things x).length * w.weight x | _ => 1)
  | _ => 1

def FiniteModel.says (w : FiniteModel) (s : Statement) : Option Constraint := do
  let each ← (w.things s.subject).mapM fun i => do
    let (a, b) := (← w.fits s.subject i, ← w.fits s.says i)
    let b := if s.denied then .not b else b
    return if s.all then Constraint.or [.not a, b] else .and [a, b]
  return if s.all then .and each else .or each

def sizeLimit : Nat := 4
def tryLimit : Nat := 400
def weightLimit : Nat := 100000

/-- The least number of things of each object with which the premises hold and `more` too, and which pairs there are. -/
def FiniteModel.solve (b : Book) (premises : Array Statement) (more : FiniteModel → Option (List Constraint)) (about : List Name) (told : List Target := []) : Option (FiniteModel × Assignment) := do
  let grow (hs : List Name) := (hs ++ hs.flatMap fun h => match (b.entry? h).bind (·.ends) with
    | some (x, y) => b.morphismsOf (.word x) ++ b.morphismsOf (.word y)
    | none => []).eraseDups
  let names := (List.range 5).foldl (fun hs _ => grow hs) (about ++ premises.toList.flatMap fun s => b.morphismsOf s.subject ++ b.morphismsOf s.says).eraseDups
  -- Among a few numbers each cannot have one that comes next, so nothing is looked for.
  guard (!names.any fun n => b.isNext n || b.isOrder n)
  let homs ← names.mapM fun h => do let (x, y) ← (← b.entry? h).ends; return (h, x, y)
  let written := (told ++ premises.toList.flatMap fun s => [s.subject, s.says]).flatMap b.numbersIn |>.eraseDups
  ((List.range sizeLimit).map (· + 1)).findSome? fun size => do
    let others := ((List.range (written.length + size)).filter (!written.contains ·)).take size
    let w : FiniteModel := { book := b, size, numbers := if homs.any fun (_, x, y) => b.numeric (.word x) || b.numeric (.word y) then (written ++ others).toArray else #[], homs := homs.toArray }
    -- Where it speaks of more things within one another than can be written out, nothing is looked for.
    guard (premises.all fun s => (w.things s.subject).length * (w.weight s.subject + w.weight s.says) ≤ weightLimit)
    -- What a morphism goes from and to may be a defined concept.
    let ends ← homs.zipIdx.flatMapM fun ((_, x, y), h) => (w.things (.word x)).flatMapM fun i => (w.things (.word y)).mapM fun j => do
      return Constraint.or [.not (.link (w.pair h i j)), .and [← w.fits (.word x) i, ← w.fits (.word y) j]]
    let all := (← more w) ++ (← premises.toList.mapM w.says) ++ ends
    let a ← ((search all (Array.replicate (homs.length * w.wide * w.wide) none)).run tryLimit).1
    -- What is left open does not matter; without it, all has to hold still.
    let a := a.map fun v => some (v.getD false)
    guard (all.all (·.known a == some true))
    -- No line that the case can do without.
    let bears : Array (List (Constraint × Nat)) := all.zipIdx.foldl (init := Array.replicate a.size []) fun m (f, k) =>
      f.links.foldl (fun m v => m.modify v fun l => if (l.head?.map (·.2)) == some k then l else (f, k) :: l) m
    let a := (List.range a.size).foldl (fun a v => if a[v]! == some true && bears[v]!.all (·.1.known (a.set! v (some false)) == some true) then a.set! v (some false) else a) a
    return (w, a)

/-- The pairs there, each by the place of its morphism, and what is at its ends. -/
def FiniteModel.pairs (w : FiniteModel) (a : Assignment) : List ((Name × Name × Name) × Nat × Nat) :=
  w.homs.toList.zipIdx.flatMap fun ((f, x, y), h) => (w.things (.word x)).flatMap fun i => (w.things (.word y)).filterMap fun j =>
    if a[w.pair h i j]! == some true then some ((f, x, y), i, j) else none

/-- The same, told. -/
def FiniteModel.find (b : Book) (premises : Array Statement) (more : FiniteModel → Option (List Constraint)) (about : List Name) (told : List Target := []) : Option (Nat × List String) := do
  let (w, a) ← FiniteModel.solve b premises more about told
  let thing (n : Name) (i : Nat) := if b.numeric (.word n) then toString w.numbers[i]! else s!"{(b.flat (.word n)).1.said}.{i + 1}"
  return (w.size, (w.pairs a).map fun ((f, x, y), i, j) => s!"{f.said}({thing x i}, {thing y j})")

/-- The case with only those things in it that a pair has at an end, or that are an `s`. -/
def FiniteModel.case (w : FiniteModel) (a : Assignment) (s : Target) : PartialModel := Id.run do
  let b := w.book
  let mut d : PartialModel := {}
  let mut there : List ((Name × Nat) × Nat) := []
  let at' (d : PartialModel) (there : List ((Name × Nat) × Nat)) (n : Target) (i : Nat) : PartialModel × List ((Name × Nat) × Nat) × Nat :=
    let of := (b.flat n).1
    match there.find? (·.1 == (of, i)) with
    | some (_, k) => (d, there, k)
    | none => let (d, k) := d.add (if b.numeric n then .number w.numbers[i]! else .thing of); (d, ((of, i), k) :: there, k)
  for i in w.things s do if (w.fits s i).any (·.known a == some true) then
    let (d', t, _) := at' d there s i
    d := d'; there := t
  for ((f, x, y), i, j) in w.pairs a do
    let (d', t, k) := at' d there (.word x) i
    let (d', t, l) := at' d' t (.word y) j
    d := d'.line f k l; there := t
  return d

end Cscl
