import Meaning.Concept

/-! Takes a concept and gives it with its words written out by what they stand for. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- What a record says, if no other record says it: then "the one that says so" is this one and none else. -/
def Book.brief? (b : Book) (n : Name) : Option (Name × List Dif) := do
  let (g, ds) ← (← b.entry? n).record
  let same (es : List Dif) := ds.length == es.length && (ds.zip es).all fun (d, e) => Dif.beq d e
  let alike := (b.sayings[Dif.digest ds]?).getD []
  if alike.any fun m => m != n && (((b.entry? m).bind (·.record)).map fun (_, es) => same es).getD false then none else some (g, ds)

mutual
/-- Words without a text are written out. In `brief`, a record that is pointed at is given by what it says, without its own
reasons: written out, it would bring in all that ever led to it. -/
partial def Book.openCon (b : Book) (g : Name) (ds : List Dif) (brief : Bool := false) : Name × List Dif :=
  let ds := ds.map fun | .mk q r u t => .mk q r u (b.openTarget t brief)
  if (b.numeral? g).isSome then (g, ds) else match b.text? g, b.form? g with
  | none, some (h, es) => let (h, es) := b.openCon h es brief; (h, es ++ ds)
  | _, _ => (g, ds)
partial def Book.openTarget (b : Book) (t : Target) (brief : Bool := false) : Target := match t with
  | .word n => if (b.numeral? n).isSome then .word n else match (if brief then b.brief? n else none), b.text? n, b.form? n with
    | some (h, es), none, _ => .con h es
    | _, none, some (h, es) => let (h, es) := b.openCon h es brief; .con h es
    | _, _, _ => .word n
  | .con g ds => let (g, ds) := b.openCon g ds brief; .con g ds
  | .itself => .itself
  | .outer k n => .outer k n
  | .lit n => .lit n
  | .said n a d s t =>
    let whole (t : Target) := match b.openTarget t brief with | .word n => Target.con n [] | t => t
    .said n a d (whole s) (whole t)
end

/-- A word and the genera above it. -/
partial def Book.above (b : Book) (n : Name) : List Name := n :: match b.form? n with
  | some (g, _) => b.above g
  | none => []

/-- A concept with the words it is defined by written out: its first genus, and all its differentiae. -/
partial def Book.flat (b : Book) : Target → Name × List Dif
  | .word n => match b.form? n with
    | some (g, ds) => let (r, es) := b.flat (.word g); (r, es ++ ds)
    | none => (n, [])
  | .con g ds => let (r, es) := b.flat (.word g); (r, es ++ ds)
  | _ => (.anonymous, [])

mutual
/-- With every word that has a form written out, also in a sentence that is spoken of. -/
partial def Book.whole (b : Book) : Target → Target
  | .word n => let (g, ds) := b.flat (.word n); if ds.isEmpty then .word g else .con g (ds.map b.wholeDif)
  | .con g ds => let (g, ds) := b.flat (.con g ds); .con g (ds.map b.wholeDif)
  | .said n a d s t => .said n a d (b.whole s) (b.whole t)
  | t => t
partial def Book.wholeDif (b : Book) : Dif → Dif
  | .mk q r u t => .mk q r u (b.whole t)
end

/-- Is it numbers that are of this concept? -/
def Book.numeric (b : Book) (t : Target) : Bool := (b.entry? ((b.flat t).1)).any (·.number)

/-- The numbers written in it. -/
partial def Book.numbersIn (b : Book) (t : Target) (more : List Nat := []) : List Nat := match t with
  | .lit n => n :: more
  | .said _ _ _ x y => b.numbersIn x (b.numbersIn y more)
  | t => (b.flat t).2.foldr (fun (.mk _ _ _ t) more => b.numbersIn t more) more

def Book.isWord (b : Book) (t : Target) : Bool := match t with | .word _ | .con .. => (b.flat t).2.isEmpty | _ => false
def Book.isNext (b : Book) (r : Name) : Bool := (b.entry? r).any (·.successor)
def Book.isOrder (b : Book) (r : Name) : Bool := (b.entry? r).any (·.order)
def Book.isGiven (b : Book) (r : Name) : Bool := (b.entry? r).any fun e => e.successor || e.order

mutual
/-- Every word that has a form is put in the place of what it stands for, all the way down. -/
partial def Book.deep (b : Book) : Target → Target
  | .word n => match b.flat (.word n) with | (g, []) => .word g | (g, ds) => .con g (ds.map b.deepDif)
  | .con g ds => let (g, ds) := b.flat (.con g ds); .con g (ds.map b.deepDif)
  | t => t
partial def Book.deepDif (b : Book) : Dif → Dif
  | .mk q r u t => .mk q r u (b.deep t)
end
mutual
/-- The words written in it, before `more`. -/
partial def Target.wordsIn (t : Target) (more : List Name) : List Name := match t with
  | .word n => n :: more
  | .con g ds => g :: ds.foldr Dif.wordsIn more
  | .said _ _ _ x y => x.wordsIn (y.wordsIn more)
  | _ => more
partial def Dif.wordsIn (d : Dif) (more : List Name) : List Name := match d with | .mk _ r _ t => r :: t.wordsIn more
end

/-- How many things and numbers it speaks of. -/
partial def Target.parts : Target → Nat
  | .con _ ds => ds.foldl (fun n (.mk _ _ _ t) => n + t.parts) 1
  | _ => 1

/-- What is told in several places of a line of which there is at most one is told of one thing. -/
partial def Target.joined (one : Name → Bool → Bool) : Target → Target
  | .con g ds =>
    -- "Exactly two numbers" and "3" and "4" of the same line: those are the two. What is left to say is that there are no more.
    let ds : List Dif := ds.map fun d => match d with
      | .mk (.just n) r u (.word w) =>
        let told := (ds.filterMap fun (d : Dif) => match d with | .mk .some r' u' (.lit m) => if r == r' && u == u' then some m else none | _ => none).eraseDups
        if 0 < n && n ≤ told.length then .mk (.most n) r u (.word w) else d
      | d => d
    -- "Some number" and "3" of the same line: that number is 3.
    let ds := ds.filter fun d => match d with
      | .mk .some r u (.word _) | .mk .some r u (.con _ []) => !(one r u && ds.any fun
        | .mk .some r' u' (.lit _) | .mk .some r' u' (.con _ (_ :: _)) => r == r' && u == u'
        | _ => false)
      | _ => true
    .con g (ds.foldl (init := []) fun l d => match d with
    | .mk .some r u (.con h es) =>
      let same : Dif → Bool := fun | .mk .some r' u' (.con h' _) => r == r' && u == u' && h == h' | _ => false
      let into : Dif → Dif := fun
        | .mk q r u (.con h es') => .mk q r u (Target.joined one (.con h (es' ++ es)))
        | d => d
      if one r u && l.any same then l.map fun d => if same d then into d else d
      else l ++ [.mk .some r u (Target.joined one (.con h es))]
    | d => l ++ [d])
  | t => t

/-- What is still looked up once all is put in: morphisms, numbers, and the forms at the ends of morphisms. -/
def Book.roots (b : Book) : Book :=
  let ends := b.all.flatMap fun e => match e.ends with | some (x, y) => #[x, y] | none => #[]
  b.filter fun e => e.ends.isSome || e.number || e.successor || e.order || (e.form.isSome && ends.contains e.name)

def Dif.speaks : Dif → Bool
  | .mk (.least _) _ _ (.said ..) | .mk (.just _) _ _ (.said ..) => true
  | _ => false

/-- What a record is spoken of by, for a form that speaks a certain sentence. -/
def Book.recordOf (b : Book) (g : Name) (ds : List Dif) : Option (Name × List Dif) :=
  let (_, es) := b.flat (.con g ds)
  match es.filter Dif.speaks with
  | [] => none
  | es => some ((b.openCon g []).1, (b.openCon g es).2.filter Dif.speaks)

mutual
/-- Is all that is `x` also `c`, by what the two are defined by? -/
partial def Book.under (b : Book) (x c : Target) : Bool :=
  let ((g, ds), (h, es)) := (b.flat x, b.flat c)
  match x, c with
  | .said .., .said .. => Target.beq (b.openTarget x) (b.openTarget c)
  | .said .., _ | _, .said .. => false
  | .itself, .itself => true
  | .outer a _, .outer b _ => a == b
  | .lit m, .lit n => m == n
  | .lit _, .word _ | .lit _, .con .. => b.numeric c && es.isEmpty
  | .itself, _ | _, .itself | .lit _, _ | _, .lit _ | .outer .., _ | _, .outer .. => false
  | _, _ => g == h && es.all fun (.mk q f u t) =>
    let (lo, hi) := q.bounds
    let some' (p : Nat × Option Nat → Target → Bool) := ds.any fun (.mk q' f' u' t') => f == f' && u == u' && p q'.bounds t'
    (lo == 0 || some' fun (l, _) t' => lo ≤ l && b.under t' t) &&
    (hi.all fun n => some' fun (_, m) t' => m.any (· ≤ n) && b.under t t')
end

def genus? : Target → Option Name
  | .word n => some n
  | .con g _ => some g
  | _ => none

def root (t : Target) : CommandElabM Name := do
  let some g := genus? t | throwError "[FAIL] code:not_a_concept"
  let b : Book := entries.getState (← getEnv)
  return (b.above g).getLast!

/-- What words of other domains promise by telling of nothing but what there is none of, and `w`, which is of the same genus, does not tell.
One that tells no more than the others together is left out. -/
def Book.unpromised (b : Book) (w : Name) : List Name :=
  let (genus, own) := b.flat (.word w)
  let own := own.map b.deepDif
  let among (ds : List Dif) (d : Dif) := ds.any d.beq
  let missing := b.all.toList.filterMap fun e => do
    guard (e.form.isSome && e.name.getPrefix != w.getPrefix)
    let (g, ds) := b.flat (.word e.name)
    guard (g == genus && !ds.isEmpty && ds.all fun (.mk q ..) => q == .no)
    let ds := ds.map b.deepDif
    guard (!ds.all (among own))
    return (e.name, ds)
  (missing.filter fun (n, ds) =>
    let parts := (missing.filter fun (m, es) => m != n && es.length < ds.length && es.all (among ds)).flatMap (·.2)
    !(ds.filter (!among own ·)).all (among parts)).map (·.1)

end Cscl
