import Meaning.Concept.Unfolder
import Evidence.Model

/-! Takes a model and tells of a thing in it whether it falls under a concept. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- What a model looks up of the words, laid out so that it is found at once: the forms, what is a number, what goes to the next one, and
the ends of the morphisms. -/
structure Sight where
  forms : Std.HashMap Name (Name × List Dif) := {}
  numbers : Std.HashSet Name := {}
  nexts : Std.HashSet Name := {}
  orders : Std.HashSet Name := {}
  ends : Std.HashMap Name (Name × Name) := {}
  /-- The lines of which the rules allow one at each thing, and those of which they allow one to what is of a kind. -/
  one : Std.HashSet (Name × Bool) := {}
  once : Array (Name × Bool × Target) := #[]
  /-- The rules that say how many lines there are at most, by the line, each with its place among all. -/
  limits : Std.HashMap (Name × Bool) (List (Nat × Target × List Dif)) := {}
  /-- Where a line leads to a thing that shares a third with the one it comes from, as both lie in one file: of what this is told, and by
  which morphism they share it. -/
  fellows : Std.HashMap (Name × Bool) (List (Target × Name)) := {}
  /-- What each rule looks at: morphisms, and kinds of things; numbers are under no name. -/
  views : Array (List Name) := #[]
  /-- How many lines away what it looks at can be, at most three: what is further is seen when all is looked at. -/
  reaches : Array Nat := #[]
  /-- The lines that a thing has to have for the rule to speak of it. -/
  needs : Array (List (Name × Bool)) := #[]
  /-- What each rule can ever have made: it is seen from the rule alone, once, not at every turn. -/
  making : Array (List Dif) := #[]
  /-- The strongly connected components of the rules: each rule by its place. -/
  components : Array (Array Nat) := #[]
  /-- The lines of which a rule asks that none goes to what is told of: it has to be seen when there is no other to come. -/
  spared : Std.HashSet (Name × Bool) := {}

def Book.sight (b : Book) : Sight := b.all.foldl (init := {}) fun s e =>
  let s := if e.form.isSome then { s with forms := s.forms.insert e.name (b.flat (.word e.name)) } else s
  let s := if e.number then { s with numbers := s.numbers.insert e.name } else s
  let s := if e.successor then { s with nexts := s.nexts.insert e.name } else s
  let s := if e.order then { s with orders := s.orders.insert e.name } else s
  match e.ends with | some x => { s with ends := s.ends.insert e.name x } | none => s

def Sight.flat (b : Sight) : Target → Name × List Dif
  | .word n => (b.forms[n]?).getD (n, [])
  | .con g ds => match b.forms[g]? with | some (r, es) => (r, es ++ ds) | none => (g, ds)
  | _ => (.anonymous, [])
/-- Of what kind a thing is that falls under it: the first of `flat`, without the rest. -/
@[inline] def Sight.head (b : Sight) : Target → Name
  | .word g | .con g _ => match b.forms[g]? with | some (r, _) => r | none => g
  | _ => .anonymous
/-- What it is told by: the second of `flat`. No pair is made for it, as this is asked of most things that are looked at. -/
@[inline] def Sight.told (b : Sight) : Target → List Dif
  | .word n => match b.forms[n]? with | some (_, ds) => ds | none => []
  | .con g ds => match b.forms[g]? with | some (_, es) => es ++ ds | none => ds
  | _ => []
def Sight.numeric (b : Sight) (t : Target) : Bool := b.numbers.contains (b.head t)

/-- Is nothing told of it but its kind? Seen without laying out what it is told by. -/
def Sight.isWord (b : Sight) (t : Target) : Bool :=
  let bare (g : Name) := match b.forms[g]? with | some (_, ds) => ds.isEmpty | none => true
  match t with | .word g => bare g | .con g ds => ds.isEmpty && bare g | _ => false
def Sight.isNext (b : Sight) (r : Name) : Bool := b.nexts.contains r
def Sight.isOrder (b : Sight) (r : Name) : Bool := b.orders.contains r
/-- Such a line is not built: it is seen from the numbers themselves. -/
def Sight.isGiven (b : Sight) (r : Name) : Bool := b.isNext r || b.isOrder r
/-- The number that a successor line at `n` goes to, or comes from. -/
def beside (n : Nat) (u : Bool) : Option Nat := if u then (if n == 0 then none else some (n - 1)) else some (n + 1)

def Quant.wantsSome : Quant → Bool
  | .least n | .just n => 0 < n | _ => false

mutual
/-- Does the thing `i` fall under it? `none`: it speaks of more than lines. `sure`: also if there are more lines than are built. -/
partial def Sight.counts (b : Sight) (d : PartialModel) (t : Target) (i : Nat) (out : List Nat) (sure : Bool := false) : Option Bool := do
  -- Most things are of another kind: that is seen before all that it is told by is laid out.
  let kind := match d.elements[i]? with | some (.thing r) => r == b.head t | some (.number _) => b.numeric (.word (b.head t)) | none => false
  if !kind then return false
  (b.told t).allM (b.countsDif d · i out sure)
partial def Sight.countsDif (b : Sight) (d : PartialModel) (dif : Dif) (i : Nat) (out : List Nat) (sure : Bool) : Option Bool := do
  let .mk q r u t := dif
  guard (b.ends.contains r)
  if b.isOrder r then
    let (some (.number n), .lit k) := (d.elements[i]?, t) | failure
    if sure && d.free.contains n then return false
    let hits := if (if u then k < n else n < k) then 1 else 0
    return q.bounds.1 ≤ hits && q.bounds.2.all (hits ≤ ·)
  -- Most of what is looked at has no such line at all: that is seen first.
  if q.wantsSome && !b.isNext r && !lineFrom (d.at' i) r u 0 then return false
  -- What it was told to lack it lacks, whatever is still to come.
  if sure && q == .no && !d.barring.isEmpty && d.barring.any (fun (k, e, _) => k == i && (Target.con .anonymous [e]).beq (.con .anonymous [dif])) then return true
  -- Of what a line goes to, where none is left to be built, it is seen which are not among them.
  let seen (_ : Unit) := (match t with | .lit _ => true | .word _ | .con .. => q == .no && !b.isWord t | _ => false) && d.isWhole i r u &&
    (d.at' i).all fun (r', u', j) => !(r' == r && u' == u) || b.fails d t j (i :: out)
  -- Or it is seen from the other end: those of which it is told are the ones a line from something spoken of already goes to, none more of them can
  -- come, and of each it is told all that it goes to, which this is not among.
  let without (x : Nat) := (d.isWhole x r !u || d.none'.contains (x, r, !u)) && !(d.at' x).contains (r, !u, i)
  let seenFrom (_ : Unit) := q == .no && !b.isWord t && match t with
    | .outer k _ => ((i :: out)[k]?).any without
    | .con .. => (b.told t).any fun (.mk q r2 u2 t2) => match t2 with
      | .outer (k + 1) _ => 0 < q.bounds.1 && !b.isGiven r2 && ((i :: out)[k]?).any fun o => d.isWhole o r2 !u2 &&
          (d.at' o).all fun (r', u', x) => !(r' == r2 && u' == !u2) || without x
      | _ => false
    | _ => false
  if sure && q.bounds.2.isSome && !(q == .no && d.none'.contains (i, r, u)) && !seen () && !seenFrom () then
    let some' ← (if q.bounds.1 == 0 then return false else b.countsDif d (.mk (.least q.bounds.1) r u t) i out sure)
    return some' && q.bounds.1 == 0
  let around ← if b.isNext r then do
      let some (.number n) := d.elements[i]? | failure
      match beside n u with
      | none => return q.bounds.1 == 0
      | some m => match d.whereIs m with
        | some j => pure #[(r, u, j)]
        -- The number beside it is not built: nothing but that it is a number is known of it.
        -- No line goes to it, so what has to have one is not it.
        | none => if b.isWord t then return q.bounds.1 ≤ 1 && q.bounds.2.all (1 ≤ ·) else if sure then return false else
          if (b.told t).any (fun (.mk q r _ _) => 0 < q.bounds.1 && !b.isGiven r) then return q.bounds.1 == 0 else failure
    else
      let all := d.at' i
      -- Where many lines meet, as at a number, what is told by the thing it is spoken of from is looked for from there.
      if all.size ≤ 12 then pure all else
      let told : List Dif := match t with | .word _ | .con .. => b.told t | _ => []
      let near := told.findSome? fun (.mk q r2 u2 t2) => match t2 with
        | .outer (k + 1) _ => if 0 < q.bounds.1 && !b.isGiven r2 then ((i :: out)[k]?).map (r2, u2, ·) else none
        | _ => none
      match near with
      | some (r2, u2, o) => pure ((d.at' o).filterMap fun (r', u', x) => if r' == r2 && u' == !u2 && (d.at' x).contains (r, !u, i) then some (r, u, x) else none)
      | none => pure all
  let mut hits := 0
  let further := i :: out
  for (r', u', j) in around do
    if r' == r && u' == u then
      let hit ← match t with
        | .itself => some (j == i)
        | .outer k _ => some (further[k]? == some j)
        | .lit n => some (d.elements[j]? == some (.number n))
        | .said .. => none
        | t => b.counts d t j further sure
      if hit then hits := hits + 1
  return q.bounds.1 ≤ hits && q.bounds.2.all (hits ≤ ·)
/-- Is it settled that `i` does not fall under it, whatever is still to come? -/
partial def Sight.fails (b : Sight) (d : PartialModel) (t : Target) (i : Nat) (out : List Nat) : Bool := match t with
  | .lit n => match d.elements[i]? with | some (.number m) => m != n && !d.free.contains m | _ => false
  | .word _ | .con .. =>
    let (g, ds) := b.flat t
    match d.elements[i]? with
    | some (.thing r) => r != g || ds.any (b.failsDif d · i out)
    | _ => false
  | _ => false
partial def Sight.failsDif (b : Sight) (d : PartialModel) (dif : Dif) (i : Nat) (out : List Nat) : Bool :=
  let .mk q r u t := dif
  if b.isGiven r then false else
  let ends := (d.at' i).filter fun (r', u', _) => r' == r && u' == u
  if q.bounds.1 == 1 then d.none'.contains (i, r, u) || (d.isWhole i r u && ends.all fun (_, _, j) => b.fails d t j (i :: out))
  else q == .no && ends.any fun (_, _, j) => b.counts d t j (i :: out) true == some true
end

/-- What it is for a differentia not to hold. -/
def Dif.denials : Dif → List Dif
  | .mk q r u t =>
    let more (n : Nat) := [Dif.mk (.least (n + 1)) r u t]
    let fewer (n : Nat) := if n ≤ 1 then [Dif.mk .no r u t] else [Dif.mk (.most (n - 1)) r u t]
    match q with
    | .no => more 0 | .most n => more n | .least n => fewer n | .just n => more n ++ fewer n

/-- The kind of which the rules allow one at the end of such a line, when what is looked for is of that kind. -/
def Sight.kindOf (b : Sight) (t : Target) (r : Name) (u : Bool) : Option Target :=
  if b.one.contains (r, u) then none else
  let has := b.told t
  let same (x y : Dif) := (Target.con (b.head t) [x]).beq (.con (b.head t) [y])
  (b.once.find? fun (r', u', k) => r == r' && u == u' && (b.told k).all fun x => has.any (same x)).map (·.2.2)

mutual
/-- Is there a way to `t` on which the rules allow one thing at each line? -/
partial def Sight.sure (b : Sight) (t : Target) : Bool := match t with
  | .word _ | .con .. => (b.told t).any (b.sureBy t)
  | .said .. => false
  | _ => true
partial def Sight.sureBy (b : Sight) (t : Target) : Dif → Bool
  | .mk q r u t' => 0 < q.bounds.1 && (b.isNext r || b.one.contains (r, !u) || (b.kindOf t r !u).isSome) && b.sure t'
end

/-- Is there one such thing at most in all? What it is told by is an exact number, or one of which there is one at most, to which one line at most goes. -/
partial def Sight.only (b : Sight) (t : Target) : Bool := match t with
  | .con .. | .word _ => (b.told t).any fun (.mk q r u t') => 0 < q.bounds.1 && !b.isGiven r && b.one.contains (r, !u) && (match t' with | .lit _ => true | .con .. | .word _ => !b.isWord t' && b.only t' | _ => false)
  | _ => false

/-- The things that can be `t`, found from what is known already by going along lines. -/
partial def Sight.solve (b : Sight) (t : Target) (out : List (Option Nat)) : StateM PartialModel (List Nat) := do
  match t with
  | .itself => return (out.head?.bind id).toList
  | .outer k _ => return ((out[k]?).bind id).toList
  | .lit n => let (d, j) := (← get).exactly n; set d; return [j]
  | .said .. => return []
  | t =>
    let has := b.told t
    -- What is told to go to one exact number is among what goes to it already. If that is none of it, nothing is, and what lies deeper is not looked at.
    let now ← get
    let barred := has.any fun (.mk q r u t') => match t' with
      | .lit n => 0 < q.bounds.1 && !b.isOrder r && !b.isNext r && !(match now.whereIs n with
        | some z => (now.at' z).any fun (r', u', y) => r' == r && u' == !u && b.counts now t y (out.map (·.getD now.elements.size)) true == some true
        | none => false)
      | _ => false
    if barred then return []
    -- Where a way is sure by the rules, only that is taken.
    let ways := if (← get).strict then (match has.filter (b.sureBy t) with | [] => has | l => l) else has
    for .mk q r u t' in ways do
      if q.bounds.1 == 0 || b.isOrder r then continue
      let zs ← b.solve t' (none :: out)
      let mut ys : List Nat := []
      for z in zs do
        if b.isNext r then
          if let some (.number n) := (← get).elements[z]? then
            if let some m := beside n (!u) then
              let (d, j) := (← get).number m
              set d; ys := j :: ys
        else ys := ((← get).at' z).foldr (fun (r', u', y) ys => if r' == r && u' == !u then y :: ys else ys) ys
      if ys.isEmpty then continue
      let d ← get
      let far := out.map (·.getD d.elements.size)
      let hit := (ys.filter fun y => b.counts d t y far true == some true).eraseDups
      if hit.isEmpty then continue
      if let some k := (if (← get).strict then b.kindOf t r !u else none) then
        unless d.kinds.any fun (r', u', k') => r == r' && u' == !u && k.beq k' do set { d with kinds := d.kinds.push (r, !u, k) }
        return hit
      unless b.isNext r || d.steps.contains (r, !u) do set { d with steps := d.steps.push (r, !u) }
      return hit
    return []

/-- Is there such a line at it already? Where each line is to have its own thing, a second one is not sent out from the same thing. -/
def PartialModel.taken (d : PartialModel) (i : Nat) (r : Name) (u : Bool) : Bool := (d.at' i).any fun (x, y, _) => x == r && y == u

mutual
/-- All that is looked at to see whether something is so. -/
partial def Sight.view (b : Sight) (t : Target) (more : List Name := []) : List Name := match t with
  | .word _ | .con .. => let (g, ds) := b.flat t; (if b.numeric (.word g) then .anonymous else g) :: ds.foldr (b.viewDif · ·) more
  | .lit _ => .anonymous :: more
  | .said _ _ _ x y => b.view x (b.view y more)
  | _ => more
partial def Sight.viewDif (b : Sight) (d : Dif) (more : List Name := []) : List Name := match d with
  | .mk _ r _ t => r :: (if b.isNext r then .anonymous :: b.view t more else b.view t more)
end

mutual
/-- The lines of which it is asked that none goes to what is told of, and those by which that is told: `within`, it is told what is not to be there. -/
partial def Sight.sparedIn (b : Sight) (t : Target) (within : Bool := false) (more : List (Name × Bool) := []) : List (Name × Bool) := match t with
  | .word _ | .con .. => (b.told t).foldr (b.sparedInDif · within ·) more
  | _ => more
partial def Sight.sparedInDif (b : Sight) (dif : Dif) (within : Bool) (more : List (Name × Bool) := []) : List (Name × Bool) :=
  let .mk q r u t := dif
  let here := q == .no && !b.isWord t
  let deeper := b.sparedIn t (within || here) more
  if !b.isGiven r && (here || (within && 0 < q.bounds.1)) then (r, u) :: deeper else deeper
end

end Cscl
