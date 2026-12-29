import Text.Teller

/-! Takes a text and gives all concepts it can be. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

def after? (p : String) (cs : List Char) : Option (List Char) :=
  if !p.isEmpty && p.toList.isPrefixOf cs then some (cs.drop p.length) else none

/-- What is left after a word, if the word ends there. -/
def Book.eat (b : Book) (p : String) (cs : List Char) : Option (List Char) := do
  let r ← after? p cs
  if b.gap.isEmpty || r.isEmpty then return r else after? b.gap r
/-- The same for a word that the language may not have. -/
def Book.eat? (b : Book) (m : String) (cs : List Char) : Option (List Char) :=
  if (b.mark? m).isEmpty then some cs else b.eat (b.mark? m) cs

/-- What joins a noun to what is said of it. Written freely, it can be the word that also points. -/
def Book.link (b : Book) (cs : List Char) (free : Bool) : List (List Char) :=
  if (b.mark? "which").isEmpty then [cs] else (b.eat (b.mark "which") cs).toList ++ if free then (b.eat (b.mark "that") cs).toList else []

mutual
/-- Which of the things around it "that ..." is: the nearest of that kind outside. In a text it comes before the noun it depends on. -/
partial def Book.place (b : Book) (out : List Name) : Target → Target
  | .con g ds => .con g (ds.map (b.placeDif (g :: out)))
  | .outer _ n => .outer (((out.drop 1).findIdx? fun g => (b.above g).contains n).map (· + 1) |>.getD 0) n
  | t => t
partial def Book.placeDif (b : Book) (out : List Name) : Dif → Dif
  | .mk q r u (.lit n) =>
    -- A number that is said of what is no number is the numeral for it.
    let home := (((b.entry? r).bind (·.ends)).map fun (x, y) => (if u then x else y).getPrefix).getD .anonymous
    .mk q r u (if (b.numeral? (home ++ .mkSimple (toString n))).isSome then .word (home ++ .mkSimple (toString n)) else .lit n)
  | .mk q r u t => .mk q r u (b.place out t)
end

/-- Where "that ..." can be more than one of the things around it: what was said, and what it can be. -/
partial def Book.vague (b : Book) (t : Target) (out : List Name := []) : List (Name × List Name) := match t with
  | .con g ds => ds.flatMap fun (.mk _ _ _ t) => match t with
    | .outer _ n =>
      let l := out.filter fun h => (b.above h).contains n
      if 1 < l.length then [(n, l)] else []
    | t => b.vague t (g :: out)
  | .said _ _ _ s t => b.vague s ++ b.vague (match s, t with
      | .con h _, .con _ ds | .word h, .con _ ds => .con h ds
      | _, t => t)
  | _ => []

/-- How many a text can begin with. -/
def Book.quants (b : Book) (cs : List Char) : List (Quant × List Char) :=
  let numbered := [(Quant.least, "least"), (Quant.most, "most"), (Quant.just, "just")].filterMap fun (q, m) => do
    let q := q (String.ofList ((← b.eat (b.mark m) cs).takeWhile Char.isDigit)).toNat!
    return (q, ← b.eat (b.join [b.mark m, match q with | .least n | .most n | .just n => b.number n | .no => ""]) cs)
  [Quant.no, Quant.some].filterMap (fun q => (b.eat (b.quant q) cs).map (q, ·)) ++ numbered

/-- `free`: the text need not be one that would be written here. A concept may stand without its brackets, so that one text can be
read in several ways. -/
structure Reading where
  free : Bool := false
  /-- Verbs as they are after "must". -/
  bare : Bool := false

/-- The denial of one differentia, where it is one again. -/
def Dif.deny : Dif → Option Dif
  | .mk .no r u t => some (.mk .some r u t)
  | .mk (.least 0) _ _ _ => none
  | .mk (.least 1) r u t => some (.mk .no r u t)
  | .mk (.least n) r u t => some (.mk (.most (n - 1)) r u t)
  | .mk (.most n) r u t => some (.mk (.least (n + 1)) r u t)
  | .mk (.just 0) r u t => some (.mk .some r u t)
  | .mk (.just _) _ _ _ => none

/-- The names pointed at that nothing around stands for. -/
partial def Target.loose : Target → List Name
  | .con _ ds => ds.flatMap fun (Dif.mk _ _ _ t) => t.loose
  | .outer 0 n => [n]
  | _ => []

/-- Is one thing told twice of what stands at the other end of the same line? Then the second was most likely meant of another thing:
such a reading gives way to one in which this is not so. -/
partial def Target.twice : Target → Bool
  | .con _ ds =>
    let told := ds.filterMap fun (Dif.mk q r u t) => if q == .some then (match t with | .con .. | .word _ => some (r, u) | _ => none) else none
    told.eraseDups.length < told.length || ds.any fun (Dif.mk _ _ _ t) => t.twice
  | .said _ _ _ s t => s.twice || t.twice
  | _ => false
/-- Does it tell two numbers of a line of which there is at most one? -/
partial def Target.twoNumbers (one : Name → Bool → Bool) : Target → Bool
  | .con _ ds =>
    let told := ds.filterMap fun (Dif.mk q r u t) => match q, t with | .least 1, .lit n => if one r u then some (r, u, n) else none | _, _ => none
    let told := told.eraseDups
    (told.map fun (r, u, _) => (r, u)).eraseDups.length < told.length || ds.any fun (Dif.mk _ _ _ t) => t.twoNumbers one
  | .said _ _ _ s t => s.twoNumbers one || t.twoNumbers one
  | _ => false
/-- Of several readings, those in which nothing is told twice, if there are any. -/
def onceTold {α : Type} (f : α → Target) (l : List α) : List α := match l.filter fun x => !(f x).twice with | [] => l | l => l

/-- What the subject is called in what is said of it: no more than what it is, or, where "that locked state" points back at it, that. -/
def Book.spokenOf (b : Book) (g : Name) (es : List Dif) : Name :=
  let l := (b.above g).reverse
  (l.find? fun h => (b.place [] (.con h es)).loose.isEmpty).getD (l.headD g)

/-- "Every state that stands at a byte ... what that byte takes": the byte is spoken of on both sides. Then it is the byte that is
spoken of: at none such stands a state of which it does not hold. -/
def Book.lift (b : Book) (n d : Bool) (g : Name) (ds es : List Dif) : List Target :=
  (List.range ds.length).flatMap fun i => match ds[i]? with
    | some (Dif.mk (.least 1) r u t) =>
      match (match t with | .con y ys => some (y, ys) | .word y => some (y, []) | _ => none : Option (Name × List Dif)) with
      | none => []
      | some (y, ys) =>
      let rest := ds.eraseIdx i
      match es.mapM (fun e : Dif => if d then some e else e.deny) with
      | some es =>
        let says := es.map fun e => Dif.mk .no r (!u) (.con g (rest ++ [e]))
        let says := if d then [Dif.mk .no r (!u) (.con g (rest ++ es))] else says
        [.said n true false (b.place [] (.con y ys)) (b.place [] (.con ((b.above y).getLast?.getD y) says))]
      | none => []
    | _ => []

mutual
/-- All concepts a text can begin with, each with the rest of the text. -/
partial def Book.readCon (b : Book) (cs : List Char) (ds : List Dif) (w : Reading := {}) : List ((Name × List Dif) × List Char) :=
  if b.nounFirst then (b.nouns cs).flatMap fun (n, r) =>
    let which := if !w.free then [] else (b.link r true).flatMap fun r => (b.eat (b.mark "is") r).toList.flatMap fun r =>
      (b.kinds r).filterMap (fun (k, r) => if (b.above k).contains n then some ((k, ([] : List Dif)), r) else none) ++
      -- "That is not locked": of the genus, and not what sets it apart.
      ((b.eat (b.mark "not") r).toList.flatMap b.kinds).filterMap fun (k, r) => match b.form? k with
        | some (g, [d]) => if g == n then d.deny.map fun d => ((n, [d]), r) else none
        | _ => none
    ((n, []), r) :: which ++ ((b.link r w.free).flatMap (b.readDifs · w)).map fun (ds, r) => ((n, ds), r)
  else (b.nouns cs).map (fun (n, r) => ((n, ds), r)) ++ (b.readDif cs w).flatMap fun (d, r) => b.readCon r (ds ++ [d]) w
/-- Differentiae one after the other, joined by "and". -/
partial def Book.readDifs (b : Book) (cs : List Char) (w : Reading) : List (List Dif × List Char) :=
  ((b.readDif cs w).map (fun x => ([x.1], x.2)) ++ b.readOnly cs w).flatMap fun (ds, r) =>
    let next := (b.eat? "and" r).toList.flatMap fun r => b.link r w.free ++ if w.free && b.nounFirst then [r] else []
    (ds, r) :: next.flatMap fun r => (b.readDifs r w).map fun (es, r) => (ds ++ es, r)
/-- "Moves only to one that ...": to none of which it does not hold. The word stands inside the verb, or after it. -/
partial def Book.readOnly (b : Book) (cs : List Char) (w : Reading) : List (List Dif × List Char) :=
  if !w.free || !b.verbFirst false || (b.mark? "only").isEmpty then [] else
  let ws := (String.ofList cs).splitOn b.gap
  [1, 2].flatMap fun i => if ws[i]? != some (b.mark "only") then [] else
    let cs := (b.gap.intercalate (ws.eraseIdx i)).toList
    let from' := (b.gap.intercalate ((ws.eraseIdx i).drop i)).length
    (b.verbs cs w).flatMap fun ((n, u, d), r) => if d || !b.verbFirst u || from' < r.length then [] else (b.things r w).filterMap fun ((q, x), r) => match q, x with
      | some (.least 1), .con y ys => (ys.mapM Dif.deny).map fun ys => (ys.map fun e => Dif.mk .no n u (.con y [e]), r)
      | _, _ => none
/-- Words that say of what kind a thing is, said by themselves: "is locked". -/
partial def Book.kinds (b : Book) (cs : List Char) : List (Name × List Char) :=
  (b.starting cs).toList.filterMap fun e => match e.text with
    | some (.noun t) => ((b.rule "single" t).bind (b.eat · cs)).map (e.name, ·)
    | _ => none
partial def Book.nouns (b : Book) (cs : List Char) : List (Name × List Char) :=
  (b.starting cs).toList.filterMap fun e => match e.text with
    | some (.noun t) => ((b.eat t cs).or (b.eat (b.many t) cs)).map (e.name, ·)
    | _ => none
/-- Verbs: the morphism, whether it is seen from its other end, and whether it is denied. -/
partial def Book.verbs (b : Book) (cs : List Char) (w : Reading) : List ((Name × Bool × Bool) × List Char) :=
  let one (y : String) := if w.bare then b.eat ((b.rule "bare" y).getD (b.many y)) cs else (b.eat y cs).or (b.eat (b.many y) cs)
  (b.starting cs).toList.flatMap fun e => match e.text with
    | some (.relation y n o) =>
      let two (u : Bool) (y n : String) := ((one y).map ((e.name, u, false), ·)).toList ++ (if w.bare then [] else ((b.eat n cs).or (b.eat (b.many n) cs)).map ((e.name, u, true), ·) |>.toList)
      two false y n ++ (match o with
        | some (y, n) => two true y n
        | none => if b.verbFirst true != b.verbFirst false then two true y n else [])
    | _ => []
/-- What a verb can go to, and how many of them. For what is one by itself, no number is said. -/
partial def Book.things (b : Book) (cs : List Char) (w : Reading) : List ((Option Quant × Target) × List Char) :=
  let own := (b.eat (b.mark "self") cs).toList.map fun r => ((none, .itself), r)
  let digits := cs.takeWhile Char.isDigit
  let numbers := if digits.isEmpty then [] else ((if b.gap.isEmpty then some (cs.drop digits.length) else b.eat (String.ofList digits) cs)).toList.map fun r =>
    ((none, .lit (String.ofList digits).toNat!), r)
  let closed (r : List Char) := b.eat (b.mark "close") r
  let said := (b.eat (b.mark "open") cs).toList.flatMap fun r => (b.readSaid r).filterMap fun (t, r) => (closed r).map ((none, t), ·)
  let that := (b.eat (b.mark "that") cs).toList.flatMap fun r => (b.nouns r).map fun (n, r) => ((none, .outer 0 n), r)
  own ++ that ++ numbers ++ said ++ (b.quants cs).flatMap fun (q, r) =>
    let plain := if w.free then (b.readCon r [] { w with bare := false }).map fun ((g, ds), r) => (if ds.isEmpty then .word g else .con g ds, r)
      else (b.nouns r).map fun (n, r) => (.word n, r)
    let inner := (b.eat (b.mark "open") r).toList.flatMap fun r => (b.readCon r [] { w with bare := false }).filterMap fun ((g, ds), r) => (closed r).map (Target.con g ds, ·)
    (plain ++ inner).map fun (t, r) => ((some q, t), r)
partial def Book.readDif (b : Book) (cs : List Char) (w : Reading := {}) : List (Dif × List Char) :=
  let hasNone := !(b.mark? "none").isEmpty
  let fit (q : Option Quant) (denied : Bool) : Option Quant := match q with
    | none => some (if denied then .no else .some)
    | some q => if hasNone then (if !denied then some q else if w.free && q == .some then some .no else none)
      else if (q == .no) == denied then some q else none
  let (f, t) := (b.verbFirst false, b.verbFirst true)
  let ok (u verbFirst : Bool) := (if u then t else f) == verbFirst
  let thingFirst := if f && t then [] else (b.things cs w).flatMap fun ((q, x), r) => (b.verbs r w).filterMap fun ((n, u, d), r) => do
    guard (ok u false); return (Dif.mk (← fit q d) n u x, r)
  let verbFirst := if !f && !t then [] else (b.verbs cs w).flatMap fun ((n, u, d), r) => if ok u true then (b.things r w).filterMap fun ((q, x), r) => do
    return (Dif.mk (← fit q d) n u x, r) else []
  thingFirst ++ verbFirst
/-- A sentence at the front, with the rest. -/
partial def Book.readSaid (b : Book) (cs : List Char) (w : Reading := {}) : List (Target × List Char) :=
  let start : List (Bool × Bool × List Char) := ((b.eat (b.mark "every") cs).map (true, false, ·)).toList ++ ((b.eat (b.mark "some") cs).map (false, false, ·)).toList ++
    -- "A ..." in front can be any one, or a certain one.
    (if w.free && !(b.mark? "one").isEmpty then (b.eat (b.mark "one") cs).toList.flatMap fun r => [(true, false, r), (false, false, r)] else [])
  let whole := start.flatMap fun (all, _, r) =>
    let found := (b.sentenceOrder.drop 1).foldl (init := [((false, false, (none : Option (Name × List Dif)), (none : Option (Name × List Dif))), r)]) fun l slot => l.flatMap fun ((n, d, s, t), r) => match slot with
      | "first" => (b.readCon r [] w).map fun (c, r) => ((n, d, some c, t), r)
      | "second" => (b.readCon r [] w).map fun (c, r) => ((n, d, s, some c), r)
      | "topic" => (b.eat (b.mark (if all then "also" else "topic")) r).toList.map ((n, d, s, t), ·)
      | "end" => b.ends.filterMap fun (m, x, e) => (b.eat e r).map ((m, x, s, t), ·)
      | m => (b.eat (b.mark m) r).toList.map ((n, d, s, t), ·)
    found.filterMap fun ((n, d, s, t), r) => do
      let ((g, ds), (h, es)) := (← s, ← t)
      return (Target.said n all d (b.place [] (.con g ds)) (b.place [] (.con h es)), r)
  -- Said straight: "every one does", "no one does", "every one must do".
  let short := if !w.free || !b.nounFirst then [] else
    let none' := ((b.eat (b.mark? "none") cs).map (true, true, ·)).toList
    (start ++ none').flatMap fun (all, d, r) => (b.readCon r [] w).flatMap fun ((g, ds), r) =>
      -- "No one must" can forbid it, or say that it need not be: that is not read. "Every one does not" can be none, or not all.
      let musts := (r, false, d) :: if d then [] else (b.eat (b.mark "must") r).toList.flatMap fun r => (r, true, d) :: (b.eat (b.mark "not") r).toList.map (·, true, !d)
      musts.flatMap fun (r, n, d) => (b.readDifs r { w with bare := n }).flatMap fun (es, r') =>
      let plain := (if all && (b.verbs r { w with bare := n }).any (·.1.2.2) then [all, false] else [all]).map fun all =>
          (Target.said n all d (b.place [] (.con g ds)) (b.place [] (.con (b.spokenOf g es) es)), r')
      let lifted := if !all || (b.place [] (.con g es)).loose.isEmpty then [] else (b.lift n d g ds es).map (·, r')
      plain ++ lifted
  -- "Every one is locked", "is not locked", "must be locked".
  let kind := if !w.free || !b.nounFirst then [] else
    let none' := ((b.eat (b.mark? "none") cs).map (true, true, ·)).toList
    (start ++ none').flatMap fun (all, d, r) => (b.readCon r [] w).flatMap fun ((g, ds), r) =>
      let must := if d then [] else (b.eat (b.mark "must") r).toList.flatMap fun r => (r, false) :: (b.eat (b.mark "not") r).toList.map (·, true)
      let is := (b.eat (b.mark "is") r).toList.flatMap fun r => (r, false, d) :: if d then [] else (b.eat (b.mark "not") r).toList.map (·, false, true)
      (is ++ must.flatMap fun (r, no) => (b.eat (b.mark "be") r).toList.map (·, true, no)).flatMap fun (r, n, no) =>
        ((b.kinds r).filter fun (k, _) => (b.above k).getLast? == (b.above g).getLast?).flatMap fun (k, r) => (if all && no && !d && !n then [all, false] else [all]).map fun all =>
          (Target.said n all no (b.place [] (.con g ds)) (.con k []), r)
  whole ++ short ++ kind
partial def Book.hearSaid (b : Book) (cs : List Char) (w : Reading := {}) : List Target :=
  (b.readSaid cs w).filterMap fun (t, r) => if r.isEmpty then some t else none
end

mutual
/-- Do the ends of each morphism fit what it is said of? A reading in which they do not is none: no one means it. -/
partial def Book.sound (b : Book) (t : Target) (out : List Name := []) : Bool := match t with
  | .con g ds => ds.all (b.soundDif g out)
  | .outer k _ => 0 < k && k ≤ out.length
  | .said _ _ _ s t => b.sound s && b.sound t
  | _ => true
partial def Book.soundDif (b : Book) (g : Name) (out : List Name) : Dif → Bool
  | .mk _ r u t =>
    let ends := (b.entry? r).bind (·.ends)
    let fit (want n : Name) := (b.above n).contains want
    b.sound t (g :: out) && match ends with
      | none => true
      | some (x, y) =>
        let (x, y) := if u then (y, x) else (x, y)
        fit x g && match t with
          | .word h | .con h _ => fit y h
          | .itself => fit y g
          | .outer k _ => ((g :: out)[k]?).any (fit y)
          | _ => true
end

/-- Where the ends of a morphism do not fit: the morphism, its ends, and what it was said of. -/
partial def Book.misfits (b : Book) (t : Target) (out : List Name := []) : List (Name × (Name × Name) × (Name × Name)) := match t with
  | .con g ds => ds.flatMap fun (.mk _ r u t) =>
    let h := match t with
      | .word h | .con h _ => h
      | .itself => g
      | .outer k n => ((g :: out)[k]?).getD n
      | .lit _ => `integer
      | .said .. => `sentence
    let loose := match t with | .outer 0 _ => true | _ => false
    let here := if loose then [] else match (b.entry? r).bind (·.ends) with
      | some e => if b.soundDif g out (.mk .some r u (match t with | .con h _ => .word h | t => t)) then [] else [(r, e, if u then (h, g) else (g, h))]
      | none => []
    here ++ b.misfits t (g :: out)
  | .said _ _ _ s t => b.misfits s ++ b.misfits t
  | _ => []

def Book.read (b : Book) (s : String) : List (Name × List Dif) :=
  (b.readCon (b.normal s).toList []).filterMap fun (c, r) => if !r.isEmpty then none else match b.place [] (.con c.1 c.2) with
    | .con g ds => if b.sound (.con g ds) then some (g, ds) else none
    | _ => none

/-- The text of a form, if it is read back as this form and as nothing else. -/
def Book.tell (b : Book) (g : Name) (ds : List Dif) : Except String String := do
  let (g, ds) := b.openCon g ds true
  let s := b.surface (← b.tellCon g ds)
  match b.read s with
  | [(h, es)] => if Target.beq (.con g ds) (.con h es) then return s else throw s!"read_differently / text:\"{s}\""
  | l => throw s!"readings / count:{l.length} / text:\"{s}\""

/-- Can `s` be cut into texts of the book, those left out for which `without` holds? -/
partial def Book.cuts (b : Book) (s : List Char) (without : Entry → Bool := fun _ => false) : Bool :=
  let from' (t : String) := ((after? t s).map (b.cuts · without)).getD false
  s.isEmpty || (b.starting s).any fun e => (match e.text with
    | some (.noun t) | some (.mark t) => from' t
    | some (.relation y n o) => from' y || from' n || o.any fun (a, c) => from' a || from' c
    | some (.rule _) | none => false) && !without e

end Cscl
