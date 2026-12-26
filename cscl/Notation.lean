import Word

/-! A draft of the notation, for review. Two layers:
`given` ties a word to what Lean has; every other word is written with earlier words only.
Each word with a genus has a Japanese text read off its form, and the text is read back when the word is made. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-! ## The form of a concept -/

/-- How many targets there are: none, at least `n`, at most `n`, exactly `n`. -/
inductive Quant where | no | least (n : Nat) | most (n : Nat) | just (n : Nat)
  deriving BEq, Repr

instance : Inhabited Quant := ⟨.no⟩

abbrev Quant.some : Quant := .least 1

mutual
inductive Target where
  | word (n : Name)
  | itself
  /-- The thing spoken of so many braces further out. By a text it is told by its noun `n`, and `up` is found when all is read. -/
  | outer (up : Nat) (n : Name := .anonymous)
  | lit (n : Nat)
  | con (genus : Name) (ds : List Dif)
  /-- A sentence, spoken of and not claimed: `norm` "must be", `all` or some, `denied` "not". -/
  | said (norm all denied : Bool) (subject says : Target)
inductive Dif where
  | mk (q : Quant) (rel : Name) (turned : Bool) (t : Target)
end

instance : Inhabited Target := ⟨.itself⟩

mutual
partial def Target.beq : Target → Target → Bool
  | .word a, .word b => a == b
  | .itself, .itself => true
  | .outer a _, .outer b _ => a == b
  | .lit a, .lit b => a == b
  | .con g ds, .con h es => g == h && ds.length == es.length && (ds.zip es).all fun (d, e) => Dif.beq d e
  | .said n a d s t, .said n' a' d' s' t' => n == n' && a == a' && d == d' && Target.beq s s' && Target.beq t t'
  | _, _ => false
partial def Dif.beq : Dif → Dif → Bool
  | .mk q r u t, .mk q' r' u' t' => q == q' && r == r' && u == u' && Target.beq t t'
end

/-- A noun, or a relation: affirmed, denied, and the same two seen from its other end. -/
inductive Text where
  | noun (t : String)
  | relation (yes no : String) (turned : Option (String × String))
  /-- A word of the grammar: it joins the others and names nothing. -/
  | mark (t : String)
  /-- A rule of the grammar. It is no text. -/
  | rule (t : String)
  deriving Inhabited

structure Entry where
  name : Name
  text : Option Text := none
  form : Option (Name × List Dif) := none
  /-- What a morphism goes from and to. -/
  ends : Option (Name × Name) := none
  /-- For a record, a word that speaks a certain sentence: its genus and the sentence, by which others speak of it. -/
  record : Option (Name × List Dif) := none
  /-- Is it the word for numbers? -/
  number : Bool := false
  /-- Is it the word for the number that comes next? -/
  successor : Bool := false
  /-- Is it the word for a number that comes before another? -/
  order : Bool := false
  deriving Inhabited

initialize entries : SimplePersistentEnvExtension Entry (Array Entry) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }

/-- Texts by the name of a word, from a dictionary. A word takes its text when it is made. -/
initialize lexicon : SimplePersistentEnvExtension (Name × Text) (Array (Name × Text)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }

/-- The entry of a word: the longest name in the dictionary that ends the name of the word. -/
def inLexicon (env : Environment) (n : Name) : Option Text :=
  ((lexicon.getState env).filter (·.1.isSuffixOf n)).foldl (init := none) (fun best e => match best with
    | some (m, _) => if m.components.length < e.1.components.length then some e else best
    | none => some e) |>.map (·.2)

/-! ## Writing and reading a language

Which language it is, Lean does not know. The dictionary has the words, and what order they come in. -/

abbrev Book := Array Entry

def Book.text? (b : Book) (n : Name) : Option Text := (b.find? (·.name == n)).bind (·.text)
def Book.form? (b : Book) (n : Name) : Option (Name × List Dif) := (b.find? (·.name == n)).bind (·.form)
/-- The text of a word of the grammar. Lean has none of its own: all come from the dictionary. -/
def Book.mark (b : Book) (m : String) : String := match b.text? (`Mark ++ m.toName) with
  | some (.mark t) => t
  | _ => s!"<{m}>"

/-- What a record says, if no other record says it: then "the one that says so" is this one and none else. -/
def Book.brief? (b : Book) (n : Name) : Option (Name × List Dif) := do
  let (g, ds) ← (← b.find? (·.name == n)).record
  let same (es : List Dif) := ds.length == es.length && (ds.zip es).all fun (d, e) => Dif.beq d e
  if b.any fun e => e.name != n && (e.record.map fun (_, es) => same es).getD false then none else some (g, ds)

mutual
/-- Words without a text are written out. In `brief`, a record that is pointed at is given by what it says, without its own
reasons: written out, it would bring in all that ever led to it. -/
partial def Book.openCon (b : Book) (g : Name) (ds : List Dif) (brief : Bool := false) : Name × List Dif :=
  let ds := ds.map fun | .mk q r u t => .mk q r u (b.openTarget t brief)
  match b.text? g, b.form? g with
  | none, some (h, es) => let (h, es) := b.openCon h es brief; (h, es ++ ds)
  | _, _ => (g, ds)
partial def Book.openTarget (b : Book) (t : Target) (brief : Bool := false) : Target := match t with
  | .word n => match (if brief then b.brief? n else none), b.text? n, b.form? n with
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

/-- A rule of the grammar that is no text itself: an order, what stands between two words, another form of a word. -/
def Book.rule (b : Book) (kind key : String) : Option String := match b.text? ((Name.mkSimple kind).str key) with
  | some (.rule t) => some t
  | _ => none
/-- A word of the grammar that not every language has. -/
def Book.mark? (b : Book) (m : String) : String := match b.text? (`Mark ++ m.toName) with
  | some (.mark t) => t
  | _ => ""
def Book.order (b : Book) (key : String) (or : List String) : List String := ((b.rule "order" key).map (·.splitOn " ")).getD or
def Book.gap (b : Book) : String := (b.rule "gap" "words").getD ""
def Book.join (b : Book) (l : List String) : String := b.gap.intercalate (l.filter (!·.isEmpty))
/-- The form of a word that goes with more than one. -/
def Book.many (b : Book) (t : String) : String := (b.rule "many" t).getD t

/-- As it is written: the brackets close up, and a word takes the form that the next one asks for. -/
def Book.surface (b : Book) (s : String) : String :=
  if b.gap.isEmpty then s else
  let ws := s.splitOn b.gap
  -- A bracket is not heard.
  let next := (List.range ws.length).map fun i => (ws.drop (i + 1)).find? (· != b.mark "open")
  let turn (w : String) (n : Option String) := match b.rule "sound" w, n with
    | some r, some n => match r.splitOn " " with
      | [before, other] => if (n.toList.head?.map fun c => before.toList.contains c).getD false then other else w
      | _ => w
    | _, _ => w
  let s := b.gap.intercalate ((ws.zip next).map fun (w, n) => turn w n)
  (s.replace (b.mark "open" ++ b.gap) (b.mark "open")).replace (b.gap ++ b.mark "close") (b.mark "close")
/-- Back from what is written. `free`: also words that only stand for others, a capital in front and a full stop. -/
def Book.normal (b : Book) (s : String) (free : Bool := false) : String :=
  if b.gap.isEmpty then s else
  let s := (s.replace (b.mark "open") (b.gap ++ b.mark "open" ++ b.gap)).replace (b.mark "close") (b.gap ++ b.mark "close" ++ b.gap)
  let s := if free then s.replace "," "" else s
  let s := if free then (if s.endsWith "." then (s.dropEnd 1).toString else s).decapitalize else s
  let sounds := b.toList.filterMap fun e => match e.name, e.text with
    | .str (.str .anonymous "sound") w, some (.rule r) => (r.splitOn " ")[1]?.map (·, w)
    | _, _ => none
  let back (w : String) := match sounds.find? (·.1 == w) with
    | some (_, w) => w
    | none => if free then (b.rule "same" w).getD w else w
  b.gap.intercalate (((s.splitOn b.gap).filter (!·.isEmpty)).map back)

def Book.number (b : Book) (n : Nat) : String := toString n ++ b.mark? (if n < 10 then "count" else "count_many") ++ b.mark? "of"

/-- A language may have a word for "not one", and else says of every one that it does not. -/
def Book.quant (b : Book) : Quant → String
  | .no => if (b.mark? "none").isEmpty then b.mark "every" else b.mark "none"
  | .least 1 => if (b.mark? "one").isEmpty then b.mark "some" else b.mark "one"
  | .least n => b.join [b.mark "least", b.number n]
  | .most n => b.join [b.mark "most", b.number n]
  | .just n => b.join [b.mark "just", b.number n]
def Quant.many : Quant → Bool
  | .no => false | .least n | .most n | .just n => 1 < n

/-- Up to this number each one is named, and contents are compared by trying the orders of the names. More are taken as a list. -/
def namedLimit : Nat := 5
def countLimit : Nat := 65535

/-- The ends of a sentence, each with "must be" and "not". They are put together from the marks of the dictionary. -/
def Book.ends (b : Book) : List (Bool × Bool × String) :=
  [(false, false, "is"), (false, true, "is_not"), (true, false, "must"), (true, true, "must_not")].map fun (m, d, k) => (m, d, b.mark ("end_" ++ k))

def Book.nounFirst (b : Book) : Bool := b.order "concept" [] == ["noun", "own"]
/-- In what order a relation and what it goes to are said, seen from the thing it is of and from the other end. -/
def Book.verbFirst (b : Book) (turned : Bool) : Bool := b.order (if turned then "turned" else "forward") [] == ["verb", "thing"]
def Book.sentenceOrder (b : Book) : List String := b.order "sentence" []

mutual
/-- `out`: what the braces around this one speak of, the nearest first. -/
partial def Book.tellCon (b : Book) (g : Name) (ds : List Dif) (out : List Name := []) (many : Bool := false) : Except String String := do
  let some (.noun t) := b.text? g | throw s!"no_text / of:{g}"
  let own ← ds.mapM (b.tellDif · (g :: out) many)
  let t := if many then b.many t else t
  if !b.nounFirst then return b.join (own ++ [t])
  return b.join (t :: own.zipIdx.flatMap fun (d, i) => [if i == 0 then "" else b.mark? "and", b.mark? "which", d])
partial def Book.tellDif (b : Book) (d : Dif) (out : List Name) (many : Bool := false) : Except String String := match d with
  | .mk q r u t => do
    let some (.relation y n o) := b.text? r | throw s!"no_text / of:{r}"
    let (y, n) ← match u, o with
      | false, _ => pure (y, n)
      | true, some o => pure o
      | true, none => if b.verbFirst true != b.verbFirst false then pure (y, n) else throw s!"no_turned_text / of:{r}"
    let fixed := match t with | .word _ | .con .. => false | _ => true
    let e := if q == .no && (fixed || (b.mark? "none").isEmpty) then n else if (if u then !fixed && q.many else many) then b.many y else y
    let e := if q == .no && fixed && !u && many then b.many e else e
    let thing ← match t with
      | .itself => pure (b.mark "self")
      | .outer k _ => do
        let some (.noun t) := (out[k]?).bind b.text? | throw s!"no_text / of:{r}"
        pure (b.join [b.mark "that", t])
      | .lit n => pure (toString n)
      | .said n a d s t => return b.join (let s := [b.mark "open", (← b.tellSaid n a d s t), b.mark "close"]; if b.verbFirst u then e :: s else s ++ [e])
      | .word w => do
        let some (.noun t) := b.text? w | throw s!"no_text / of:{w}"
        pure (b.join [b.quant q, if q.many then b.many t else t])
      | .con g ds => pure (b.join [b.quant q, b.mark "open", (← b.tellCon g ds out q.many), b.mark "close"])
    return b.join (if b.verbFirst u then [e, thing] else [thing, e])
partial def Book.tellSaid (b : Book) (n a d : Bool) (s t : Target) : Except String String := do
  let one (t : Target) := match b.openTarget t with
    | .word n => b.tellCon n []
    | .con g ds => b.tellCon g ds
    | _ => throw "not_a_concept"
  return b.join (← b.sentenceOrder.mapM fun
    | "start" => pure (b.mark (if a then "every" else "some"))
    | "first" => one s
    | "second" => one t
    | "topic" => pure (b.mark (if a then "also" else "topic"))
    | "end" => pure (((b.ends.find? fun (m, x, _) => m == n && x == d).map (·.2.2)).getD "")
    | m => pure (b.mark m))
end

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

/-- A word and the genera above it. -/
partial def Book.above (b : Book) (n : Name) : List Name := n :: match b.form? n with
  | some (g, _) => b.above g
  | none => []

mutual
/-- Which of the things around it "that ..." is: the nearest of that kind outside. In a text it comes before the noun it depends on. -/
partial def Book.place (b : Book) (out : List Name) : Target → Target
  | .con g ds => .con g (ds.map (b.placeDif (g :: out)))
  | .outer _ n => .outer (((out.drop 1).findIdx? fun g => (b.above g).contains n).map (· + 1) |>.getD 0) n
  | t => t
partial def Book.placeDif (b : Book) (out : List Name) : Dif → Dif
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
  b.toList.filterMap fun e => match e.text with
    | some (.noun t) => ((b.rule "single" t).bind (b.eat · cs)).map (e.name, ·)
    | _ => none
partial def Book.nouns (b : Book) (cs : List Char) : List (Name × List Char) :=
  b.toList.filterMap fun e => match e.text with
    | some (.noun t) => ((b.eat t cs).or (b.eat (b.many t) cs)).map (e.name, ·)
    | _ => none
/-- Verbs: the morphism, whether it is seen from its other end, and whether it is denied. -/
partial def Book.verbs (b : Book) (cs : List Char) (w : Reading) : List ((Name × Bool × Bool) × List Char) :=
  let one (y : String) := if w.bare then b.eat ((b.rule "bare" y).getD (b.many y)) cs else (b.eat y cs).or (b.eat (b.many y) cs)
  b.toList.flatMap fun e => match e.text with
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
    let ends := (b.find? (·.name == r)).bind (·.ends)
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
    let here := if loose then [] else match (b.find? (·.name == r)).bind (·.ends) with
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

/-- Can `s` be cut into texts of the book? -/
partial def Book.cuts (b : Book) (s : List Char) : Bool :=
  s.isEmpty || b.any fun e => match e.text with
    | some (.noun t) => ((after? t s).map b.cuts).getD false
    | some (.relation y n o) => (y :: n :: (o.map fun (a, c) => [a, c]).getD []).any fun t => ((after? t s).map b.cuts).getD false
    | some (.mark t) => ((after? t s).map b.cuts).getD false
    | some (.rule _) | none => false

/-! ## The notation -/

declare_syntax_cat cscl_target
declare_syntax_cat cscl_dif
declare_syntax_cat cscl_end (behavior := both)
declare_syntax_cat cscl_line
declare_syntax_cat cscl_quant (behavior := both)

syntax ident : cscl_target
syntax num : cscl_target
syntax "(" ident &" with " cscl_dif,+ ")" : cscl_target
syntax &"no" : cscl_quant
syntax &"least " num : cscl_quant
syntax &"most " num : cscl_quant
syntax (cscl_quant ppSpace)? ident ppSpace &"itself" : cscl_dif
syntax (cscl_quant ppSpace)? ident ppSpace cscl_target : cscl_dif
syntax (cscl_quant ppSpace)? cscl_target ppSpace ident &" it" : cscl_dif
syntax &"from" : cscl_end
syntax &"to" : cscl_end
syntax &"other" : cscl_end
syntax (&"no ")? ident (ppSpace cscl_end)+ : cscl_line

syntax (name := givenCmd) "given " ident (ppSpace str)* (&" turned " str str)? (" : " term)? " := " term : command
syntax (name := conceptCmd) "concept " ident (ppSpace str)? " is " ident (" with " cscl_dif,+)? : command
syntax (name := relationCmd) "relation " ident (ppSpace str)* (&" turned " str str)? " from " ident " to " ident " with " cscl_line,+ : command
syntax (name := tellCmd) "#tell " ident : command
syntax (name := readCmd) "#read " str : command

/-- What a word is called in what is told: with its domain, if it has one. The space all of them are in is left out. -/
def _root_.Lean.Name.said (n : Name) : String := match n.components with
  | _ :: a :: rest => rest.foldl (fun s c => s ++ "." ++ c.toString) a.toString
  | _ => n.toString

def known (i : Ident) : CommandElabM Name := do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo i
  unless (words.getState (← getEnv)).contains n do throwErrorAt i "[FAIL] code:not_a_word / name:{n}"
  -- A word of the own domain is said without it, one of another always with it: there is one way to write each.
  if !i.getId.isAtomic && n.getPrefix == (← getCurrNamespace) then throwErrorAt i "[FAIL] code:own_domain_named / name:{i.getId}"
  return n

/-- A word of the state side: it says what holds. A word that makes one thing from another is of the other side. -/
def stateWord (i : Ident) : CommandElabM Name := do
  let n ← known i
  unless (← getConstInfo n).type.getForallBody.isProp do throwErrorAt i "[FAIL] code:wrong_side / name:{n} / expected:state"
  return n

def quant : Option (TSyntax `cscl_quant) → CommandElabM Quant
  | none => return .some
  | some q => do
    let count (n : TSyntax `num) : CommandElabM Nat := do
      unless 1 ≤ n.getNat && n.getNat ≤ countLimit do throwErrorAt n "[FAIL] code:count_out_of_bounds / count:{n.getNat} / limit:{countLimit}"
      return n.getNat
    match q with
    | `(cscl_quant| least $n:num) => return .least (← count n)
    | `(cscl_quant| most $n:num) => return .most (← count n)
    | _ => return .no

mutual
partial def target : TSyntax `cscl_target → CommandElabM Target
  | `(cscl_target| $i:ident) => return .word (← stateWord i)
  | `(cscl_target| $n:num) => return .lit n.getNat
  | `(cscl_target| ($g:ident with $ds,*)) => return .con (← stateWord g) (← ds.getElems.toList.mapM dif)
  | _ => throwUnsupportedSyntax
partial def dif : TSyntax `cscl_dif → CommandElabM Dif
  | `(cscl_dif| $[$q]? $r:ident itself) => return .mk (← quant q) (← stateWord r) false .itself
  | `(cscl_dif| $[$q]? $r:ident $t:cscl_target) => return .mk (← quant q) (← stateWord r) false (← target t)
  | `(cscl_dif| $[$q]? $t:cscl_target $r:ident it) => return .mk (← quant q) (← stateWord r) true (← target t)
  | _ => throwUnsupportedSyntax
end

def Dif.ofMorphism (b : Book) : Dif → Bool
  | .mk _ r _ _ => (b.find? (·.name == r)).any (·.ends.isSome)

/-- Sentences spoken of, each once. A proof that is not about what they say need not open them. -/
initialize saidOnce : SimplePersistentEnvExtension (Target × Name) (Array (Target × Name)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }

mutual
/-- The statement that `x` falls under the form; `k` gives the bound variables names of their own. -/
partial def conTerm (g : Name) (ds : List Dif) (x : Term) (k : Nat) (out : List Term := []) : CommandElabM Term := do
  ds.foldlM (fun b d => do `($b ∧ $(← difTerm d x k out))) (← `($(mkCIdent g) $x))
/-- What a sentence says, as a proposition. -/
partial def saidTerm (n a d : Bool) (s t : Target) (k : Nat) : CommandElabM Term := do
  let z := mkIdent (.mkSimple s!"z{k}")
  let one (t : Target) : CommandElabM Term := match t with
    | .word n => `($(mkCIdent n) $z)
    | .con g ds => conTerm g ds z (k + 1)
    | _ => throwError "[FAIL] code:not_a_concept"
  let (p, q) := (← one s, ← one t)
  let q ← if d then `(¬ $q) else pure q
  let r ← if a then `(∀ $z:ident, $p → $q) else `(∃ $z:ident, $p ∧ $q)
  if n then `(ToHold $r) else return r
partial def difTerm (d : Dif) (x : Term) (k : Nat) (out : List Term) : CommandElabM Term := do
  let .mk q r u t := d
  if let .just n := q then return ← `($(← difTerm (.mk (.least n) r u t) x k out) ∧ $(← difTerm (.mk (.most n) r u t) x k out))
  let r := mkCIdent r
  if let .itself := t then return ← if q == .no then `(¬ $r $x $x) else `($r $x $x)
  if let .outer i _ := t then
    let some y := (x :: out)[i]? | throwError "[FAIL] code:nothing_there"
    let e ← if u then `($r $y $x) else `($r $x $y)
    return ← if q == .no then `(¬ $e) else pure e
  if let .lit n := t then
    let n : Term := ⟨Syntax.mkNumLit (toString n)⟩
    let n ← if d.ofMorphism (entries.getState (← getEnv)) then `(Element.number $n) else pure n
    let e ← if u then `($r $n $x) else `($r $x $n)
    return ← if q == .no then `(¬ $e) else pure e
  let hits (y : Term) : CommandElabM Term := do
    let t ← match t with
      | .lit _ => throwUnsupportedSyntax
      | .word n => `($(mkCIdent n) $y)
      | .con g ds => conTerm g ds y (k + 1) (x :: out)
      | .said n a d s t => do
        let key := Book.openTarget (entries.getState (← getEnv)) t
        let name ← match (saidOnce.getState (← getEnv)).find? (Target.beq ·.1 key) with
          | some (_, name) => pure name
          | none => do
            let name := `Cscl.Said ++ Name.mkSimple s!"s{(saidOnce.getState (← getEnv)).size}"
            elabCommand (← `(def $(mkIdent (`_root_ ++ name)) : Prop := $(← saidTerm n a d s t (k + 1))))
            modifyEnv (saidOnce.addEntry · (key, name))
            pure name
        `(Sentence $y ∧ content $y $(mkCIdent name))
      | .itself | .outer .. => throwUnsupportedSyntax
    if u then `($r $y $x ∧ $t) else `($r $x $y ∧ $t)
  let vars (n : Nat) := (List.range n).map fun i => mkIdent (.mkSimple (if n == 1 then s!"y{k}" else s!"y{k}_{i + 1}"))
  let pairs (l : List Ident) := (l.zipIdx.flatMap fun (a, i) => (l.drop (i + 1)).map (a, ·))
  let both (l : List Term) : CommandElabM Term := l.tail.foldlM (fun a b => `($a ∧ $b)) l.head!
  let many (n : Nat) := do let y := (vars 1).head!; `(Many $(Syntax.mkNumLit (toString n)) (fun $y:ident => $(← hits y)))
  match q with
  | .no => let y := (vars 1).head!; `(¬ ∃ $y:ident, $(← hits y))
  | .least n => if n > namedLimit then many n else do
    let ys := vars n
    let apart ← (pairs ys).mapM fun (a, b) => `($a ≠ $b)
    let body ← both ((← ys.mapM fun y => hits ⟨y.raw⟩) ++ apart)
    ys.foldrM (fun y b => `(∃ $y:ident, $b)) body
  | .most n => if n > namedLimit then return ← `(¬ $(← many (n + 1))) else do
    let ys := vars (n + 1)
    let eqs ← (pairs ys).mapM fun (a, b) => `($a = $b)
    let one ← eqs.tail.foldlM (fun a b => `($a ∨ $b)) eqs.head!
    let body ← (← ys.mapM fun y => hits ⟨y.raw⟩).foldrM (fun h b => `($h → $b)) one
    ys.foldrM (fun y b => `(∀ $y:ident, $b)) body
  | .just _ => throwUnsupportedSyntax
end

def newText (n : Name) (ts : List String) : CommandElabM Unit := do
  let b : Book := entries.getState (← getEnv)
  for t in ts do
    if b.cuts t.toList then throwError "[FAIL] word:{n} / code:text_made_of_other_texts / text:\"{t}\""

def Text.all : Text → List String
  | .noun t => [t]
  | .mark t => [t]
  | .rule _ => []
  | .relation y n o => y :: n :: (o.map fun (a, b) => [a, b]).getD []

/-- All that the text of a word can be seen as in a longer one. Nothing is said of the marks and the rules: they are everywhere. -/
def Book.shapesOf (b : Book) (e : Entry) : Option (List String) := do
  let ts ← match ← e.text with
    | .noun t => some [t]
    | t@(.relation ..) => some t.all
    | _ => none
  let ts := ts.flatMap fun t => [t, b.many t] ++ (b.rule "bare" t).toList ++ (b.rule "single" t).toList
  if ts.any (·.isEmpty) then none else some (ts.map b.normal)

/-- What a new word with a text does to the words before it: their texts must stay whole and be read in one way. Only where the text
of the new one is seen in what was there can it be read in a way it was not read before. -/
def Book.broken (b : Book) (new : Option Entry := none) : Option (Name × String) :=
  let shapes := new.bind b.shapesOf
  let same (e : Entry) (s : String) : Bool := match new, shapes with
    | some n, some l => e.name != n.name && !(l.any fun t => ((b.normal s).splitOn t).length > 1)
    | _, _ => false
  -- The ends of a sentence are put together from marks, so they are no pieces of their own.
  let own : Book := b.filter fun e => !(e.name.getPrefix == `Mark && e.name.getString!.startsWith "end_")
  own.findSome? fun e =>
    let others : Book := own.filter (·.name != e.name)
    match ((e.text.map Text.all).getD []).find? fun t => !same e t && others.cuts t.toList with
    | some t => some (e.name, s!"text_made_of_other_texts / text:\"{t}\"")
    | none => e.form.bind fun (g, ds) =>
      let (g', ds') := b.openCon g ds true
      if (match b.tellCon g' ds' with | .ok s => same e (b.surface s) | .error _ => false) then none else match b.tell g ds with
      | .ok _ => none
      | .error m => some (e.name, m)

/-- Words that tell nothing apart: they hold of everything they can be said of, or of nothing. Found by proof, not declared. -/
initialize emptyWords : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }

/-- Elaborate; on an error put the environment back. Says whether it went through. -/
def attempt (stx : TSyntax `command) : CommandElabM Bool := do
  let env ← getEnv
  let msgs := (← get).messages
  modify fun s => { s with messages := {} }
  try elabCommand stx catch e => logError e.toMessageData
  let ok := !(← get).messages.hasErrors
  modify fun s => { s with messages := msgs }
  unless ok do setEnv env
  return ok

/-- A concept with the words it is defined by written out: its first genus, and all its differentiae. -/
partial def Book.flat (b : Book) : Target → Name × List Dif
  | .word n => match b.form? n with
    | some (g, ds) => let (r, es) := b.flat (.word g); (r, es ++ ds)
    | none => (n, [])
  | .con g ds => let (r, es) := b.flat (.word g); (r, es ++ ds)
  | _ => (.anonymous, [])

/-- Is it numbers that are of this concept? -/
def Book.numeric (b : Book) (t : Target) : Bool := (b.find? (·.name == (b.flat t).1)).any (·.number)

/-- The numbers written in it. -/
partial def Book.numbersIn (b : Book) (t : Target) : List Nat := match t with
  | .lit n => [n]
  | .said _ _ _ x y => b.numbersIn x ++ b.numbersIn y
  | t => (b.flat t).2.flatMap fun (.mk _ _ _ t) => b.numbersIn t

/-- The least and the most that a differentia allows. -/
def Quant.bounds : Quant → Nat × Option Nat
  | .no => (0, Option.some 0) | .least n => (n, Option.none) | .most n => (0, Option.some n) | .just n => (n, Option.some n)

/-! ## The least case

A concept told by morphisms can be drawn: one thing, and just the lines that are told of it. Whether a statement holds in such a
drawing is found by counting. If a word holds there and another does not, no proof can make them one, so none is looked for. -/

inductive Spot where | thing (root : Name) | number (n : Nat)
  deriving BEq, Inhabited

/-- Things, and for each the lines at it: the morphism, whether the thing is the end the line goes to, and the other thing. `none'`:
the lines of which it is told that there are none. `steps`: the ways a line was found by, each from a thing to its only neighbour. -/
structure Drawing where
  spots : Array Spot := #[]
  lines : Array (Array (Name × Bool × Nat)) := #[]
  none' : Std.HashSet (Nat × Name × Bool) := {}
  /-- Where as many lines are drawn as the rules allow: there is no other. -/
  whole : Std.HashSet (Nat × Name × Bool) := {}
  steps : Array (Name × Bool) := #[]
  /-- The same, where it is the only neighbour of its kind. -/
  kinds : Array (Name × Bool × Target) := #[]
  /-- Of which rule and which thing nothing is left to be asked, whatever more is drawn. -/
  done : Std.HashSet (Nat × Nat) := {}
  /-- Numbers of which nothing is told yet but how they stand to those next to them: each stands for any, and gives way to one that is told. -/
  free : List Nat := []
  /-- When the lines of a morphism were last changed, things of a kind added, or everything; and when each rule was last looked at. -/
  clock : Nat := 1
  changed : Std.HashMap Name Nat := {}
  base : Nat := 0
  looked : Std.HashMap Nat Nat := {}
  /-- Two that have to be one are left as two: so it is seen what each was drawn for, where they cannot be one. -/
  apart : Bool := false
  /-- What is found is to be the only one by the rules: nothing is guessed from what happens to be drawn, as long as there is a way that is sure. -/
  strict : Bool := false

def Drawing.touch (d : Drawing) (r : Name) : Drawing := { d with clock := d.clock + 1, changed := d.changed.insert r (d.clock + 1) }
/-- Everything may have changed. -/
def Drawing.anew (d : Drawing) : Drawing := { d with clock := d.clock + 1, base := d.clock + 1 }
def Drawing.add (d : Drawing) (s : Spot) : Drawing × Nat :=
  let d := d.touch (match s with | .thing n => n | _ => .anonymous)
  ({ d with spots := d.spots.push s, lines := d.lines.push #[] }, d.spots.size)
def Drawing.at' (d : Drawing) (i : Nat) : Array (Name × Bool × Nat) := d.lines.getD i #[]
def Drawing.line (d : Drawing) (r : Name) (i j : Nat) : Drawing :=
  if (d.at' i).contains (r, false, j) then d
  else { d.touch r with lines := (d.lines.modify i (·.push (r, false, j))).modify j (·.push (r, true, i)) }
def Drawing.number (d : Drawing) (n : Nat) : Drawing × Nat := match d.spots.findIdx? (· == .number n) with
  | some j => (d, j)
  | none => d.add (.number n)
/-- A number that is not drawn: more than all that are. -/
def Drawing.unused (d : Drawing) : Nat := d.spots.foldl (fun m s => match s with | .number n => max m (n + 1) | .thing _ => m) 5
/-- How far from an open number those next to it can be. -/
def openSpan : Nat := 9
/-- A number that can be any. -/
def Drawing.any (d : Drawing) (above : Nat := 0) : Drawing × Nat :=
  let n := d.unused + 2 * openSpan
  { d with free := n :: d.free }.number (n + above)

/-- What is drawn as two is one: all lines at `j` are at `i` now. -/
def Drawing.join (d : Drawing) (i j : Nat) : Drawing :=
  if i == j then d else
  let goes (k : Nat) := if k == j then i else k
  let lines := d.lines.map fun l => l.map fun (r, u, k) => (r, u, goes k)
  let both := ((lines.getD i #[]) ++ (lines.getD j #[])).foldl (fun l x => if l.contains x then l else l.push x) #[]
  let lines := (lines.setIfInBounds i both).setIfInBounds j #[]
  { d.anew with spots := d.spots.setIfInBounds j (.thing .anonymous), done := {}, whole := {}
                lines := lines.map fun l => l.foldl (fun l x => if l.contains x then l else l.push x) #[]
                none' := d.none'.fold (fun l (k, x) => l.insert (goes k, x)) {} }

/-- Take two for one, if they can be: things of one kind; numbers, if one of them is still open. -/
def Drawing.unify (d : Drawing) (i j : Nat) : Option Drawing := do
  match ← d.spots[i]?, ← d.spots[j]? with
  | .thing r, .thing s => if r == s then return d.join (min i j) (max i j) else none
  | .number m, .number n =>
    let near (x : Nat) := d.free.find? fun f => x ≤ f + openSpan && f ≤ x + openSpan
    let (gone, base, stays) ← match near m, near n with
      | some f, some g => if f == g then none else some (m, f, n)
      | some f, none => some (m, f, n)
      | none, some g => some (n, g, m)
      | none, none => none
    -- Those next to it move with it.
    let group := (List.range d.spots.size).filterMap fun k => match d.spots.getD k (.thing .anonymous) with
      | .number x => if x ≤ base + openSpan && base ≤ x + openSpan then some (k, x) else none | .thing _ => none
    guard (group.all fun (_, x) => gone ≤ x + stays)
    let d := { d.anew with free := d.free.erase base, done := {} }
    return group.foldl (fun d (k, x) =>
      let new := x + stays - gone
      match d.spots.findIdx? (· == .number new) with
      | some y => d.join y k
      | none => { d with spots := d.spots.setIfInBounds k (.number new) }) d
  | _, _ => none

def Drawing.never (d : Drawing) (i : Nat) (r : Name) (u : Bool) : Drawing :=
  if d.none'.contains (i, r, u) then d else { d.touch r with none' := d.none'.insert (i, r, u) }

/-- The numbers that are drawn, and so many below and above each. -/
def Drawing.nearby (d : Drawing) (below above : Nat) : List Nat :=
  (d.spots.toList.flatMap fun | .number n => (List.range (below + above + 1)).filterMap (fun k => if below ≤ n + k then some (n + k - below) else none) | .thing _ => []).eraseDups

/-- With the numbers that come a few steps before those that are drawn: what comes how many steps after another is seen only where those
between are there. Where it takes more, nothing is said. -/
def Drawing.numbered (d : Drawing) : Drawing := (d.nearby 8 0).foldl (fun d n => (d.number n).1) d

/-- What a drawing looks up of the words, laid out so that it is found at once: the forms, what is a number, what goes to the next one, and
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

def Book.sight (b : Book) : Sight := b.foldl (init := {}) fun s e =>
  let s := if e.form.isSome then { s with forms := s.forms.insert e.name (b.flat (.word e.name)) } else s
  let s := if e.number then { s with numbers := s.numbers.insert e.name } else s
  let s := if e.successor then { s with nexts := s.nexts.insert e.name } else s
  let s := if e.order then { s with orders := s.orders.insert e.name } else s
  match e.ends with | some x => { s with ends := s.ends.insert e.name x } | none => s

def Sight.flat (b : Sight) : Target → Name × List Dif
  | .word n => (b.forms[n]?).getD (n, [])
  | .con g ds => match b.forms[g]? with | some (r, es) => (r, es ++ ds) | none => (g, ds)
  | _ => (.anonymous, [])
def Sight.numeric (b : Sight) (t : Target) : Bool := b.numbers.contains (b.flat t).1

def Sight.isWord (b : Sight) (t : Target) : Bool := match t with | .word _ | .con .. => (b.flat t).2.isEmpty | _ => false
def Sight.isNext (b : Sight) (r : Name) : Bool := b.nexts.contains r
def Sight.isOrder (b : Sight) (r : Name) : Bool := b.orders.contains r
/-- Such a line is not drawn: it is seen from the numbers themselves. -/
def Sight.isGiven (b : Sight) (r : Name) : Bool := b.isNext r || b.isOrder r
/-- The number that a successor line at `n` goes to, or comes from. -/
def beside (n : Nat) (u : Bool) : Option Nat := if u then (if n == 0 then none else some (n - 1)) else some (n + 1)

mutual
/-- Does the thing `i` fall under it? `none`: it speaks of more than lines. `sure`: also if there are more lines than are drawn. -/
partial def Sight.counts (b : Sight) (d : Drawing) (t : Target) (i : Nat) (out : List Nat) (sure : Bool := false) : Option Bool := do
  let (g, ds) := b.flat t
  let kind := match d.spots[i]? with | some (.thing r) => r == g | some (.number _) => b.numeric (.word g) | none => false
  if !kind then return false
  ds.allM (b.countsDif d · i out sure)
partial def Sight.countsDif (b : Sight) (d : Drawing) (dif : Dif) (i : Nat) (out : List Nat) (sure : Bool) : Option Bool := do
  let .mk q r u t := dif
  guard (b.ends.contains r)
  if b.isOrder r then
    let (some (.number n), .lit k) := (d.spots[i]?, t) | failure
    if sure && d.free.contains n then return false
    let hits := if (if u then k < n else n < k) then 1 else 0
    return q.bounds.1 ≤ hits && q.bounds.2.all (hits ≤ ·)
  -- Of the numbers a line goes to, where none is left to be drawn, it is seen which are not among them.
  let seen := match t with | .lit _ => d.whole.contains (i, r, u) && (d.at' i).all (fun (r', u', j) => !(r' == r && u' == u) || match d.spots[j]? with | some (.number n) => !d.free.contains n | _ => false) | _ => false
  if sure && q.bounds.2.isSome && !(q == .no && d.none'.contains (i, r, u)) && !seen then
    let some' ← (if q.bounds.1 == 0 then return false else b.countsDif d (.mk (.least q.bounds.1) r u t) i out sure)
    return some' && q.bounds.1 == 0
  let around ← if b.isNext r then do
      let some (.number n) := d.spots[i]? | failure
      match beside n u with
      | none => return q.bounds.1 == 0
      | some m => match d.spots.findIdx? (· == .number m) with
        | some j => pure #[(r, u, j)]
        -- The number beside it is not drawn: nothing but that it is a number is known of it.
        -- No line goes to it, so what has to have one is not it.
        | none => if b.isWord t then return q.bounds.1 ≤ 1 && q.bounds.2.all (1 ≤ ·) else if sure then return false else
          if (b.flat t).2.any (fun (.mk q r _ _) => 0 < q.bounds.1 && !b.isGiven r) then return q.bounds.1 == 0 else failure
    else
      let all := d.at' i
      -- Where many lines meet, as at a number, what is told by the thing it is spoken of from is looked for from there.
      if all.size ≤ 12 then pure all else
      let told : List Dif := match t with | .word _ | .con .. => (b.flat t).2 | _ => []
      let near := told.findSome? fun (.mk q r2 u2 t2) => match t2 with
        | .outer (k + 1) _ => if 0 < q.bounds.1 && !b.isGiven r2 then ((i :: out)[k]?).map (r2, u2, ·) else none
        | _ => none
      match near with
      | some (r2, u2, o) => pure ((d.at' o).filterMap fun (r', u', x) => if r' == r2 && u' == !u2 && (d.at' x).contains (r, !u, i) then some (r, u, x) else none)
      | none => pure all
  let mut hits := 0
  for (r', u', j) in around do
    if r' == r && u' == u then
      let hit ← match t with
        | .itself => some (j == i)
        | .outer k _ => some ((i :: out)[k]? == some j)
        | .lit n => some (d.spots[j]? == some (.number n))
        | .said .. => none
        | t => b.counts d t j (i :: out) sure
      if hit then hits := hits + 1
  return q.bounds.1 ≤ hits && q.bounds.2.all (hits ≤ ·)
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
  let has := (b.flat t).2
  let same (x y : Dif) := (Target.con (b.flat t).1 [x]).beq (.con (b.flat t).1 [y])
  (b.once.find? fun (r', u', k) => r == r' && u == u' && (b.flat k).2.all fun x => has.any (same x)).map (·.2.2)

mutual
/-- Is there a way to `t` on which the rules allow one thing at each line? -/
partial def Sight.sure (b : Sight) (t : Target) : Bool := match t with
  | .word _ | .con .. => (b.flat t).2.any (b.sureBy t)
  | .said .. => false
  | _ => true
partial def Sight.sureBy (b : Sight) (t : Target) : Dif → Bool
  | .mk q r u t' => 0 < q.bounds.1 && (b.isNext r || b.one.contains (r, !u) || (b.kindOf t r !u).isSome) && b.sure t'
end

/-- The things that can be `t`, found from what is known already by going along lines. -/
partial def Sight.solve (b : Sight) (t : Target) (out : List (Option Nat)) : StateM Drawing (List Nat) := do
  match t with
  | .itself => return (out.head?.bind id).toList
  | .outer k _ => return ((out[k]?).bind id).toList
  | .lit n => let (d, j) := (← get).number n; set d; return [j]
  | .said .. => return []
  | t =>
    let has := (b.flat t).2
    -- Where a way is sure by the rules, only that is taken.
    let ways := if (← get).strict then (match has.filter (b.sureBy t) with | [] => has | l => l) else has
    for .mk q r u t' in ways do
      if q.bounds.1 == 0 || b.isOrder r then continue
      let zs ← b.solve t' (none :: out)
      let mut ys : List Nat := []
      for z in zs do
        if b.isNext r then
          if let some (.number n) := (← get).spots[z]? then
            if let some m := beside n (!u) then
              let (d, j) := (← get).number m
              set d; ys := j :: ys
        else ys := ((← get).at' z).toList.filterMap (fun (r', u', y) => if r' == r && u' == !u then some y else none) ++ ys
      if ys.isEmpty then continue
      let d ← get
      let far := out.map (·.getD d.spots.size)
      let hit := (ys.filter fun y => b.counts d t y far true == some true).eraseDups
      if hit.isEmpty then continue
      if let some k := (if (← get).strict then b.kindOf t r !u else none) then
        unless d.kinds.any fun (r', u', k') => r == r' && u' == !u && k.beq k' do set { d.anew with kinds := d.kinds.push (r, !u, k) }
        return hit
      unless b.isNext r || d.steps.contains (r, !u) do set { d.anew with steps := d.steps.push (r, !u) }
      return hit
    return []

/-- Is there such a line at it already? Where each line is to have its own thing, a second one is not sent out from the same thing. -/
def Drawing.taken (d : Drawing) (i : Nat) (r : Name) (u : Bool) : Bool := (d.at' i).any fun (x, y, _) => x == r && y == u

mutual
/-- All that is looked at to see whether something is so. -/
partial def Sight.view (b : Sight) (t : Target) : List Name := match t with
  | .word _ | .con .. => let (g, ds) := b.flat t; (if b.numeric (.word g) then .anonymous else g) :: ds.flatMap b.viewDif
  | .lit _ => [.anonymous]
  | .said _ _ _ x y => b.view x ++ b.view y
  | _ => []
partial def Sight.viewDif (b : Sight) : Dif → List Name
  | .mk _ r _ t => r :: (if b.isNext r then [.anonymous] else []) ++ b.view t
end

/-- The rules laid out by the lines they give a limit to. -/
def Sight.sorted (b : Sight) (rules : List (Target × List Dif)) : Sight :=
  let lines (ds : List Dif) := (ds.filterMap fun (.mk q r u _) => if q.bounds.2.isSome then some (r, u) else none).eraseDups
  let limits : Std.HashMap (Name × Bool) (List (Nat × Target × List Dif)) := rules.zipIdx.foldr (init := {}) fun ((s, ds), k) m =>
    (lines ds).foldl (fun m x => m.insert x ((k, s, ds) :: m.getD x [])) m
  let own := rules.map fun (s, ds) => (b.view s ++ ds.flatMap b.viewDif).eraseDups
  -- Whether a line can be drawn hangs on the rules that give it a limit too.
  let views := own.map fun ns => (ns ++ ns.flatMap fun r => [true, false].flatMap fun u => (limits.getD (r, u) []).flatMap fun (_, s, _) => b.view s).eraseDups
  let shares (t : Target) : Option Name := match t with
    | .con _ es => es.findSome? fun | .mk .some r false (.con _ fs) => if fs.any (fun | .mk .some r' true (.outer 2 _) => r == r' | _ => false) then some r else none
                                    | _ => none
    | _ => none
  let fellows : Std.HashMap (Name × Bool) (List (Target × Name)) := rules.foldl (init := {}) fun m (s, ds) => ds.foldl (init := m) fun m (.mk q r u t) =>
    match shares t with | some r' => if 0 < q.bounds.1 then m.insert (r, u) ((s, r') :: m.getD (r, u) []) else m | none => m
  { b with limits, views := views.toArray, fellows }

/-- The things by what they are; numbers are under no name. -/
def Drawing.byKind (d : Drawing) (from' : Nat := 0) (m : Std.HashMap Name (Array Nat) := {}) : Std.HashMap Name (Array Nat) :=
  (List.range' from' (d.spots.size - from')).foldl (init := m) fun m i =>
    let k := match d.spots[i]? with | some (.thing n) => n | _ => .anonymous
    m.insert k ((m.getD k #[]).push i)
def Sight.places (b : Sight) (m : Std.HashMap Name (Array Nat)) (s : Target) : List Nat :=
  (m.getD (if b.numeric s then .anonymous else (b.flat s).1) #[]).toList

/-- Are as many lines there as the rules allow? Then what is asked is asked of the one that is there, and no line is added. -/
def Sight.fullAt (b : Sight) (_rules : List (Target × List Dif)) (d : Drawing) (i : Nat) (r : Name) (u : Bool) : Bool :=
  let here := ((d.at' i).filter fun (x, y, _) => x == r && y == u).size
  0 < here && (b.limits.getD (r, u) []).any fun (_, s, ds) => b.counts d s i [] == some true && ds.any fun (.mk q r' u' t) =>
    r' == r && u' == u && b.isWord t && q.bounds.2.any (· ≤ here)

/-- The one that is there already, where the rules allow no other that is such: "exactly one cell that is placed at 3". -/
def Sight.theOne (b : Sight) (_rules : List (Target × List Dif)) (d : Drawing) (i : Nat) (r : Name) (u : Bool) (t : Target) : Option Nat :=
  if b.isWord t then none else
  let has := (b.flat t).2
  let same (x y : Dif) := (Target.con (b.flat t).1 [x]).beq (.con (b.flat t).1 [y])
  (b.limits.getD (r, u) []).findSome? fun (_, s, ds) => ds.findSome? fun (.mk q r' u' t') =>
    if r' == r && u' == u && q.bounds.2 == some 1 && !b.isWord t' && (b.flat t').2.all (fun x => has.any (same x)) && b.counts d s i [] == some true then
      (d.at' i).toList.findSome? fun (x, y, j) => if x == r && y == u && b.counts d t' j [i] == some true then some j else none
    else none

/-- What a line leads to shares a third thing with where it comes from, and of its kind the rules allow that thing one only: if it is
there, it is the one. Told is also by which lines it was found. -/
def Sight.theFellow (b : Sight) (d : Drawing) (i : Nat) (out : List Nat) (r : Name) (u : Bool) (t : Target) : Option (Nat × Name × Target) :=
  if b.isWord t || d.taken i r u then none else
  (b.fellows.getD (r, u) []).findSome? fun (s, r') => do
    let k ← b.kindOf t r' true
    let [z] := (d.at' i).toList.filterMap (fun (x, y, z) => if x == r' && !y then some z else none) | none
    let j ← (d.at' z).toList.findSome? fun (x, y, j) => if x == r' && y && b.counts d t j (i :: out) true == some true then some j else none
    -- The rule may speak only of what has such a line, so it is looked at with the line drawn.
    guard (b.counts (if u then d.line r j i else d.line r i j) s i [] true == some true)
    return (j, r', k)

/-- Where the rules allow one line only and there are two, the two things they go to are one. -/
partial def Sight.settle (b : Sight) (rules : List (Target × List Dif)) (d : Drawing) (tries : Nat := 100) : Drawing := Id.run do
  if tries == 0 || d.apart then return d
  for i in List.range d.spots.size do
    let here := d.at' i
    if here.size < 2 then continue
    let (_, twice) := here.foldl (init := (({} : Std.HashSet (Name × Bool)), ([] : List (Name × Bool)))) fun (seen, twice) (r, u, _) =>
      if seen.contains (r, u) then (seen, if twice.contains (r, u) then twice else (r, u) :: twice)
      else if b.limits.contains (r, u) then (seen.insert (r, u), twice) else (seen, twice)
    if twice.isEmpty then continue
    let bound := (twice.flatMap fun x => b.limits.getD x []).toArray.qsort (·.1 < ·.1)
    for (_, s, ds) in bound do
      for .mk q r u t in ds do
        if q.bounds.2 != some 1 || !twice.contains (r, u) then continue
        let ends := here.filter fun (x, y, _) => x == r && y == u
        if ends.size < 2 || b.counts d s i [] != some true then continue
        let ends := if b.isWord t then ends else ends.filter fun (_, _, j) => b.counts d t j [i] == some true
        if let x :: ys := ends.toList then
          if let some d' := ys.findSome? fun y => d.unify x.2.2 y.2.2 then return b.settle rules d' (tries - 1)
  return d

mutual
/-- Is it told of by something outside of it? -/
partial def Target.tiedOut (deep : Nat := 0) : Target → Bool
  | .outer k _ => deep ≤ k
  | .said .. => true
  | .con _ ds => ds.any (Dif.tiedOut (deep + 1))
  | _ => false
partial def Dif.tiedOut (deep : Nat) : Dif → Bool
  | .mk _ _ _ t => t.tiedOut deep
end

/-- How many numbers come before what is told of. -/
partial def Sight.above (b : Sight) (t : Target) : Nat :=
  ((b.flat t).2.filterMap fun (.mk q r u t) => if u && b.isNext r && 0 < q.bounds.1 then some (1 + b.above t) else none).foldl max 0

/-- A number to begin with for what is told of: the least that comes before and after what it is told to. -/
partial def Sight.least (b : Sight) (t : Target) : Nat :=
  let (above, told) := (b.above t, (b.flat t).2.filter fun (.mk _ r _ _) => b.isOrder r)
  let most := (told.filterMap fun (.mk _ _ _ t) => match t with | .lit k => some k | _ => none).foldl max 0
  let fits (n : Nat) := told.all fun e => b.countsDif { spots := #[.number n], lines := #[#[]] } e 0 [] false == some true
  ((List.range (most + 2)).find? fun n => above ≤ n && fits n).getD above
/-- Any number, or the least where it is told how it stands to others. -/
def Sight.anyFor (b : Sight) (d : Drawing) (t : Target) : Drawing × Nat :=
  if (b.flat t).2.any fun (.mk _ r _ _) => b.isOrder r then d.number (b.least t) else d.any (b.above t)

/-- Draw the thing `i` with what is told of it. `grown`: this is to be one case of many, so what is there already may be taken for
what is told of, and a number that is left open may be any. -/
partial def Sight.draw (b : Sight) (t : Target) (i : Nat) (out : List Nat) (d : Drawing) (grown fresh : Bool := false) (rules : List (Target × List Dif) := []) : Option Drawing :=
  let (plain, told) := (b.flat t).2.partition fun (.mk q _ _ t) => q == .some && b.isWord t
  -- Numbers that are told outright come first: the rest can speak of them.
  let (exact, told) := told.partition fun | .mk _ _ _ (.lit _) => true | _ => false
  -- How many numbers there are is told last: those that are told of count among them.
  let (counted, told) := told.partition fun (.mk q _ _ t) => 0 < q.bounds.1 && b.isWord t && b.numeric t
  let lacks := (b.flat t).2.filter fun (.mk q _ _ t) => q == .no && !b.isWord t
  (exact ++ told ++ counted ++ plain).foldlM (init := d) fun d (.mk q r u t) => do
    guard (b.ends.contains r)
    if b.isOrder r then
      guard (b.countsDif d (.mk q r u t) i out false == some true)
      return d
    let join (d : Drawing) (j : Nat) := if u then d.line r j i else d.line r i j
    match q.bounds.1, t with
    | 0, _ => return if q == .no && b.isWord t then d.never i r u else d
    | _, .itself => return d.line r i i
    | _, .outer k _ => return join d (← (i :: out)[k]?)
    | _, .lit n => let (d, j) := d.number n; return join d j
    | _, .said .. => none
    | n, t =>
      -- What is told as an exact number may be drawn already. A number that is only told of is found when the drawing is filled.
      if b.numeric t then
        if !grown then return d
        if b.isNext r then
          -- The number before it is there of itself; what else is told of that one is drawn.
          if !u then return d
          let some (.number n) := d.spots[i]? | return d
          let some m := beside n u | none
          if b.isWord t then return d
          let (d, j) := d.number m
          return ← b.draw t j (i :: out) d grown fresh rules
        if b.isWord t then
          if n ≤ ((d.at' i).filter fun (r', u', _) => r' == r && u' == u).size then return d
          let (d, j) := if fresh then d.any else d.number 0
          return join d j
        let (ys, d') := (b.solve t (some i :: out.map some)).run d
        -- Not one that it is told to go to in no case: then it is one that is not there yet.
        let barred (d : Drawing) (y : Nat) := lacks.any fun (.mk _ r' u' t') => r == r' && u == u' && b.counts d t' y (i :: out) == some true
        let free := ys.filter (!barred d' ·)
        if let [y] := free then return join d' y
        let (d, j) := if fresh || (free.isEmpty && !ys.isEmpty) then b.anyFor d t else d.number (b.least t)
        return ← b.draw t j (i :: out) (join d j) grown fresh rules
      if grown && n == 1 then
        let (ys, d') := (b.solve t (some i :: out.map some)).run d
        -- Not one that has gone elsewhere already.
        if let [y] := ys then if !b.fullAt rules d y r !u && !(fresh && u && d.taken y r !u) then return join d' y
      let here := (d.at' i).filter fun (r', u', _) => r' == r && u' == u
      if q == .some && b.isWord t && !here.isEmpty then return d
      guard (n ≤ here.size + 8)
      -- What is there counts if it may be what is told of; as one case of many, only if it is that already.
      let there := if q.bounds.2.isSome || b.isWord t then here.size
        else if grown then (here.filter fun (_, _, j) => b.counts d t j (i :: out) == some true).size else 0
      (List.range (n - there)).foldlM (init := d) fun d _ => do
        let (d, j) := d.add (.thing (b.flat t).1)
        b.draw t j (i :: out) (join d j) grown fresh rules

/-- Have the differentia hold of `i`, if there is one way only: the thing the line goes to is found, or there is one already, of which what
the differentia asks is asked in turn. `must`: `i` is the only one it can hold of, so the line is drawn also where there is one already. -/
partial def Sight.ask (b : Sight) (dif : Dif) (i : Nat) (out : List Nat) (rules : List (Target × List Dif) := []) (fresh : Bool := false) (must : Bool := false) : StateM Drawing Unit := do
  let .mk q r u t := dif
  let d ← get
  let must := must && !d.apart
  if q == .no && b.isWord t then set (d.never i r u); return
  -- "No state that does not count it is shown as it": of each that is there, what it would have to lack is asked.
  if q == .no then
    for (r', u', y) in d.at' i do
      if r' == r && u' == u then
        let open' := (b.flat t).2.filter fun e => b.countsDif d e y (i :: out) true != some true
        if let [.mk .no r2 u2 t2] := open' then b.ask (.mk .some r2 u2 t2) y (i :: out) rules fresh
        else if open'.isEmpty then
          if let [.mk .no r2 u2 t2] := (b.flat t).2.filter fun (.mk q ..) => q == .no then b.ask (.mk .some r2 u2 t2) y (i :: out) rules fresh
  if q.bounds.1 == 0 || b.isOrder r then return
  if b.isNext r then
    -- What is asked of the number beside it.
    if let (true, some (.number n)) := (must, d.spots[i]?) then
      if let some m := beside n u then
        if (match t with | .con .. => !b.isWord t | _ => false) then
          let (d', y) := d.number m
          set d'
          for e in (b.flat t).2 do b.ask e y (i :: out) rules fresh true
    return
  if b.countsDif d (.mk (.least q.bounds.1) r u t) i out true == some true then return
  if let some y := b.theOne rules d i r u t then
    unless d.steps.contains (r, u) do set { d.anew with steps := d.steps.push (r, u) }
    for e in (b.flat t).2 do b.ask e y (i :: out) rules fresh true
    return
  if let some (y, r', k) := b.theFellow d i out r u t then
    let d := if d.steps.contains (r', false) then d else { d.anew with steps := d.steps.push (r', false) }
    let d := if d.kinds.any fun (x, y, k') => x == r' && y && k.beq k' then d else { d.anew with kinds := d.kinds.push (r', true, k) }
    set (if u then d.line r y i else d.line r i y)
    return
  let told := match t with | .word _ | .con .. => false | _ => !d.apart
  let (ys, d') := if !told && b.fullAt rules d i r u then ([], d) else (b.solve t (some i :: out.map some)).run d
  if let [y] := ys then if must || (!b.fullAt rules d y r !u && !(fresh && u && d.taken y r !u)) then
    set (if u then d'.line r y i else d'.line r i y)
    return
  -- The one that is there is the one asked for only where the rules allow no other.
  if (match t with | .word _ | .con .. => !b.isWord t | _ => false) && b.fullAt rules d i r u then
    if let [(_, _, y)] := ((d.at' i).filter fun (r', u', _) => r' == r && u' == u).toList then
      unless d.steps.contains (r, u) do set { d.anew with steps := d.steps.push (r, u) }
      for e in (b.flat t).2 do b.ask e y (i :: out) rules fresh true

/-- Draw what follows by the rules, as far as each time only one thing is left that a line can go to. Nothing new is thought up:
a thing that is not there yet is not made. -/
partial def Sight.fill (b : Sight) (rules : List (Target × List Dif)) (d : Drawing) (tries : Nat := 400) (fresh : Bool := false) : Drawing := Id.run do
  let start := d
  let mut d := d
  let mut changed := false
  let mut (kinds, seen) := (d.byKind, d.spots.size)
  for ((s, ds), k) in rules.zipIdx do
    if seen != d.spots.size then
      kinds := d.byKind seen kinds
      seen := d.spots.size
    let last := d.looked.getD k 0
    if let some ns := b.views[k]? then if 0 < last && d.base ≤ last && ns.all (d.changed.getD · 0 ≤ last) then continue
    d := { d with looked := d.looked.insert k d.clock }
    for i in b.places kinds s do
      if d.done.contains (k, i) then continue
      unless b.counts d s i [] true == some true do continue
      for dif in ds do d := ((b.ask dif i [] rules fresh).run d).2
      for .mk q r u t in ds do
        if let some most := q.bounds.2 then
          if 0 < most && b.isWord t && most ≤ ((d.at' i).filter fun (r', u', _) => r' == r && u' == u).size && !d.whole.contains (i, r, u) then d := { d.touch r with whole := d.whole.insert (i, r, u) }
      -- Where a number may still come, it is looked again whether as many are there as may be: only then is it seen which are not.
      if ds.all fun (.mk q r u t) => if q.bounds.1 == 0 then (if q == .no then b.isWord t && d.none'.contains (i, r, u) else !(b.isWord t && b.numeric t && !u) || d.whole.contains (i, r, u))
        else b.isGiven r || b.countsDif d (.mk (.least q.bounds.1) r u t) i [] true == some true then d := { d with done := d.done.insert (k, i) }
  d := b.settle rules d
  let size (d : Drawing) := d.whole.size + d.none'.size + d.spots.size + d.lines.foldl (· + ·.size) 0
  changed := size d != size start
  return if changed && 0 < tries then b.fill rules d (tries - 1) fresh else d

/-- A law asks for a thing at a line of which there is at most one, there is no such line yet, and the thing is told by what it is itself:
then there is no choice, and it is drawn. One that is told by where it stands is looked for among those that are there, not made. -/
partial def Sight.fillMaking (b : Sight) (rules : List (Target × List Dif)) (d : Drawing) (tries : Nat := 60) : Drawing :=
  let d := b.fill rules d
  if tries == 0 then d else
  -- What may turn out to be one that comes by another way is made last.
  let made := [false, true].findSome? fun late => rules.findSome? fun (s, ds) => (List.range d.spots.size).findSome? fun i => do
    guard (ds.any fun (.mk q r u t) => q == .some && !b.isWord t && !t.tiedOut && b.one.contains (r, u) && !b.numeric t && !d.taken i r u)
    guard (b.counts d s i [] true == some true)
    ds.findSome? fun (.mk q r u t) => do
      guard (q == .some && !b.isWord t && !t.tiedOut && b.one.contains (r, u) && !b.numeric t && !d.taken i r u && !d.none'.contains (i, r, u))
      guard (b.fellows.contains (r, u) == late)
      guard ((match t with | .con .. => true | _ => false) == true)
      let (d', j) := d.add (.thing (b.flat t).1)
      b.draw t j [i] (if u then d'.line r j i else d'.line r i j) (rules := rules)
  match made with | some d => b.fillMaking rules d (tries - 1) | none => d

def Sight.numericEnd (b : Sight) (r : Name) (u : Bool) : Bool :=
  !u && (b.ends[r]?).any fun (_, y) => b.numeric (.word y)

mutual
/-- Is a thing of this kind for what it does not have? -/
partial def Sight.lacking (b : Sight) (t : Target) : Bool := match t with
  | .word _ | .con .. => (b.flat t).2.any b.lackingDif
  | _ => false
partial def Sight.lackingDif (b : Sight) : Dif → Bool
  | .mk q _ _ t => (q == .no && b.isWord t && !b.numeric t) || b.lacking t
end

/-- All that is before `i` along a line, or after it. -/
partial def Drawing.along (d : Drawing) (r : Name) (u : Bool) (i : Nat) (seen : List Nat := []) : List Nat :=
  if seen.contains i then seen else
  (d.at' i).foldl (fun s (r', u', j) => if r' == r && u' == u then d.along r u j s else s) (i :: seen)

/-- Is there something at `i` that a rule has none of? -/
def Sight.barred (b : Sight) (rules : List (Target × List Dif)) (d : Drawing) (i : Nat) : Bool :=
  rules.any fun (s, ds) => (ds.any fun (.mk q ..) => q == .no) && b.counts d s i [] == some true &&
    ds.any fun x => (match x with | .mk .no .. => true | _ => false) && b.countsDif d x i [] false == some false

/-- A rule for what has none of something asks for a place that another has already: then this one does have some. It is given the first
that is free and is not in a row with it. -/
def Sight.joined (b : Sight) (rules : List (Target × List Dif)) (d : Drawing) : Option Drawing :=
  let spots := List.range d.spots.size
  rules.findSome? fun (s, ds) => do
    guard (b.lacking s)
    spots.findSome? fun i => do
      guard (b.counts d s i [] == some true)
      guard (ds.any fun (.mk q r u t) => 0 < q.bounds.1 && !b.isGiven r && !b.numericEnd r u &&
        b.countsDif d (.mk (.least q.bounds.1) r u t) i [] false == some false &&
        (match (b.solve t [some i]).run d with | ([y], _) => b.fullAt rules d y r !u | _ => false))
      (b.flat s).2.findSome? fun (.mk q r u t) => do
        guard (q == .no && b.isWord t && !b.numeric t && !d.none'.contains (i, r, u))
        let row := d.along r (!u) i
        let j ← spots.find? fun j => !row.contains j && !d.none'.contains (j, r, !u) && !b.fullAt rules d j r !u && !d.taken j r !u &&
          b.counts d t j [i] == some true && !b.barred rules (if u then d.line r j i else d.line r i j) j
        return if u then d.line r j i else d.line r i j

mutual
/-- Fill a drawing, and where a rule asks for something that nothing tells of, make it up: first by what holds as long as there is no
more than is drawn, then a new thing, then a number. What comes out is one case of many; it has to be looked at whether the rules hold. -/
partial def Sight.grow (b : Sight) (rules : List (Target × List Dif)) (d : Drawing) (tries : Nat := 200) (fresh : Bool := false) (most : Nat := 150) : Drawing := Id.run do
  let d := b.fill rules d (fresh := fresh)
  if tries == 0 || most < d.spots.size then return d
  let kinds := d.byKind
  -- What a rule still asks for, and of what. A rule for what has none of something waits until all else is drawn: till then there may be one.
  let asked (late : Bool) := rules.zipIdx.flatMap fun ((s, ds), k) => if (b.lacking s) != late then [] else
    ((b.places kinds s).filter fun i => !d.done.contains (k, i) && b.counts d s i [] == some true).flatMap fun i =>
    (ds.filter fun (.mk q r u t) => 0 < q.bounds.1 && !b.isGiven r && b.countsDif d (.mk (.least q.bounds.1) r u t) i [] false == some false).map (i, ·)
  let first := asked false
  if let some d := b.growOn rules d first tries fresh false most then return d
  let late := asked true
  -- What is told to have none comes before what has none as yet.
  let sure (i : Nat) := rules.any fun (s, _) => b.lacking s && b.counts d s i [] == some true &&
    (b.flat s).2.any fun (.mk q r u t) => q == .no && b.isWord t && !b.numeric t && d.none'.contains (i, r, u)
  let (told, open') := late.partition fun (i, _) => sure i
  if let some d := b.growOn rules d told tries fresh false most then return d
  if let some d := b.joined rules d then return b.grow rules d (tries - 1) fresh most
  return (b.growOn rules d (first ++ told ++ open') tries fresh (most := most)).getD d
/-- The next step for what is asked for, and what comes after it. -/
partial def Sight.growOn (b : Sight) (rules : List (Target × List Dif)) (d : Drawing) (open' : List (Nat × Dif)) (tries : Nat) (fresh : Bool) (numbers : Bool := true) (most : Nat := 150) : Option Drawing := Id.run do
  let one (d : Drawing) (i : Nat) (r : Name) (u : Bool) (t : Target) : Option Drawing :=
    match (b.solve t [some i]).run d with
    | ([y], e) => if b.fullAt rules d y r !u || (fresh && u && d.taken y r !u) then none else return if u then e.line r y i else e.line r i y
    | _ => none
  let found (numbers : Bool) : Option Drawing := open'.findSome? fun (i, .mk _ r u t) => do
    guard (b.numericEnd r u == numbers && !b.fullAt rules d i r u)
    one d i r u t
  -- All that was seen to be asked for is drawn before it is looked again; what was met on the way is left out.
  let still (d : Drawing) (i : Nat) : Dif → Bool := fun (.mk q r u t) => b.countsDif d (.mk (.least q.bounds.1) r u t) i [] false == some false
  let mut e := d
  let mut left := tries
  for (i, dif) in open' do
    let .mk _ r u t := dif
    if 0 < left && !b.numericEnd r u && still e i dif && !b.fullAt rules e i r u && (b.theOne rules e i r u t).isNone then
      if let some e' := one e i r u t then
        e := e'
        left := left - 1
  if left < tries then return some (b.grow rules e left fresh most)
  let plain := open'.filter fun (_, .mk _ _ _ t) => b.isWord t
  let full := b.fullAt rules d
  -- What another rule settles is left to that rule: a new thing is drawn for it only where nothing else is left to draw.
  -- What is asked of the one that is there is asked of that one itself.
  let within := open'.flatMap fun (i, .mk _ r u t) => match b.theOne rules d i r u t with
    | some y => ((b.flat t).2.filter fun (.mk q ..) => 0 < q.bounds.1).map (y, ·)
    | none => []
  let settled (i : Nat) : Dif → Bool := fun (.mk _ r u t) => b.isWord t && (open' ++ within).any fun (j, .mk _ r' u' t') => i == j && r == r' && u == u' && !b.isWord t'
  for some' in [plain.filter fun (i, d) => !settled i d, open'] do
    for (i, dif) in some' do
      let .mk _ r u t := dif
      if 0 < left && !b.numeric t && (match t with | .word _ | .con .. => true | _ => false) && still e i dif && !b.fullAt rules e i r u && (b.theOne rules e i r u t).isNone then
        -- `fresh`: each line has its own thing at the end, so that what differs can differ.
        let there := if b.isWord t && !fresh then (e.at' i).find? fun (_, _, j) => e.spots[j]? == some (.thing (b.flat t).1) else none
        let next := match there with
          | some (_, _, j) => some (if u then e.line r j i else e.line r i j)
          | none => (if left < tries then one e i r u t else none).orElse fun _ =>
            let (d', j) := e.add (.thing (b.flat t).1)
            b.draw t j [i] (if u then d'.line r j i else d'.line r i j) true (rules := rules)
        if let some e' := next then
          e := e'
          left := left - 1
    if left < tries then return some (b.grow rules e left fresh most)
  -- What is asked of the one that is there.
  for (i, dif) in open' do
    let .mk _ r u t := dif
    if full i r u || (b.theOne rules d i r u t).isSome then
      let d' := ((b.ask dif i [] rules fresh).run d).2
      if d'.lines != d.lines then return some (b.grow rules d' (tries - 1) fresh most)
  -- A number is chosen only when nothing else is left to draw.
  unless numbers do return none
  if let some d := found true then return some (b.grow rules d (tries - 1) fresh most)
  -- A number that a rule would tell, if only those before it were there, waits for them: it is tried with any number for each.
  let mut tried := d
  for (i, .mk _ r u t) in open' do
    if b.numericEnd r u && !tried.taken i r u then
      let (d', j) := tried.any
      tried := d'.line r i j
  let telling := rules.filterMap fun (s, ds) =>
    let rs := ds.filterMap fun (.mk q r u t) => if 0 < q.bounds.1 && !u && !b.isWord t && b.numericEnd r u then some r else none
    if rs.isEmpty then none else some (s, rs)
  let waits (i : Nat) (r : Name) : Bool := telling.any fun (s, rs) => rs.contains r && b.counts tried s i [] == some true
  let free := plain.filter fun (i, .mk _ r _ t) => b.numeric t && !waits i r
  let mut told := d
  for (i, .mk _ r u t) in (if free.isEmpty then plain else free) do
    -- A number that another rule settles is left to that rule.
    if b.numeric t && !(open' ++ within).any (fun (j, .mk _ r' _ t') => i == j && r == r' && !b.isWord t') && !told.taken i r u then
      let (d', j) := if fresh then told.any else told.number 0
      told := d'.line r i j
  if told.lines != d.lines then return some (b.grow rules told (tries - 1) fresh most)
  -- Last, a number of which more is asked: the one that is there or any, with what is asked of it.
  for (i, .mk _ r u t) in open' do
    if b.numericEnd r u && !b.isWord t && (match t with | .con .. => true | _ => false) then
      let (d', j) := match (d.at' i).find? fun (r', u', _) => r' == r && u' == u with
        | some (_, _, j) => (d, j)
        | none => if fresh then b.anyFor d t else d.number (b.least t)
      if let some d' := b.draw t j [i] (d'.line r i j) true (rules := rules) then
        if d'.lines != d.lines then return some (b.grow rules d' (tries - 1) fresh most)
  return none
end

/-- The entries that say what a word is, without the texts and the rules of the grammar: all that a drawing asks for. -/
def Book.bare (b : Book) : Book := b.filter fun e => e.form.isSome || e.ends.isSome || e.number || e.successor || e.order

def Book.isWord (b : Book) (t : Target) : Bool := match t with | .word _ | .con .. => (b.flat t).2.isEmpty | _ => false
def Book.isNext (b : Book) (r : Name) : Bool := (b.find? (·.name == r)).any (·.successor)
def Book.isOrder (b : Book) (r : Name) : Bool := (b.find? (·.name == r)).any (·.order)
def Book.isGiven (b : Book) (r : Name) : Bool := (b.find? (·.name == r)).any fun e => e.successor || e.order

mutual
/-- Every word that has a form is put in the place of what it stands for, all the way down. -/
partial def Book.deep (b : Book) : Target → Target
  | .word n => match b.flat (.word n) with | (g, []) => .word g | (g, ds) => .con g (ds.map b.deepDif)
  | .con g ds => let (g, ds) := b.flat (.con g ds); .con g (ds.map b.deepDif)
  | t => t
partial def Book.deepDif (b : Book) : Dif → Dif
  | .mk q r u t => .mk q r u (b.deep t)
end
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
  let ends := b.flatMap fun e => match e.ends with | some (x, y) => #[x, y] | none => #[]
  b.filter fun e => e.ends.isSome || e.number || e.successor || e.order || (e.form.isSome && ends.contains e.name)

/-- One drawing with a thing of each concept, the first of them first: the ends of each line are of the concepts the morphism goes
between, and by counting each thing falls under its concept. `sight` and `rules` are those of the words written out: looked up once, not at every turn and not for every drawing. -/
def Book.drawingBy (b : Book) (sight : Sight) (ss : List Target) (rules : List (Target × List Dif)) (grown fresh : Bool := false) (steps : Nat := 200) (apart : Bool := false) : Option Drawing := do
  guard (!ss.any b.numeric)
  let ss := ss.map b.deep
  let one (r : Name) (u : Bool) := rules.any fun (_, ds) => ds.any fun (.mk q r' u' t) => r == r' && u == u' && b.isWord t && q.bounds.2 == some 1
  let ss := ss.map (Target.joined one)
  let most : List (Name × Bool × Target) := rules.flatMap fun ((_, ds) : Target × List Dif) => ds.filterMap fun ((.mk q r u t) : Dif) => if q.bounds.2 == some 1 then some (r, u, t) else none
  let plain : List (Name × Bool) := most.filterMap fun (r, u, t) => if sight.isWord t then some (r, u) else none
  let b : Sight := { sight with
    one := Std.HashSet.ofList plain
    once := (most.filter fun (_, _, t) => !sight.isWord t && (match t with | .word _ | .con .. => true | _ => false)).toArray }
  -- What is told to be lacking works like a rule for that one thing.
  let rules := rules ++ ss.filterMap fun s =>
    let (g, ds) := b.flat s
    let (lack, has) := ds.partition fun (.mk q _ _ t) => q == .no && !b.isWord t
    if lack.isEmpty then none else some (.con g has, lack)
  let b := b.sorted rules
  let (d, own) ← ss.foldlM (init := (({ apart, strict := !grown } : Drawing), ([] : List (Target × Nat)))) fun (d, own) s => do
    let (d, i) := d.add (.thing (b.flat s).1)
    return (← b.draw s i [] d grown fresh rules, (s, i) :: own)
  let d := if grown then b.grow rules d steps fresh (2000 + 2 * d.spots.size) else b.fillMaking rules d
  -- A number that is not told of stands for all others.
  let most := d.spots.foldl (fun m s => match s with | .number n => max m n | .thing _ => m) 0
  let (d, _) := d.add (.number (most + 1))
  let ends ← (List.range d.spots.size).allM fun i => (d.at' i).toList.allM fun (r, u, j) => do
    if u then return true
    let (x, y) ← b.ends[r]?
    return (← b.counts d (.word x) i []) && (← b.counts d (.word y) j [])
  guard (ends && (← own.allM fun (s, i) => b.counts d.numbered s i []))
  return d

def Book.drawingOf (b : Book) (ss : List Target) (rules : List (Target × List Dif) := []) (grown fresh : Bool := false) (steps : Nat := 200) (apart : Bool := false) : Option Drawing :=
  b.drawingBy b.roots.sight ss (rules.map fun (s, ds) => (b.deep s, ds.map b.deepDif)) grown fresh steps apart

def Book.drawing (b : Book) (s : Target) (rules : List (Target × List Dif) := []) (grown fresh : Bool := false) (steps : Nat := 200) (apart : Bool := false) : Option (Drawing × Nat) :=
  (b.bare.drawingOf [s] rules grown fresh steps apart).map (·, 0)

/-- What to draw for a thing that is `s` and not `t`. -/
def Book.denying (b : Book) (s t : Target) (denied : Bool := false) : List Target :=
  if denied then [s] else s :: ((b.flat t).2.flatMap Dif.denials).map fun d => match s with
    | .word g => .con g [d] | .con g ds => .con g (ds ++ [d]) | t => t

/-- Is there a drawing in which a thing is `s` and not `t`, and what is laid down holds? `true` settles it; `false` says nothing. -/
def Book.caseApart (b : Book) (s t : Target) (laid : Drawing → Option Bool := fun _ => some true) (rules : List (Target × List Dif) := []) (plain : Bool := false) : Option Drawing :=
  let b := b.bare
  (if plain then [s] else b.denying s t).findSome? fun x => (if plain then [false] else [false, true]).findSome? fun fresh =>
    (b.drawing x rules (grown := true) (fresh := fresh)).bind fun (d, i) => do if !(← b.sight.counts d t i []) && (← laid d) then some d else none

def Book.drawnApart (b : Book) (s t : Target) (laid : Drawing → Option Bool := fun _ => some true) (rules : List (Target × List Dif) := []) (plain : Bool := false) : Bool :=
  (b.caseApart s t laid rules plain).isSome

def Dif.speaks : Dif → Bool
  | .mk (.least _) _ _ (.said ..) | .mk (.just _) _ _ (.said ..) => true
  | _ => false

/-- A word that speaks a certain sentence is a record: the text that stands here is the thing itself. -/
def Book.written (b : Book) (n : Name) : Bool := ((b.find? (·.name == n)).bind (·.record)).isSome

/-- What a record is spoken of by, for a form that speaks a certain sentence. -/
def Book.recordOf (b : Book) (g : Name) (ds : List Dif) : Option (Name × List Dif) :=
  let (_, es) := b.flat (.con g ds)
  match es.filter Dif.speaks with
  | [] => none
  | es => some ((b.openCon g []).1, (b.openCon g es).2.filter Dif.speaks)

/-- The records that the word is not built on by its genus. -/
def Book.others (b : Book) (n : Name) : Array Name :=
  let own := b.above n
  b.filterMap fun e => if e.record.isSome && !own.contains e.name then some e.name else none

/-- The words to write out in a proof about `n`. A record that it only points at stays folded: it was looked at when it was made. -/
def opened (n : Name) : CommandElabM (Array Name) := do
  let env ← getEnv
  let b : Book := entries.getState env
  let ws := words.getState env
  let texts := b.others n
  return ((reach env (ws.filter fun w => !texts.contains w) n).toArray).push n

/-- Is `goal` provable for all things, by what the word and the words it reaches are? -/
def always (e : Entry) (goal : Array Ident → CommandElabM Term) : CommandElabM Bool := do
  let ws := (← opened e.name).map (mkCIdent ·)
  let k := (← getConstInfo e.name).type.getNumHeadForalls
  let xs := (List.range k).toArray.map fun i => mkIdent (.mkSimple s!"x{i}")
  let all ← xs.foldrM (fun x b => `(∀ $x:ident, $b)) (← goal xs)
  attempt (← `(example : $all := by intros; (try simp only [$[$ws:ident],*] at *) <;> grind))

/-- Does the word say nothing?
A concept: its differentia follows from its genus. A relation: it holds between any two things.
A word of one place over a type of its own (`number`) is that type, which is what it says; over any type it says nothing. -/
def saysNothing (e : Entry) : CommandElabM Bool := do
  match e.form with
  | some (g, _ :: _) =>
    if Book.drawnApart (entries.getState (← getEnv)) (.word g) (.word e.name) then return false
    always e fun xs => `($(mkCIdent g) $xs* → $(mkCIdent e.name) $xs*)
  | some (_, []) => return false
  | none =>
    if (← getConstInfo e.name).type.getNumHeadForalls < 2 then return false
    always e fun xs => `(@$(mkCIdent e.name) $xs*)

/-- Does the word hold of nothing at all, as when its differentia go against each other? -/
def neverHolds (e : Entry) : CommandElabM Bool := do
  if e.form.isSome && (Book.drawing (entries.getState (← getEnv)) (.word e.name)).isSome then return false
  always e fun xs => `(¬ @$(mkCIdent e.name) $xs*)

/-- A word is no surer than the words it reaches, so the warning goes on to every word built on an empty one. -/
def warnEmpty (e : Entry) : CommandElabM Unit := do
  let t := (← getConstInfo e.name).type
  if t.isForall && t.getForallBody.isProp then
    let code ← if ← saysNothing e then pure (some "says_nothing")
      else if ← neverHolds e then pure (some "never_holds") else pure none
    -- Nothing can be such a thing, or the differentia adds nothing to the genus: the word is refused.
    if code == some "never_holds" || (code.isSome && e.form.isSome) then
      throwError "[FAIL] word:{e.name} / code:{code.get!}"
    if let some c := code then
      modifyEnv (emptyWords.addEntry · e.name)
      logWarning m!"[WARN] word:{e.name} / code:{c}"
  let env ← getEnv
  let far := reach env (words.getState env) e.name
  let hit := (emptyWords.getState env).filter far.contains
  unless hit.isEmpty do logWarning m!"[WARN] word:{e.name} / code:built_on_empty / reaches:{hit}"

mutual
/-- The links a target speaks with, the words in it written out. -/
partial def Book.morphismsOf (b : Book) : Target → List Name
  | .word n => if b.written n then [n] else match b.form? n with
    | some (g, ds) => b.morphismsOf (.word g) ++ ds.flatMap b.morphismsIn
    | none => []
  | .con g ds => b.morphismsOf (.word g) ++ ds.flatMap b.morphismsIn
  | .said _ _ _ s t => b.morphismsOf s ++ b.morphismsOf t
  | _ => []
partial def Book.morphismsIn (b : Book) : Dif → List Name
  | .mk _ r _ t => r :: b.morphismsOf t
end

/-- The first genus above a word, and what the word is told apart by: its links and the sentences it speaks of. -/
partial def Book.root (b : Book) (n : Name) : Name := match b.form? n with
  | some (g, _) => b.root g
  | none => n

/-- What each word with a form is told apart by: the first genus above it, its morphisms, the records it points at, and the
sentences it speaks of. -/
initialize marksOf : SimplePersistentEnvExtension (Name × Name × Array Name) (Std.HashMap Name (Name × Array Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (n, d) => m.insert n d
    addImportedFn := fun a => a.foldl (fun m l => l.foldl (fun m (n, d) => m.insert n d) m) {} }

/-- An earlier word that is proved to hold of the same things. Only words with one genus above them and the same links and
sentences can be the same. -/
def sameByProof (e : Entry) : CommandElabM (Option Name) := do
  let some (g, ds) := e.form | return none
  let env ← getEnv
  let b : Book := entries.getState env
  let others := b.others e.name
  let said := (saidOnce.getState env).map (·.2)
  let far := (reach env ((words.getState env).filter (!others.contains ·) ++ said) e.name).toArray.filter said.contains
  let near := b.morphismsOf (.word g) ++ ds.flatMap b.morphismsIn
  let mine := (b.root e.name, (near.toArray ++ far).qsort Name.lt |>.toList.eraseDups.toArray)
  modifyEnv (marksOf.addEntry · (e.name, mine))
  for o in b do
    if o.name != e.name && (marksOf.getState env)[o.name]? == some mine then
      let pairs := [(Target.word e.name, Target.word o.name), (.word o.name, .word e.name)]
      -- First what is quick, both ways.
      if [true, false].any fun plain => pairs.any fun (s, t) => b.drawnApart s t (plain := plain) then continue
      let ids := ((← opened e.name) ++ (← opened o.name)).toList.eraseDups.toArray.map (mkCIdent ·)
      if ← attempt (← `(example : ∀ x, $(mkCIdent e.name) x ↔ $(mkCIdent o.name) x := by
          intro x; simp only [$[$ids:ident],*] <;> grind)) then return some o.name
  return none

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

/-- Make the word; an error leaves the environment as it was. -/
def make (e : Entry) (cmd : Syntax) : CommandElabM Unit := do
  let env ← getEnv
  let e := if e.text.isNone then { e with text := inLexicon env e.name } else e
  if let some t := e.text then newText e.name (match t with
    | .noun t => [t] | .mark t => [t] | .rule _ => [] | .relation y n o => [y, n] ++ (o.map fun (a, b) => [a, b]).getD [])
  let sofar : Book := entries.getState (← getEnv)
  let e := { e with record := e.form.bind fun (g, ds) => sofar.recordOf g ds }
  let before ← getEnv
  let errors := (← get).messages.hasErrors
  if let some (g, ds) := e.form then
    let known : Book := entries.getState before
    if let some d := known.digest (digests.getState before) g ds then modifyEnv (digests.addEntry · (e.name, d))
  elabCommand cmd
  if (words.getState (← getEnv)).contains e.name then
    modifyEnv (entries.addEntry · e)
    let b : Book := entries.getState (← getEnv)
    if let some (g, ds) := e.form then
      if let .error m := b.tell g ds then setEnv before; throwError "[FAIL] word:{e.name} / code:{m}"
    if e.text.isSome then
      if let some (n, m) := b.broken e then
        setEnv before; throwError "[FAIL] word:{e.name} / code:breaks_earlier_word / of:{n} / code_there:{m}"
    try
      warnEmpty e
      if let some n ← sameByProof e then throwError "[FAIL] word:{e.name} / code:same_by_proof / as:{n}"
    catch x => setEnv before; throw x
  else unless errors do setEnv before

def fresh (i : Ident) : CommandElabM Name := return (← getCurrNamespace) ++ i.getId

/-- The text of a word from what is written after its name. -/
def textOf (n : Name) (ts : Array (TSyntax `str)) (a b : Option (TSyntax `str)) : CommandElabM (Option Text) := do
  let ts := ts.toList.map (·.getString)
  let flip := match a, b with | some a, some b => some (a.getString, b.getString) | _, _ => none
  newText n (ts ++ (flip.map fun (a, b) => [a, b]).getD [])
  match ts, flip with
  | [], none => return none
  | [t], none => return some (.noun t)
  | [y, m], o => return some (.relation y m o)
  | _, _ => throwError "[FAIL] word:{n} / code:text_malformed"

/-- The words of Lean a value is made of. Types and instances are left out: they are how Lean finds the word. -/
partial def leanWords (e : Expr) : MetaM (Array String) := do
  let e := e.consumeMData
  if let some e' := e.etaExpandedStrict? then return ← leanWords e'
  match e with
  | .lam n t b i => withLocalDecl n i t fun x => leanWords (b.instantiate1 x)
  | .forallE n t b i => do
    let a ← if (← isProp t) then leanWords t else pure #[]
    let c ← withLocalDecl n i t fun x => leanWords (b.instantiate1 x)
    return #[if b.hasLooseBVars then "∀" else "→"] ++ a ++ c
  | .app .. => do
    let info ← getFunInfo e.getAppFn
    let mut r ← leanWords e.getAppFn
    -- `object n` and `morphism n` are one word: the number only tells the open words apart.
    if e.getAppFn.isConstOf ``object || e.getAppFn.isConstOf ``morphism then return r
    for (a, i) in e.getAppArgs.zipIdx do
      if (info.paramInfo[i]?.map (·.isExplicit)).getD true then r := r ++ (← leanWords a)
    return r
  | .const n _ => return #[toString n]
  | .lit _ => return #["literal"]
  | _ => return #[]

@[command_elab givenCmd] def elabGiven : CommandElab
  | `(given $n:ident $ts:str* $[turned $a:str $b:str]? $[: $ty]? := $v) => do
    let name ← fresh n
    let text ← textOf name ts a b
    let before ← getEnv
    make { name, text } (← match ty with
      | some ty => `(@[word] def $n : $ty := $v)
      | none => `(@[word] def $n := $v))
    let env ← getEnv
    let u := uses env (words.getState env) name
    unless u.isEmpty do setEnv before; throwError "[FAIL] word:{name} / code:given_uses_words / words:{u}"
    -- One word, one word of Lean. What is made of more is to be written in CSCL, with a genus and a differentia.
    if let some v := (env.find? name).bind (·.value?) then
      let ws ← liftTermElabM (leanWords v)
      if ws.size > 1 then logWarning m!"[WARN] word:{name} / code:more_than_one_word / of:{ws.toList}"
  | _ => throwUnsupportedSyntax

@[command_elab conceptCmd] def elabConcept : CommandElab
  | `(concept $n:ident $[$t:str]? is $g:ident $[with $ds,*]?) => do
    let name ← fresh n
    let t := t.map (·.getString)
    newText name t.toList
    let g ← known g
    let ds ← ((ds.map (·.getElems.toList)).getD []).mapM dif
    make { name, text := t.map .noun, form := some (g, ds) } (← `(@[word] def $n := fun x => $(← conTerm g ds (← `(x)) 1)))
  | _ => throwUnsupportedSyntax

/-- One line of a relation, at a state if one is given. Says also whether `other` occurs. -/
def line (s : Option Term) : TSyntax `cscl_line → CommandElabM (Term × Bool)
  | `(cscl_line| $[no%$q]? $r:ident $es:cscl_end*) => do
    let r := mkCIdent (← known r)
    let names ← es.mapM fun e => match e with
      | `(cscl_end| from) => `(a)
      | `(cscl_end| to) => `(b)
      | _ => `(o)
    let other := es.any fun e => match e with | `(cscl_end| other) => true | _ => false
    let args := s.toArray ++ names.map fun i => (⟨i⟩ : Term)
    let t ← `($r $args*)
    return (← if q.isSome then `(¬ $t) else pure t, other)
  | _ => throwUnsupportedSyntax

def linesTerm (s : Option Term) (ls : Array (TSyntax `cscl_line)) : CommandElabM (List Term × List Term) := do
  let ts ← ls.toList.mapM (line s)
  return ((ts.filter (!·.2)).map (·.1), (ts.filter (·.2)).map (·.1))

def conj : List Term → CommandElabM Term
  | [] => `(True)
  | t :: ts => ts.foldlM (fun a b => `($a ∧ $b)) t

def withOther (ends : List Term) (ls : List Term × List Term) : CommandElabM Term := do
  if ls.2.isEmpty then conj (ends ++ ls.1) else conj (ends ++ ls.1 ++ [← `(∃ o, $(← conj ls.2))])

@[command_elab relationCmd] def elabRelation : CommandElab
  | `(relation $n:ident $ts:str* $[turned $y:str $m:str]? from $a:ident to $b:ident with $ls,*) => do
    let text ← textOf (← fresh n) ts y m
    let (a, b) := (mkCIdent (← known a), mkCIdent (← known b))
    let body ← withOther [← `($a a), ← `($b b)] (← linesTerm none ls.getElems)
    make { name := ← fresh n, text } (← `(@[word] def $n := fun a b => $body))
  | _ => throwUnsupportedSyntax

@[command_elab tellCmd] def elabTell : CommandElab
  | `(#tell $n:ident) => do
    let n ← known n
    let b : Book := entries.getState (← getEnv)
    let some (g, ds) := b.form? n | throwError "[FAIL] word:{n} / code:no_form"
    match b.tell g ds with
    | .ok s => logInfo s
    | .error m => throwError "[FAIL] word:{n} / code:{m}"
  | _ => throwUnsupportedSyntax

/-- The word whose content a text says. -/
@[command_elab readCmd] def elabRead : CommandElab
  | `(#read $s:str) => do
    let b : Book := entries.getState (← getEnv)
    match b.read s.getString with
    | [(g, ds)] =>
      let hit := b.find? fun e => match e.form with
        | some (h, es) => let (h, es) := b.openCon h es; Target.beq (.con g ds) (.con h es)
        | none => false
      logInfo (match hit with
        | some e => m!"[OK] readings:1 / word:{e.name}"
        | none => m!"[OK] readings:1 / word:none")
    | l => throwError "[FAIL] code:readings / count:{l.length}"
  | _ => throwUnsupportedSyntax

end Cscl
