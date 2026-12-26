import Concept

/-! The rules of a language as its dictionary has them: the orders, the endings, and how texts are joined. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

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

end Cscl
