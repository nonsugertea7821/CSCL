import Lean
import Std.Data.HashMap

/-! A concept as it is written: a genus and its differentiae. Also the book of all words that were made, which every other part reads. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- How many targets there are: none, at least `n`, at most `n`, exactly `n`. -/
inductive Quant where | no | least (n : Nat) | most (n : Nat) | just (n : Nat)
  deriving BEq, Repr

instance : Inhabited Quant := ⟨.no⟩

abbrev Quant.some : Quant := .least 1

/-- The least and the most that a differentia allows. -/
@[inline] def Quant.bounds : Quant → Nat × Option Nat
  | .no => (0, Option.some 0) | .least n => (n, Option.none) | .most n => (0, Option.some n) | .just n => (n, Option.some n)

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

mutual
/-- What is `beq` has the same one. -/
partial def Target.digest : Target → UInt64
  | .word n => mixHash 1 n.hash
  | .itself => 2
  | .outer k _ => mixHash 3 (hash k)
  | .lit n => mixHash 4 (hash n)
  | .con g ds => mixHash (mixHash 5 g.hash) (Dif.digest ds)
  | .said n a d s t => mixHash (mixHash (hash (n, a, d)) s.digest) t.digest
partial def Dif.digest (ds : List Dif) : UInt64 := ds.foldl (init := 6) fun h (.mk q r u t) => mixHash h (mixHash (hash (q.bounds, r, u)) t.digest)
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
  /-- Is it the word for what is given from outside? -/
  supply : Bool := false
  /-- The texts it has and the one it is told by, as they are looked for in others, where it was made by itself. -/
  told : Option (List String) := none
  /-- The number it is the numeral of: it is said by that alone, and stays folded. -/
  numeral : Option Nat := none
  deriving Inhabited

/-- How numbers are written as things of a domain: a row of digits, the lowest first. `rests` goes to the row without the lowest digit, `sets`
to a mark if that digit is 1, and `next` to the row for the next number. -/
structure Numerals where
  row : Name
  rests : Name
  sets : Name
  next : Name
  deriving Inhabited

def Text.all : Text → List String
  | .noun t => [t]
  | .mark t => [t]
  | .rule _ => []
  | .relation y n o => y :: n :: (o.map fun (a, b) => [a, b]).getD []

/-- Texts by the characters they begin with: what a text can begin with is found by going along it, however many there are. -/
structure Trie where
  size : Nat := 1
  next : PersistentHashMap (Nat × Char) Nat := {}
  ends : PersistentHashMap Nat (List String) := {}
  deriving Inhabited

/-- `of` is what stands there for the text `t`. -/
def Trie.insert (m : Trie) (t of : String) : Trie :=
  if t.isEmpty then m else
  let (m, i) := t.toList.foldl (init := (m, 0)) fun (m, i) c => match m.next.find? (i, c) with
    | some j => (m, j)
    | none => ({ m with size := m.size + 1, next := m.next.insert (i, c) m.size }, m.size)
  let l := (m.ends.find? i).getD []
  if l.contains of then m else { m with ends := m.ends.insert i (of :: l) }

partial def Trie.starts (m : Trie) (cs : List Char) (i : Nat := 0) (found : List String := []) : List String :=
  let found := ((m.ends.find? i).getD []) ++ found
  match cs with
  | [] => found
  | c :: cs => match m.next.find? (i, c) with
    | some j => m.starts cs j found
    | none => found

/-- All pieces of a text of up to three characters. -/
def grams (t : String) : List String :=
  let cs := t.toList.toArray
  let l := (List.range cs.size).flatMap fun i => [1, 2, 3].filterMap fun n => if i + n ≤ cs.size then some (String.ofList (cs.extract i (i + n)).toList) else none
  (l.foldl (init := (({} : Std.HashSet String), ([] : List String))) fun (seen, l) g => if seen.contains g then (seen, l) else (seen.insert g, g :: l)).2

/-- All words that were made, in their order, and where in it each name stands first. -/
structure Book where
  all : Array Entry := #[]
  places : Std.HashMap Name Nat := {}
  /-- The words that speak a certain sentence, by what they say. -/
  sayings : Std.HashMap UInt64 (List Name) := {}
  /-- How a word is written before some others, and the word itself. -/
  sounds : Array (String × String) := #[]
  /-- Where the words stand that have a certain text, and by what is seen of it in a text: the text itself, or another form of it. -/
  having : PersistentHashMap String (List Nat) := {}
  begins : Trie := {}
  /-- Where the words stand in whose texts a piece is seen, and how many; and those of which that is not known. -/
  within : PersistentHashMap String (Nat × List Nat) := {}
  unshown : List Nat := []
  /-- Was it found out how a word is written after texts were looked at? Then what is seen in them does not hold any more. -/
  stale : Bool := false
  deriving Inhabited

def Book.push (b : Book) (e : Entry) : Book where
  all := b.all.push e
  places := b.places.insertIfNew e.name b.all.size
  sayings := match e.record with
    | some (_, ds) => b.sayings.alter (Dif.digest ds) fun l => e.name :: l.getD []
    | none => b.sayings
  sounds := match e.name, e.text with
    | .str (.str .anonymous "sound") w, some (.rule r) => ((r.splitOn " ")[1]?.map fun s => b.sounds.push (s, w)).getD b.sounds
    | _, _ => b.sounds
  having := ((e.text.map Text.all).getD []).foldl (init := b.having) fun m t => m.insert t (b.all.size :: (m.find? t).getD [])
  begins := match e.name, e.text with
    | .str (.str .anonymous kind) key, some (.rule r) => if ["many", "single", "bare"].contains kind then b.begins.insert r key else b.begins
    | _, t => ((t.map Text.all).getD []).foldl (init := b.begins) fun m t => m.insert t t
  within := ((e.told.getD []).flatMap grams).eraseDups.foldl (init := b.within) fun m g =>
    let (n, l) := (m.find? g).getD (0, [])
    m.insert g (n + 1, b.all.size :: l)
  unshown := if e.told.isSome || (e.form.isNone && (e.text.map Text.all).getD [] == []) then b.unshown else b.all.size :: b.unshown
  stale := b.stale || (match e.name with | .str (.str .anonymous "sound") _ => !b.within.isEmpty | _ => false)
def Book.append (b : Book) (l : Array Entry) : Book := l.foldl Book.push b
instance : Coe (Array Entry) Book := ⟨Book.append {}⟩
instance : HAppend Book (Array Entry) Book := ⟨Book.append⟩
def Book.entry? (b : Book) (n : Name) : Option Entry := (b.places[n]?).bind (b.all[·]?)
def Book.numeral? (b : Book) (n : Name) : Option Nat := (b.entry? n).bind (·.numeral)
def Book.withoutNumerals (b : Book) (ws : Array Name) : Array Name := ws.filter fun w => (b.numeral? w).isNone
/-- The words at these places, in their order. -/
def Book.standing (b : Book) (l : List Nat) : Array Entry :=
  -- Each once before they are sorted: to sort many that are the same takes the square of how many there are.
  ((Std.HashSet.ofList l).toArray.qsort (· < ·)).filterMap (b.all[·]?)
/-- The words with which a text can begin, in one of their forms. -/
def Book.starting (b : Book) (cs : List Char) : Array Entry := b.standing ((b.begins.starts cs).flatMap fun t => (b.having.find? t).getD [])
/-- The words in which one of these texts can be seen: no other has it. `none` where that cannot be told. -/
def Book.showing (b : Book) (ts : List String) : Option (Array Entry) :=
  if b.stale || ts.any (·.isEmpty) then none else
  let least (t : String) : List Nat :=
    let size := min 3 t.length
    let found := ((grams t).filter (·.length == size)).map fun g => (b.within.find? g).getD (0, [])
    (found.tail.foldl (fun x y => if y.1 < x.1 then y else x) (found.headD (0, []))).2
  some (b.standing (b.unshown ++ ts.flatMap least))
/-- Some of the words, for what they mean: they have no texts there, so nothing can be read or told with them. -/
def Book.filter (b : Book) (p : Entry → Bool) : Book := (b.all.filter p).map fun e => { e with text := none, told := none }

initialize entries : SimplePersistentEnvExtension Entry Book ←
  registerSimplePersistentEnvExtension { addEntryFn := Book.push, addImportedFn := fun a => a.foldl (· ++ ·) {} }

/-- Texts by the name of a word, from a dictionary. A word takes its text when it is made. -/
initialize lexicon : SimplePersistentEnvExtension (Name × Text) (Array (Name × Text)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }

/-- The entry of a word: the longest name in the dictionary that ends the name of the word. -/
def inLexicon (env : Environment) (n : Name) : Option Text :=
  ((lexicon.getState env).filter (·.1.isSuffixOf n)).foldl (init := none) (fun best e => match best with
    | some (m, _) => if m.components.length < e.1.components.length then some e else best
    | none => some e) |>.map (·.2)

def Book.text? (b : Book) (n : Name) : Option Text := (b.entry? n).bind (·.text)
def Book.form? (b : Book) (n : Name) : Option (Name × List Dif) := (b.entry? n).bind (·.form)
/-- How numbers are written as things of this kind, if the dictionary of their domain tells it. -/
def Book.numeralsOf (b : Book) (row : Name) : Option Numerals :=
  -- A dictionary knows a word by its domain and its own name.
  let known := match row with | .str home own => .str (.mkSimple (match home with | .str _ d => d | _ => "")) own | n => n
  match b.text? (`numeral ++ known) with
  | some (.rule r) => match (r.splitOn " ").map (row.getPrefix ++ .mkSimple ·) with
    | [rests, sets, next] => some { row, rests, sets, next }
    | _ => none
  | _ => none
/-- How many digits a number is written with: those of one byte, of two, of four or of eight, as many as a register has. What is above them is not told. -/
def digitsOf (n : Nat) : Nat := if n < 2 ^ 8 then 8 else if n < 2 ^ 16 then 16 else if n < 2 ^ 32 then 32 else 64
/-- What is told of the row for `n`, as far as so many digits. `top`: what is told of the last one as well. -/
def Book.rowOf (b : Book) (w : Numerals) (n digits : Nat) (top : List Dif := []) : List Dif :=
  let mark := (((b.entry? w.sets).bind (·.ends)).map (·.2)).getD .anonymous
  let digit (i : Nat) : Dif := .mk (if n.testBit i then .some else .no) w.sets false (.word mark)
  let rec above (i : Nat) : Nat → List Dif
    | 0 => digit i :: top
    | k + 1 => [digit i, .mk .some w.rests false (.con w.row (above (i + 1) k))]
  above 0 (digits - 1)
/-- The text of a word of the grammar. Lean has none of its own: all come from the dictionary. -/
def Book.mark (b : Book) (m : String) : String := match b.text? (`Mark ++ m.toName) with
  | some (.mark t) => t
  | _ => s!"<{m}>"

/-- What a word is called in what is told: with its domain, if it has one. The space all of them are in is left out. -/
def _root_.Lean.Name.said (n : Name) : String := match n.components with
  | _ :: a :: rest => rest.foldl (fun s c => s ++ "." ++ c.toString) a.toString
  | _ => n.toString

def Dif.ofMorphism (b : Book) : Dif → Bool
  | .mk _ r _ _ => (b.entry? r).any (·.ends.isSome)

def fresh (i : Ident) : CommandElabM Name := return (← getCurrNamespace) ++ i.getId

/-- The objects and morphisms declared. -/
initialize declared : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }

/-- Up to this number each one is named, and contents are compared by trying the orders of the names. More are taken as a list. -/
def namedLimit : Nat := 4

end Cscl
