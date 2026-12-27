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
def Quant.bounds : Quant → Nat × Option Nat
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
  deriving Inhabited

/-- All words that were made, in their order, and where in it each name stands first. -/
structure Book where
  all : Array Entry := #[]
  places : Std.HashMap Name Nat := {}
  /-- The words that speak a certain sentence, by what they say. -/
  sayings : Std.HashMap UInt64 (List Name) := {}
  /-- How a word is written before some others, and the word itself. -/
  sounds : Array (String × String) := #[]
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
def Book.append (b : Book) (l : Array Entry) : Book := l.foldl Book.push b
instance : Coe (Array Entry) Book := ⟨Book.append {}⟩
instance : HAppend Book (Array Entry) Book := ⟨Book.append⟩
def Book.entry? (b : Book) (n : Name) : Option Entry := (b.places[n]?).bind (b.all[·]?)
def Book.filter (b : Book) (p : Entry → Bool) : Book := b.all.filter p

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
def namedLimit : Nat := 5

end Cscl
