import Lean

/-! A concept as it is written: a genus and its differentiae. Also the book of all words that were made, which every other part reads. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- What the form of a word comes down to, for words made of forms only. Two of them have the same content just when these agree. -/
initialize digests : SimplePersistentEnvExtension (Name × UInt64) (Std.HashMap Name UInt64) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (n, d) => m.insert n d
    addImportedFn := fun a => a.foldl (fun m l => l.foldl (fun m (n, d) => m.insert n d) m) {} }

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

abbrev Book := Array Entry

def Book.text? (b : Book) (n : Name) : Option Text := (b.find? (·.name == n)).bind (·.text)
def Book.form? (b : Book) (n : Name) : Option (Name × List Dif) := (b.find? (·.name == n)).bind (·.form)
/-- The text of a word of the grammar. Lean has none of its own: all come from the dictionary. -/
def Book.mark (b : Book) (m : String) : String := match b.text? (`Mark ++ m.toName) with
  | some (.mark t) => t
  | _ => s!"<{m}>"

/-- What a word is called in what is told: with its domain, if it has one. The space all of them are in is left out. -/
def _root_.Lean.Name.said (n : Name) : String := match n.components with
  | _ :: a :: rest => rest.foldl (fun s c => s ++ "." ++ c.toString) a.toString
  | _ => n.toString

def Dif.ofMorphism (b : Book) : Dif → Bool
  | .mk _ r _ _ => (b.find? (·.name == r)).any (·.ends.isSome)

def fresh (i : Ident) : CommandElabM Name := return (← getCurrNamespace) ++ i.getId

/-- The objects and morphisms declared. -/
initialize declared : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }

/-- Up to this number each one is named, and contents are compared by trying the orders of the names. More are taken as a list. -/
def namedLimit : Nat := 5

end Cscl
