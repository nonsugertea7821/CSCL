import Text.Reader

/-! Refuses a word whose text makes an earlier text be read in another way, or cut into pieces. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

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
  let ending (e : Entry) : Bool := e.name.getPrefix == `Mark && e.name.getString!.startsWith "end_"
  b.all.findSome? fun e => if ending e then none else
    match ((e.text.map Text.all).getD []).find? fun t => !same e t && b.cuts t.toList (fun o => o.name == e.name || ending o) with
    | some t => some (e.name, s!"text_made_of_other_texts / text:\"{t}\"")
    | none => e.form.bind fun (g, ds) =>
      let (g', ds') := b.openCon g ds true
      if (match b.tellCon g' ds' with | .ok s => same e (b.surface s) | .error _ => false) then none else match b.tell g ds with
      | .ok _ => none
      | .error m => some (e.name, m)

end Cscl
