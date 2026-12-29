import Text.Refusal.Emptier

/-! Refuses a word that is proved to hold of the same things as an earlier one. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- What each word with a form is told apart by: the first genus above it, its morphisms, the records it points at, and the
sentences it speaks of. -/
initialize marksOf : SimplePersistentEnvExtension (Name × Name × Array Name) (Std.HashMap Name (Name × Array Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (n, d) => m.insert n d
    addImportedFn := fun a => a.foldl (fun m l => l.foldl (fun m (n, d) => m.insert n d) m) {} }

/-- An earlier word that is proved to hold of the same things. Only words with one genus above them and the same links and
sentences can be the same. -/
def sameByProof (e : Entry) (found : Option (PartialModel × Nat) := none) : CommandElabM (Option Name) := do
  let some (g, ds) := e.form | return none
  let env ← getEnv
  let b : Book := entries.getState env
  let others := b.others e.name
  let said := (saidOnce.getState env).map (·.2)
  let far := (reach env ((words.getState env).filter (!others.contains ·) ++ said) e.name).toArray.filter said.contains
  let near := b.morphismsOf (.word g) (ds.foldr (b.morphismsIn · ·) [])
  -- Each once before they are sorted: to sort many that are the same takes the square of how many there are.
  let mine := (b.root e.name, (Std.HashSet.ofArray (near.toArray ++ far)).toArray.qsort Name.lt)
  modifyEnv (marksOf.addEntry · (e.name, mine))
  -- One case of it is built and held against each of the others: in most it is no case of them, and none has to be built for the pair.
  let sight := b.sight
  -- First one in which nothing is taken for what is there already: to look for that at each step takes the cube of its size.
  let cases := [Thunk.mk fun _ => found.orElse fun _ => b.findModel (.word e.name), Thunk.mk fun _ => b.findModel (.word e.name) (branching := true)]
  for o in b.all do
    if o.name != e.name && (marksOf.getState env)[o.name]? == some mine then
      if cases.any fun case => (case.get.bind fun (d, i) => sight.counts d (.word o.name) i []) == some false then continue
      let pairs := [(Target.word e.name, Target.word o.name), (.word o.name, .word e.name)]
      -- First what is quick, both ways.
      if [true, false].any fun plain => pairs.any fun (s, t) => b.hasModelApart s t (plain := plain) then continue
      let ids := ((← opened e.name) ++ (← opened o.name)).toList.eraseDups.toArray.map (mkCIdent ·)
      if ← attempt (← `(example : ∀ x, $(mkCIdent e.name) x ↔ $(mkCIdent o.name) x := by
          intro x; simp only [$[$ids:ident],*] <;> grind)) then return some o.name
  return none

end Cscl
