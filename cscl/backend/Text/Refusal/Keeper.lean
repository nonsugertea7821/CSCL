import Meaning.Concept
import Meaning.Concept.Comparer
import Evidence.Trait.Counter
import Evidence.Trait.Digester
import Evidence.Trait.Lister

/-! `@[word]` accepts a definition only if
1. it is made of what Lean has on its own and of earlier words,
2. its content is not the content of an earlier word, also not with its places turned round, and
3. what must be known to understand it stays within fixed bounds. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- The words by the number of their content, and those that have none. To look one up takes as long however many there are. -/
structure ContentIndex where
  byNumber : Std.HashMap UInt64 Name := {}
  without : Array Name := #[]
deriving Inhabited

initialize contentIndex : SimplePersistentEnvExtension (Name × Option UInt64) ContentIndex ←
  let add (m : ContentIndex) (e : Name × Option UInt64) : ContentIndex := match e.2 with
    | some k => { m with byNumber := m.byNumber.insertIfNew k e.1 }
    | none => { m with without := m.without.push e.1 }
  registerSimplePersistentEnvExtension { addEntryFn := add, addImportedFn := fun a => a.foldl (fun m l => l.foldl add m) {} }

initialize registerBuiltinAttribute {
  name := `word
  descr := "a word of CSCL"
  applicationTime := .afterTypeChecking
  add := fun n _ _ => do
    let env ← getEnv
    let .defnInfo d := ← getConstInfo n | throwError "[FAIL] word:{n} / code:not_a_definition"
    unless d.safety == .safe do throwError "[FAIL] word:{n} / code:not_safe"
    let ws := words.getState env
    -- A sentence spoken of stands folded in a constant: what is in it is held to the same rule.
    let own := d.type.getUsedConstants ++ d.value.getUsedConstants
    let (folded, plain) := own.partition fun c => c.getPrefix == `Cscl.Said
    let mut todo := folded.toList
    let mut all := plain
    while !todo.isEmpty do
      let c := todo.head!
      todo := todo.tail!
      let cs := (((env.find? c).bind (·.value?)).map (·.getUsedConstants)).getD #[]
      let (f, p) := cs.partition fun c => c.getPrefix == `Cscl.Said
      todo := f.toList ++ todo
      all := all ++ p
    for c in all do
      if given env c || ws.contains c then continue
      -- How to decide a statement has no part in what it says: `Decidable p` has at most one element.
      if (← getConstInfo c).type.getForallBody.isAppOfArity ``Decidable 1 then continue
      throwError "[FAIL] word:{n} / code:not_given / used:{c}"
    -- A numeral is a number, and no word that has to be known.
    let ws := (entries.getState env : Book).withoutNumerals ws
    for c in #[n] ++ folded do
      let u := (atOnce env ws c).size
      if u > usesLimit then throwError "[FAIL] word:{n} / code:uses_too_many / count:{u} / limit:{usesLimit}"
    let r := (reach env ws n).size
    if r > reachLimit then throwError "[FAIL] word:{n} / code:reaches_too_many / count:{r} / limit:{reachLimit}"
    let made := uses env (words.getState env) n
    let form := (digests.getState env)[n]?.map (·.number)
    let there := contentIndex.getState env
    -- Where the numbers are known they settle it: that the same content has the same number is proved (`same_found`).
    if let some w := form.bind (there.byNumber[·]?) then throwError "[FAIL] word:{n} / code:same_content / as:{w}"
    let mine ← openWordsOf env n
    MetaM.run' do
      for w in if form.isSome then there.without else words.getState env do
        if let some a := mine then
          if let some b := ← openWordsOf env w then
            if a != b then continue
        match ← sameWord ws n w with
        | some false => throwError "[FAIL] word:{n} / code:same_content / as:{w}"
        | some true => throwError "[FAIL] word:{n} / code:turned_content / as:{w}"
        | none => pure ()
    modifyEnv fun env => writtenWith.addEntry (contentIndex.addEntry (words.addEntry env n) (n, form)) (n, made) }

end Cscl
