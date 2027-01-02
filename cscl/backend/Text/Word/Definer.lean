import Evidence.Reason.Swapper
import Text.Refusal.Clasher
import Text.Source.Shaper
import Text.Word.Maker
import Text.Word.Recorder

/-! Takes one line of a source and makes the word or the record it gives a name to. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- A relation that was told by its genus, a relation of an abstract domain: both, and what the one and the other go from and to. -/
structure Species where
  name : Name
  genus : Name
  ends : Name × Name
  above : Name × Name
  deriving Inhabited

initialize speciesTold : SimplePersistentEnvExtension Species (Array Species) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }

/-- What is claimed of the genus in its domain is claimed of the species too: each law that speaks of nothing but relations that have species here,
with these in their places. A law about more than one relation is taken over with the last of them. -/
def instantiateLaws (i : Ident) (x : Species) : CommandElabM Unit := do
  let b : Book := entries.getState (← getEnv)
  let all := speciesTold.getState (← getEnv)
  for r in records.getState (← getEnv) do
    unless r.name.getPrefix == x.genus.getPrefix do continue
    let (subject, says) := (b.whole r.what.subject, b.whole r.what.says)
    let names := (subject.names ++ says.names).eraseDups
    unless names.contains x.genus do continue
    let relations := (names.filter fun n => (b.entry? n).any (·.ends.isSome)).erase x.genus
    let objects := names.filter fun n => (b.entry? n).any (·.ends.isNone)
    -- What each word is replaced by, as far as the species fit together.
    let add (m : List (Name × Name)) (y : Species) : Option (List (Name × Name)) :=
      [(y.genus, y.name), (y.above.1, y.ends.1), (y.above.2, y.ends.2)].foldlM (init := m) fun m (a, c) => match m.lookup a with
        | some d => if c == d then some m else none
        | none => some ((a, c) :: m)
    let ways := relations.foldl (init := (add [] x).toList) fun ms g => ms.flatMap fun m => (all.toList.filter (·.genus == g)).filterMap (add m)
    let ways := ways.filter fun m => objects.all fun o => (m.lookup o).isSome
    for (m, k) in ways.zipIdx do
      let f (n : Name) := (m.lookup n).getD n
      let own := s!"{i.getId}_{r.name.getString!}" ++ (if k == 0 then "" else s!"_{k + 1}")
      let text ← enter (mkIdentFrom i (.mkSimple own)) { r.what with subject := subject.rename f, says := says.rename f }
      if let some t := text then logInfo m!"[OK] record:{own} / {t}"

/-- What the successor ranges over, by a line of these: it is the numbers, and no word has to be reserved for them. -/
def numerics (all : Array Syntax) : CommandElabM (List Name) := do
  let mut found := []
  for s in all do if s.getKind == ``shapeMorphism then
    if (← tied (s.getArg 2)) == some ``Successor then found := (s.getArg 4).getId :: (s.getArg 6).getId :: found
  return found

/-- `among`: the lines of the same file. -/
def shape' (stx : Syntax) (among : Array Syntax := #[]) : CommandElabM Unit := do
  let k := stx.getKind
  let ids := if k == ``shapeNames || k == ``shapeMorphism then (stx.getArg 0).getSepArgs else #[stx.getArg 0]
  for i in ids do unless i.getId.isAtomic do throwErrorAt i "[FAIL] word:{i.getId} / code:other_domain_named"
  for i in ids do if (← tied i).isSome then throwErrorAt i "[FAIL] word:{i.getId} / code:reserved_word"
  for i in ids do
    if (← getEnv).contains (← fresh ⟨i⟩) then throwErrorAt i "[FAIL] word:{i.getId} / code:already_named"
  let i : Ident := ⟨ids[0]!⟩
  let define (t : Target) : CommandElabM Unit := do
    let (g, ds) ← match t with
      | .con g ds => pure (g, ds)
      | .word g => pure (g, [])
      | _ => throwUnsupportedSyntax
    let name ← fresh i
    let before ← getEnv
    make { name, form := some (g, ds) } (← `(@[word] def $i := fun x => $(← conTerm g ds (← `(x)) 1)))
    if (words.getState (← getEnv)).contains name then
      if let some (_, m, g) ← (do if (← waiting.get).isSome then return none else sameAsAbove #[name]) then
        setEnv before
        throwError "[FAIL] word:{i.getId} / code:same_by_claim / as:{m.said} / from:{names g}"
      compare i ds
  let declare (i : Ident) (e : Entry) (cmd : Syntax) : CommandElabM Unit := do
    -- It cannot be written out with other words, so it needs a text of its own.
    if (inLexicon (← getEnv) e.name).isNone then throwErrorAt i "[FAIL] word:{i.getId} / code:no_text"
    make e cmd (object := e.ends.isNone)
    if (words.getState (← getEnv)).contains e.name then modifyEnv (declared.addEntry · e.name)
  let next : CommandElabM Term := return ⟨Syntax.mkNumLit (toString ((words.getState (← getEnv)).size + 1))⟩
  if k == ``shapeClaim || k == ``shapeDef then
    let deep := nestingDepth stx
    if deep > nestsLimit then throwErrorAt i "[FAIL] word:{i.getId} / code:nests_too_deep / count:{deep} / limit:{nestsLimit}"
  if k == ``shapeClaim then
    let what ← shapeSaid (stx.getArg 2)
    let before ← getEnv
    let some text ← enter i what | return
    if !what.norm && what.all && !what.denied && (← waiting.get).isNone then
      let defined := ((entries.getState (← getEnv)).all.filter (·.form.isSome)).map (·.name)
      if let some (n, m, g) ← sameAsAbove defined then
        setEnv before
        throwError "[FAIL] record:{i.getId} / code:same_by_claim / words:[{m.said}, {n.said}] / from:{names g}"
    logInfo m!"[OK] record:{i.getId} / {text}"
  else if k == ``shapeDef then define (← shapeCon (stx.getArg 2))
  else if k == ``shapeNames then
    match ← tied (stx.getArg 2) with
    | some ``object =>
      let ranged ← numerics among
      for i in ids do
        let i : Ident := ⟨i⟩
        if ranged.contains i.getId then make { name := ← fresh i, number := true } (← `(@[word] def $i : Element → Prop := Number)); continue
        declare i { name := ← fresh i } (← `(@[word] def $i : Element → Prop := object $(← next)))
    | some ``Sentence =>
      for i in ids do let i : Ident := ⟨i⟩; make { name := ← fresh i } (← `(@[word] def $i : Element → Prop := Sentence))
    | some l => throwErrorAt stx "[FAIL] word:{i.getId} / code:not_a_genus / of:{l}"
    | none =>
      if ids.size > 1 then need (stx.getArg 2) ``object
      define (.word (← known ⟨stx.getArg 2⟩))
  else if k == ``shapeMorphism then
    let ends := (← known ⟨stx.getArg 4⟩, ← known ⟨stx.getArg 6⟩)
    let tie ← tied (stx.getArg 2)
    if tie == some ``Successor || tie == some ``Below then
      let b : Book := entries.getState (← getEnv)
      unless ids.size == 1 && b.isWord (.word ends.1) && b.numeric (.word ends.1) && ends.1 == ends.2 do throwErrorAt stx "[FAIL] word:{i.getId} / code:wrong_kind / expected:number"
      let next := tie == some ``Successor
      make { name := ← fresh i, ends := some ends, successor := next, order := !next } (← `(@[word] def $i : Element → Element → Prop :=
        fun x y => ($(mkCIdent ends.1) x ∧ $(mkCIdent ends.2) y) ∧ $(mkCIdent (if next then ``Successor else ``Below)) x y))
      return
    let genus ← if tie.isSome then pure none else some <$> known ⟨stx.getArg 2⟩
    let above ← match genus with
      | none => unless tie == some ``Supplied do need (stx.getArg 2) ``morphism
                pure none
      | some g => do
        let b : Book := entries.getState (← getEnv)
        let some e := (b.entry? g).bind (·.ends) | throwErrorAt stx "[FAIL] word:{i.getId} / code:not_a_relation / of:{g.said}"
        if b.isGiven g || g.getPrefix == (← getCurrNamespace) then throwErrorAt stx "[FAIL] word:{i.getId} / code:genus_not_abstract / of:{g.said}"
        if e.1 == e.2 && ends.1 != ends.2 then throwErrorAt stx "[FAIL] word:{i.getId} / code:ends_differ / of:{g.said}"
        pure (some (g, e))
    for i in ids do
      let i : Ident := ⟨i⟩
      let name ← fresh i
      declare i { name, ends := some ends, supply := tie == some ``Supplied } (← `(@[word] def $i : Element → Element → Prop :=
        fun x y => ($(mkCIdent ends.1) x ∧ $(mkCIdent ends.2) y) ∧ morphism $(← next) x y))
      if let some (g, e) := above then if (words.getState (← getEnv)).contains name then
        let x : Species := { name, genus := g, ends, above := e }
        modifyEnv (speciesTold.addEntry · x)
        instantiateLaws i x
  else throwUnsupportedSyntax

/-- Is it taken in from outside, as what no other word tells: an object, a morphism, what is tied to Lean? -/
def imports (stx : Syntax) : CommandElabM Bool := do
  let k := stx.getKind
  return k == ``shapeMorphism || k == ``shapeNames && (← tied (stx.getArg 2)).isSome

/-- Of the lines of one source, those that take in something after a word was defined or something was claimed: what a source rests on is to be
seen at its front. -/
def lateImports (stmts : Array (Syntax × Nat)) : CommandElabM (Array (String × Nat)) := do
  let mut late := #[]
  let mut own := false
  for (s, l) in stmts do
    if ← imports s then
      if own then late := late.push (((if s.isOfKind ``shapeNames || s.isOfKind ``shapeMorphism then (s.getArg 0).getSepArgs else #[]).map fun i => i.getId.toString).toList |> ", ".intercalate, l)
    else own := true
  return late

end Cscl
