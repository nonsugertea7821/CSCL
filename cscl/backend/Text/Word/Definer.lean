import Text.Refusal.Clasher
import Text.Source.Shaper
import Text.Word.Maker
import Text.Word.Recorder

/-! Takes one line of a source and makes the word or the record it gives a name to. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

def shape' (stx : Syntax) : CommandElabM Unit := do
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
    | some ``object => for i in ids do
        let i : Ident := ⟨i⟩
        declare i { name := ← fresh i } (← `(@[word] def $i : Element → Prop := object $(← next)))
    | some ``Sentence =>
      for i in ids do let i : Ident := ⟨i⟩; make { name := ← fresh i } (← `(@[word] def $i : Element → Prop := Sentence))
    | some ``Number =>
      for i in ids do let i : Ident := ⟨i⟩; make { name := ← fresh i, number := true } (← `(@[word] def $i : Element → Prop := Number))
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
    need (stx.getArg 2) ``morphism
    for i in ids do
      let i : Ident := ⟨i⟩
      let name ← fresh i
      declare i { name, ends := some ends } (← `(@[word] def $i : Element → Element → Prop :=
        fun x y => ($(mkCIdent ends.1) x ∧ $(mkCIdent ends.2) y) ∧ morphism $(← next) x y))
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
