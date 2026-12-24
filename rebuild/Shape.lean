import Static

/-! A notation told by its marks, not by its words, so that it cannot be taken for a natural language.
Each mark has one part to play:
`=` gives a name; `{ }` holds differentiae, all of which hold; `( )` holds what a word is applied to;
`[ ]` holds how many; `:` says that what is on its left is what is on its right.
Asking is no part of it: it is a transition, from a question to an answer with its proof. `ask` below holds its place until
the notation of transitions is there. A draft. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

declare_syntax_cat shape_con (behavior := both)
declare_syntax_cat shape_dif (behavior := both)
declare_syntax_cat shape_said (behavior := both)
declare_syntax_cat shape_stmt (behavior := both)

syntax shapeRange := "[" (num)? (".." (num)?)? "]"
syntax shapeAll := atomic("[" &"all") "]"
syntax ident ("{" shape_dif,+ "}")? : shape_con
syntax (name := shapeDif) ident (shapeRange)? "(" (num <|> shape_con) ")" : shape_dif
/-- In a differentia a sentence is spoken of, not claimed. -/
syntax (name := shapeSay) ident (shapeRange)? "(" shape_said ")" : shape_dif
/-- How much of the left side is meant has to be written: `[all]` or `[1..]`. -/
syntax (name := shapePlain) shape_con (shapeAll <|> shapeRange)? ":" shape_con : shape_said
syntax (name := shapeNot) shape_con (shapeAll <|> shapeRange)? ":" &"not" "(" shape_con ")" : shape_said
syntax (name := shapeMust) &"must" "(" shape_said ")" : shape_said

syntax (name := shapeOutside) (priority := high) ident,+ "=" &"outside" ("(" ident "," ident ")")? : shape_stmt
/-- The word for the things that say something. -/
syntax (name := shapeSentence) (priority := high) ident "=" &"sentence" : shape_stmt
syntax (name := shapeClaim) ident "=" shape_said : shape_stmt
syntax (name := shapeDef) ident "=" shape_con : shape_stmt

def shapeTokens : Parser.TokenTable :=
  [",", "(", ")", "{", "}", "[", "]", ":", "=", ".."].foldl (fun t s => t.insert s s) {}

/-- How many: the bounds that are written. -/
def range (stx : Syntax) : CommandElabM (List Quant) := do
  let r := if stx.getNumArgs == 0 then none else some (if stx.getKind == ``shapeRange then stx else stx.getArg 0)
  let some r := r | return [.some]
  let n (s : Syntax) : Option Nat := if s.getNumArgs == 0 then none else (s.getArg 0).isNatLit?
  let lo := n (r.getArg 1)
  let dots := (r.getArg 2).getNumArgs > 0
  let hi := if dots then n ((r.getArg 2).getArg 1) else lo
  let least := match lo with | some n => if n == 0 then [] else [Quant.least n] | none => []
  let most := match hi with | some 0 => [Quant.no] | some n => [Quant.most n] | none => []
  match lo, hi with
  | none, none => throwErrorAt r "[FAIL] code:range_empty"
  | some a, some b => if b < a then throwErrorAt r "[FAIL] code:range_empty" else return least ++ most
  | _, _ => if least.isEmpty && most.isEmpty then throwErrorAt r "[FAIL] code:range_says_nothing" else return least ++ most

/-- What a link goes from and to. -/
initialize linkEnds : SimplePersistentEnvExtension (Name × Name × Name) (Array (Name × Name × Name)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }

/-- A word and the genera above it. -/
partial def above (b : Book) (n : Name) : List Name := n :: match b.form? n with
  | some (g, _) => above b g
  | none => []

def genus? : Target → Option Name
  | .word n => some n
  | .con g _ => some g
  | _ => none

def root (t : Target) : CommandElabM Name := do
  let some g := genus? t | throwError "[FAIL] code:not_a_concept"
  return (above (entries.getState (← getEnv)) g).getLast!

/-- Sentences spoken of, each with the word that does. -/
initialize spoken : SimplePersistentEnvExtension (Name × Statement) (Array (Name × Statement)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }

/-- Is `w` the word for sentences, or below it? -/
def saysSomething (w : Name) : CommandElabM Bool := do
  let env ← getEnv
  return (above (entries.getState env) w).any fun n => ((env.find? n).bind (·.value?)).any fun v => v.getUsedConstants.contains ``Sentence && (v.isConst || v.eta.isConst)

/-- Is `n` of the genus the link has at this end? -/
def fitsEnd (stx : Syntax) (link want n : Name) : CommandElabM Unit := do
  unless (above (entries.getState (← getEnv)) n).contains want do
    throwErrorAt stx "[FAIL] code:wrong_kind / at:{link.getString!} / expected:{want.getString!} / found:{n.getString!}"

mutual
partial def shapeCon (stx : Syntax) : CommandElabM Target := do
  let g ← known ⟨stx.getArg 0⟩
  if (stx.getArg 1).getNumArgs == 0 then return .word g
  let ds ← ((stx.getArg 1).getArg 1).getSepArgs.toList.mapM (shapeDif' g)
  return .con g ds.flatten
partial def shapeDif' (g : Name) (stx : Syntax) : CommandElabM (List Dif) := do
  let r ← known ⟨stx.getArg 0⟩
  let t := stx.getArg 3
  if stx.getKind == ``shapeSay then
    let s ← shapeSaid t
    let some (_, a, b) := (linkEnds.getState (← getEnv)).find? (·.1 == r) | throwErrorAt stx "[FAIL] code:wrong_kind / at:{r.getString!}"
    fitsEnd stx r a g
    unless ← saysSomething b do throwErrorAt stx "[FAIL] code:wrong_kind / at:{r.getString!} / expected:{b.getString!} / found:sentence"
    return (← range (stx.getArg 1)).map fun q => .mk q r false (.said s.norm s.all s.denied s.subject s.says)
  let t ← match t.isNatLit? with | some n => pure (.lit n) | none => shapeCon t
  if let some (_, a, b) := (linkEnds.getState (← getEnv)).find? (·.1 == r) then
    fitsEnd stx r a g
    if let some h := genus? t then fitsEnd stx r b h
  return (← range (stx.getArg 1)).map fun q => .mk q r false t
partial def shapeSaid (stx : Syntax) : CommandElabM Statement := do
  if stx.getKind == ``shapeMust then
    let s ← shapeSaid (stx.getArg 2)
    if s.norm then throwErrorAt stx "[FAIL] code:must_twice"
    return { s with norm := true }
  if (stx.getArg 1).getNumArgs == 0 then throwErrorAt stx "[FAIL] code:range_missing / expected:[[all], [1..]]"
  let all := ((stx.getArg 1).getArg 0).getKind == ``shapeAll
  unless all do
    unless (← range (stx.getArg 1)) == [.some] do throwErrorAt stx "[FAIL] code:range_here / expected:[[all], [1..]]"
  let denied := stx.getKind == ``shapeNot
  let (a, b) := (← shapeCon (stx.getArg 0), ← shapeCon (stx.getArg (if denied then 5 else 3)))
  -- Things of different kinds are never one another: such a claim is a slip.
  let (x, y) := (← root a, ← root b)
  if x != y then throwErrorAt stx "[FAIL] code:different_kinds / left:{x.getString!} / right:{y.getString!}"
  return { norm := false, all, denied, subject := a, says := b }
end

/-- Two who say what cannot hold together: neither is claimed here, so it is told and not refused. -/
def compare (i : Ident) (ds : List Dif) : CommandElabM Unit := do
  let name ← fresh i
  let as (n : Name) (what : Statement) : Record := { name := n, who := none, seen := none, claimed := false, what, because := #[], replaces := #[], answers := #[] }
  for d in ds do
    let .mk (.least _) _ _ (.said norm all denied subject says) := d | continue
    let s : Statement := { norm, all, denied, subject, says }
    let mut against := #[]
    for (n, t) in spoken.getState (← getEnv) do
      if t.norm == norm && !(← bearing #[as n t] s).isEmpty then
        let two := #[as n t, as name s]
        if ← follows two (← `(False)) (← two.mapM (·.what.there)) then against := against.push (as n t)
    unless against.isEmpty do logWarning m!"[WARN] word:{i.getId} / code:disagrees / with:{names against}"
    modifyEnv (spoken.addEntry · (name, s))

def shape' (stx : Syntax) : CommandElabM Unit := do
  let k := stx.getKind
  let i : Ident := ⟨stx.getArg 0⟩
  if k == ``shapeClaim then
    enter i { name := ← fresh i, who := none, seen := none, claimed := true, what := ← shapeSaid (stx.getArg 2),
              because := #[], replaces := #[], answers := #[] }
  else if k == ``shapeDef then
    let (g, ds) ← match ← shapeCon (stx.getArg 2) with
      | .con g ds => pure (g, ds)
      | .word g => pure (g, [])
      | _ => throwUnsupportedSyntax
    make { name := ← fresh i, form := some (g, ds) } (← `(@[word] def $i := fun x => $(← conTerm g ds (← `(x)) 1)))
    if (words.getState (← getEnv)).contains (← fresh i) then compare i ds
  else if k == ``shapeSentence then make { name := ← fresh i } (← `(@[word] def $i : Outside → Prop := Sentence))
  else if k == ``shapeOutside then
    for i in (stx.getArg 0).getSepArgs do
      let i : Ident := ⟨i⟩
      -- It cannot be written out with other words, so it needs a text of its own.
      if (inLexicon (← getEnv) (← fresh i)).isNone then throwErrorAt i "[FAIL] word:{i.getId} / code:no_text"
      let n := Syntax.mkNumLit (toString ((words.getState (← getEnv)).size + 1))
      if (stx.getArg 3).getNumArgs == 0 then make { name := ← fresh i } (← `(@[word] def $i : Outside → Prop := kind $n))
      else
        let e := stx.getArg 3
        let ends := (← known ⟨e.getArg 1⟩, ← known ⟨e.getArg 3⟩)
        make { name := ← fresh i } (← `(@[word] def $i : Outside → Outside → Prop := fun x y => ($(mkCIdent ends.1) x ∧ $(mkCIdent ends.2) y) ∧ link $n x y))
        let name ← fresh i
        modifyEnv (linkEnds.addEntry · (name, ends))
  else throwUnsupportedSyntax

/-- Read a source; then look for a proof of each sentence asked, or of its denial. -/
syntax (name := shapeCmd) "#shape " str " in " str (" ask " str,+)? : command

@[command_elab shapeCmd] def elabShape : CommandElab
  | `(#shape $p:str in $d:str $[ask $qs,*]?) => do
    let env ← getEnv
    dictionary d.getString
    for (s, l) in ← readFile p.getString `shape_stmt shapeTokens do
      try withRef p <| shape' s catch e => logErrorAt p m!"line:{l} / {e.toMessageData}"
    let asked : Array (TSyntax `str) := (qs.map (·.getElems)).getD #[]
    for q in asked do
      for (s, _) in ← readText q.getString "ask" `shape_said shapeTokens do
        try withRef q <| do question (← shapeSaid s) catch e => logErrorAt q e.toMessageData
    setEnv env
  | _ => throwUnsupportedSyntax

end Cscl
