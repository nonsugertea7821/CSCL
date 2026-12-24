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

/-- What is outside Lean is a category of its own: here some of its objects and morphisms are named. -/
syntax (name := shapeObject) (priority := high) ident,+ "=" &"object" : shape_stmt
syntax (name := shapeMorphism) (priority := high) ident,+ "=" &"morphism" "(" ident "," ident ")" : shape_stmt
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
initialize homs : SimplePersistentEnvExtension (Name × Name × Name) (Array (Name × Name × Name)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }

/-- The objects and morphisms declared. -/
initialize declared : SimplePersistentEnvExtension Name (Array Name) ←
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
    let some (_, a, b) := (homs.getState (← getEnv)).find? (·.1 == r) | throwErrorAt stx "[FAIL] code:wrong_kind / at:{r.getString!}"
    fitsEnd stx r a g
    unless ← saysSomething b do throwErrorAt stx "[FAIL] code:wrong_kind / at:{r.getString!} / expected:{b.getString!} / found:sentence"
    return (← range (stx.getArg 1)).map fun q => .mk q r false (.said s.norm s.all s.denied s.subject s.says)
  let t ← match t.isNatLit? with | some n => pure (.lit n) | none => shapeCon t
  if let some (_, a, b) := (homs.getState (← getEnv)).find? (·.1 == r) then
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
  else if k == ``shapeSentence then make { name := ← fresh i } (← `(@[word] def $i : Element → Prop := Sentence))
  else if k == ``shapeObject || k == ``shapeMorphism then
    for i in (stx.getArg 0).getSepArgs do
      let i : Ident := ⟨i⟩
      -- It cannot be written out with other words, so it needs a text of its own.
      if (inLexicon (← getEnv) (← fresh i)).isNone then throwErrorAt i "[FAIL] word:{i.getId} / code:no_text"
      let n := Syntax.mkNumLit (toString ((words.getState (← getEnv)).size + 1))
      if k == ``shapeObject then make { name := ← fresh i } (← `(@[word] def $i : Element → Prop := object $n))
      else
        let ends := (← known ⟨stx.getArg 4⟩, ← known ⟨stx.getArg 6⟩)
        make { name := ← fresh i } (← `(@[word] def $i : Element → Element → Prop := fun x y => ($(mkCIdent ends.1) x ∧ $(mkCIdent ends.2) y) ∧ morphism $n x y))
        let name ← fresh i
        modifyEnv (homs.addEntry · (name, ends))
      let name ← fresh i
      if (words.getState (← getEnv)).contains name then modifyEnv (declared.addEntry · name)
  else throwUnsupportedSyntax

/-! ## Automorphisms

What is declared outside is a category given by its objects, its morphisms with their ends, and the claims about them.
If it can be carried onto itself with some names moved, nothing but the names tells the moved ones apart. A defined word is
short for what it is defined by, so giving more definitions tells nothing apart. -/

abbrev Colour := Std.HashMap Name UInt64

def together (l : List UInt64) : UInt64 := l.foldl mixHash 7
/-- The order and the repetition of what holds together do not count. -/
def anyOrder (l : List UInt64) : UInt64 := together ((l.toArray.qsort (· < ·)).toList.eraseDups)

mutual
/-- A concept with its words written out and its names replaced by colours. -/
partial def seenCon (b : Book) (c : Colour) (t : Target) : UInt64 :=
  let (g, ds) := flat t
  together [c.getD g 1, anyOrder ds]
where flat : Target → Name × List UInt64
  | .word n => match b.form? n with
    | some (g, ds) => let (r, es) := flat (.word g); (r, es ++ ds.map (seenDif b c))
    | none => (n, [])
  | .con g ds => let (r, es) := flat (.word g); (r, es ++ ds.map (seenDif b c))
  | _ => (.anonymous, [])
partial def seenDif (b : Book) (c : Colour) : Dif → UInt64
  | .mk q r u t =>
    let q := match q with | .no => 0 | .least n => 2 * n + 1 | .most n => 2 * n + 2
    let t := match t with
      | .itself => 2
      | .lit n => together [3, hash n]
      | .said n a d s t => together [4, hash n, hash a, hash d, seenCon b c s, seenCon b c t]
      | t => together [5, seenCon b c t]
    together [hash q, c.getD r 1, hash u, t]
end

/-- One thing laid down: the names in it, and what it looks like when they are colours. -/
structure Laid where
  names : NameSet
  look : Colour → UInt64

partial def namesIn (b : Book) (t : Target) (s : NameSet) : NameSet :=
  let difs (ds : List Dif) (s : NameSet) := ds.foldl (fun s (.mk _ r _ t) => namesIn b t (s.insert r)) s
  match t with
  | .word n => match b.form? n with
    | some (g, ds) => namesIn b (.word g) (difs ds s)
    | none => s.insert n
  | .con g ds => namesIn b (.word g) (difs ds s)
  | .said _ _ _ x y => namesIn b x (namesIn b y s)
  | _ => s

/-- What is laid down: the ends of each morphism, and each claim. -/
def laidDown (b : Book) (ends : Array (Name × Name × Name)) (rs : Array Record) : Array Laid :=
  (ends.map fun (f, x, y) => {
    names := namesIn b (.word x) (namesIn b (.word y) (NameSet.empty.insert f))
    look := fun c => together [6, c.getD f 1, seenCon b c (.word x), seenCon b c (.word y)] }) ++
  rs.map fun r => {
    names := namesIn b r.what.subject (namesIn b r.what.says {})
    look := fun c => together [7, hash r.what.norm, hash r.what.all, hash r.what.denied, seenCon b c r.what.subject, seenCon b c r.what.says] }

def classes (ns : Array Name) (c : Colour) : Nat := (ns.foldl (fun (s : Std.HashSet UInt64) n => s.insert (c.getD n 1)) {}).size

/-- Colour each name by where it stands in what is laid down, until nothing more is told apart. -/
partial def settle (laid : Array Laid) (ns : Array Name) (c : Colour) : Colour :=
  let c' : Colour := ns.foldl (fun m n =>
    let own := c.getD n 1
    let marked := c.insert n (mixHash 11 own)
    let here := (laid.filter (·.names.contains n)).map (·.look marked)
    m.insert n (together (own :: (here.qsort (· < ·)).toList))) {}
  if classes ns c' > classes ns c then settle laid ns c' else c

/-- An automorphism that takes the colours `c` to the colours `d`, if there is one: each name with the one it is carried to. -/
partial def carries (laid : Array Laid) (ns : Array Name) (c d : Colour) : Option (Array (Name × Name)) :=
  let (c, d) := (settle laid ns c, settle laid ns d)
  let all (c : Colour) := (ns.map (c.getD · 1)).qsort (· < ·)
  let seen (c : Colour) := (laid.map (·.look c)).qsort (· < ·)
  if all c != all d || seen c != seen d then none else
  match ns.find? fun n => (ns.filter fun m => c.getD m 1 == c.getD n 1).size > 1 with
  | none => some (ns.filterMap fun n => (ns.find? fun m => d.getD m 1 == c.getD n 1).map (n, ·))
  | some n => (ns.filter fun m => d.getD m 1 == c.getD n 1).findSome? fun m =>
      carries laid ns (c.insert n (mixHash 13 (c.getD n 1))) (d.insert m (mixHash 13 (c.getD n 1)))

/-- An automorphism that moves some name: each name with the one it is carried to. -/
def automorphism : CommandElabM (Option (Array (Name × Name))) := do
  let env ← getEnv
  let ns := declared.getState env
  let ends := (homs.getState env).filter fun (f, _) => ns.contains f
  let b : Book := entries.getState env
  let laid := laidDown b ends (records.getState env)
  let c : Colour := ns.foldl (fun m n => m.insert n (if ends.any (·.1 == n) then 21 else 20)) {}
  let c := settle laid ns c
  for n in ns do
    for m in ns do
      if n != m && c.getD n 1 == c.getD m 1 then
        if let some p := carries laid ns (c.insert n 17) (c.insert m 17) then return some (p.filter fun (a, b) => a != b)
  return none

/-- Read a source; then look for a proof of each sentence asked, or of its denial. -/
syntax (name := shapeCmd) "#shape " str " in " str (" ask " str,+)? : command

@[command_elab shapeCmd] def elabShape : CommandElab
  | `(#shape $p:str in $d:str $[ask $qs,*]?) => do
    let env ← getEnv
    dictionary d.getString
    for (s, l) in ← readFile p.getString `shape_stmt shapeTokens do
      try withRef p <| shape' s catch e => logErrorAt p m!"line:{l} / {e.toMessageData}"
    if let some moved ← automorphism then
      let one (p : Name × Name) := p.1.getString! ++ "->" ++ p.2.getString!
      logErrorAt p m!"[FAIL] code:automorphism / moves:[{", ".intercalate (moved.map one).toList}]"
    let asked : Array (TSyntax `str) := (qs.map (·.getElems)).getD #[]
    for q in asked do
      for (s, _) in ← readText q.getString "ask" `shape_said shapeTokens do
        try withRef q <| do question (← shapeSaid s) catch e => logErrorAt q e.toMessageData
    setEnv env
  | _ => throwUnsupportedSyntax

end Cscl
