import Meaning.Element
import Text.Source
import Text.Source.Namer
import Meaning.Statement
import Evidence.Trait.Digester
import Evidence.Proposition.Translator
import Text.Refusal.Keeper

/-! Takes what is written with the marks and gives the concept or the statement it is. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

def known (i : Ident) : CommandElabM Name := do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo i
  unless (words.getState (← getEnv)).contains n do throwErrorAt i "[FAIL] code:not_a_word / name:{n}"
  -- A word of the own domain is said without it, one of another always with it: there is one way to write each.
  if !i.getId.isAtomic && n.getPrefix == (← getCurrNamespace) then throwErrorAt i "[FAIL] code:own_domain_named / name:{i.getId}"
  return n

/-- How deep the differentiae are nested in what is written, and in each sentence spoken of there: such a sentence is taken in by itself. -/
partial def nestingDepth (stx : Syntax) : Nat :=
  let (all, own) := go stx
  max all own
where
  /-- The deepest of the sentences spoken of, and how deep it is itself. -/
  go (s : Syntax) : Nat × Nat :=
    let (spoken, own) := s.getArgs.foldl (fun (a, b) t => let (c, d) := go t; (max a c, max b d)) (0, 0)
    let own := if s.getArgs.any fun t => t.isToken "§open_differentia" then own + 1 else own
    if s.getKind == ``endSaid then (max spoken own, 0) else (spoken, own)

def shapeTokens : Parser.TokenTable :=
  ((signRoles.filter (· != "remark")).map ("§" ++ ·)).foldl (fun t s => t.insert s s) {}

/-- Read what is written with the marks of the dictionary. -/
def readSigned (text path : String) (cat : Name) : CommandElabM (Array (Syntax × Nat)) := do
  let s ← signed text
  try readText s path cat shapeTokens catch e => throwError (← unsigned (← e.toMessageData.toString))

/-- The word that is tied to `lean`. -/
def wordFor (lean : Name) : CommandElabM Name := return (((ties.getState (← getEnv)).find? (·.2 == lean)).map (·.1)).getD lean

/-- The word has to be the one tied to `lean`. -/
def need (i : Syntax) (lean : Name) : CommandElabM Unit := do
  unless (← tied i) == some lean do
    throwErrorAt i m!"[FAIL] code:unknown_word / name:{i.getId} / expected:{← wordFor lean}"

/-- How many: the bounds that are written. -/
def range (stx : Syntax) : CommandElabM (List Quant) := do
  let r := if stx.getNumArgs == 0 then none else some (if stx.getKind == ``shapeRange then stx else stx.getArg 0)
  let some r := r | return [.some]
  let n (s : Syntax) : Option Nat := if s.getNumArgs == 0 then none else (s.getArg 0).isNatLit?
  let lo := n (r.getArg 1)
  let dots := (r.getArg 2).getNumArgs > 0
  let hi := if dots then n ((r.getArg 2).getArg 1) else lo
  for k in lo.toList ++ hi.toList do
    if k > countLimit then throwErrorAt r "[FAIL] code:count_out_of_bounds / count:{k} / limit:{countLimit}"
  let least := match lo with | some n => if n == 0 then [] else [Quant.least n] | none => []
  let most := match hi with | some 0 => [Quant.no] | some n => [Quant.most n] | none => []
  match lo, hi with
  | none, none => throwErrorAt r "[FAIL] code:range_empty"
  | some a, some b =>
    if b < a then throwErrorAt r "[FAIL] code:range_empty"
    else if a == b && a != 0 then return [.just a] else return least ++ most
  | _, _ => if least.isEmpty && most.isEmpty then throwErrorAt r "[FAIL] code:range_says_nothing" else return least ++ most

/-- Is `w` the word for sentences, or below it? -/
def saysSomething (w : Name) : CommandElabM Bool := do
  let env ← getEnv
  return (Book.above (entries.getState env) w).any fun n => ((env.find? n).bind (·.value?)).any fun v => v.getUsedConstants.contains ``Sentence && (v.isConst || v.eta.isConst)

/-- Is `n` of the genus the link has at this end? -/
def fitsEnd (stx : Syntax) (link want n : Name) : CommandElabM Unit := do
  unless (Book.above (entries.getState (← getEnv)) n).contains want do
    throwErrorAt stx "[FAIL] code:wrong_kind / at:{link.said} / expected:{want.said} / found:{n.said}"

/-- The word for the number `n` as a thing of the kind `row`: made where it is first written, and there for all that come after. -/
def numeralWord (at' : Syntax) (w : Numerals) (n : Nat) : CommandElabM Name := do
  let name := w.row.getPrefix ++ .mkSimple (toString n)
  let b : Book := entries.getState (← getEnv)
  if (b.entry? name).isSome then return name
  if 2 ^ 64 ≤ n then throwErrorAt at' "[FAIL] code:number_out_of_bounds / number:{n} / limit:18446744073709551615"
  let ds := b.rowOf w n (digitsOf n)
  let m : Digests := digests.getState (← getEnv)
  modifyEnv (digests.addEntry · (name, m.word w.row ds))
  elabCommand (← `(@[word] def $(mkIdent (`_root_ ++ name)) := fun x => $(← conTerm w.row ds (← `(x)) 1)))
  unless (words.getState (← getEnv)).contains name do throwErrorAt at' "[FAIL] code:not_a_word / name:{name.said}"
  modifyEnv (entries.addEntry · { name, form := some (w.row, ds), numeral := some n, told := some [] })
  return name

mutual
/-- `out`: what the braces around this one speak of, the nearest first. -/
partial def shapeCon (stx : Syntax) (out : List Name := []) : CommandElabM Target := do
  let g ← known ⟨stx.getArg 0⟩
  if (stx.getArg 1).getNumArgs == 0 then return .word g
  let ds ← ((stx.getArg 1).getArg 1).getSepArgs.toList.mapM (shapeDif' g out)
  return .con g ds.flatten
partial def shapeDif' (g : Name) (out : List Name) (stx : Syntax) : CommandElabM (List Dif) := do
  let r ← known ⟨stx.getArg 0⟩
  let qs ← range (stx.getArg 1)
  let args := (stx.getArg 3).getSepArgs
  let self (a : Syntax) := a.getKind == ``endSelf
  let (turned, t) ← match args.toList with
    | [a] => if self a then throwErrorAt stx "[FAIL] code:end_missing / at:{r.said}" else pure (false, some a)
    | [a, b] => match self a, self b with
      | true, true => pure (false, none)
      | true, false => pure (false, some b)
      | false, true => pure (true, some a)
      | false, false => throwErrorAt stx "[FAIL] code:itself_missing / at:{r.said}"
    | _ => throwErrorAt stx "[FAIL] code:too_many_ends / at:{r.said}"
  let ends := ((entries.getState (← getEnv)).entry? r).bind (·.ends)
  let ends := if turned then ends.map fun (a, b) => (b, a) else ends
  if let some (a, _) := ends then fitsEnd stx r a g
  let some t := t | do
    if let some (_, b) := ends then fitsEnd stx r b g
    return qs.map fun q => .mk q r false .itself
  if t.getKind == ``endSaid then
    let s ← shapeSaid (t.getArg 0)
    let some (_, b) := ends | throwErrorAt stx "[FAIL] code:wrong_kind / at:{r.said}"
    unless ← saysSomething b do throwErrorAt stx m!"[FAIL] code:wrong_kind / at:{r.said} / expected:{b.said} / found:{← wordFor ``Sentence}"
    return qs.map fun q => .mk q r turned (.said s.norm s.all s.denied s.subject s.says)
  if t.getKind == ``endOuter then
    let want ← known ⟨t.getArg 1⟩
    let book : Book := entries.getState (← getEnv)
    let some k := out.findIdx? fun g => (book.above g).contains want | throwErrorAt t "[FAIL] code:none_outside / of:{want.said}"
    -- Which of two was meant cannot be told from what is written.
    let fit := out.filter fun g => (book.above g).contains want
    if 1 < fit.length then throwErrorAt t "[FAIL] code:more_than_one_meant / of:{want.said} / can_be:[{", ".intercalate (fit.map (·.said))}]"
    if let some (_, b) := ends then fitsEnd stx r b out[k]!
    if Book.isOrder (entries.getState (← getEnv)) r then throwErrorAt stx "[FAIL] code:compared_with_open_number / at:{r.said}"
    unless qs == [.some] || qs == [.no] do throwErrorAt stx "[FAIL] code:range_of_one / at:{r.said}"
    return qs.map fun q => .mk q r turned (.outer (k + 1) want)
  let t ← match (t.getArg 0).isNatLit? with | some n => pure (.lit n) | none => shapeCon (t.getArg 0) (g :: out)
  -- Before or after which number has to be written: of one that is not known it could not always be seen.
  if Book.isOrder (entries.getState (← getEnv)) r then unless t matches .lit _ do
    throwErrorAt stx "[FAIL] code:compared_with_open_number / at:{r.said}"
  if let some (_, b) := ends then
    if let some h := genus? t then fitsEnd stx r b h
    if let .lit _ := t then
      let book : Book := entries.getState (← getEnv)
      if let some w := (book.above b).findSome? book.numeralsOf then if let .lit n := t then
        unless qs == [.some] || qs == [.no] do throwErrorAt stx "[FAIL] code:range_of_one / at:{r.said}"
        let name ← numeralWord stx w n
        return qs.map fun q => .mk q r turned (.word name)
      unless book.numeric (.word b) do throwErrorAt stx m!"[FAIL] code:wrong_kind / at:{r.said} / expected:{b.said} / found:{← wordFor ``Number}"
      unless qs == [.some] || qs == [.no] do throwErrorAt stx "[FAIL] code:range_of_one / at:{r.said}"
  return qs.map fun q => .mk q r turned t
partial def shapeSaid (stx : Syntax) : CommandElabM Statement := do
  if stx.getKind == ``shapeMust then
    need (stx.getArg 0) ``ToHold
    let s ← shapeSaid (stx.getArg 2)
    if s.norm then throwErrorAt stx "[FAIL] code:must_twice"
    return { s with norm := true }
  let each ← wordFor ``Every
  let (open', close, upTo) := (← sign "open_count", ← sign "close_count", ← sign "up_to")
  let either := s!"{open'}{each}{close}, {open'}1{upTo}{close}"
  if (stx.getArg 1).getNumArgs == 0 then throwErrorAt stx m!"[FAIL] code:range_missing / expected:[{either}]"
  let all := ((stx.getArg 1).getArg 0).getKind == ``shapeAll
  if all then need (((stx.getArg 1).getArg 0).getArg 1) ``Every
  else unless (← range (stx.getArg 1)) == [.some] do throwErrorAt stx m!"[FAIL] code:range_here / expected:[{either}]"
  let denied := stx.getKind == ``shapeNot
  if denied then need (stx.getArg 3) ``Not
  let (a, b) := (← shapeCon (stx.getArg 0), ← shapeCon (stx.getArg (if denied then 5 else 3)))
  -- Things of different kinds are never one another: such a claim is a slip.
  let (x, y) := (← root a, ← root b)
  if x != y then throwErrorAt stx "[FAIL] code:different_kinds / left:{x.said} / right:{y.said}"
  return { norm := false, all, denied, subject := a, says := b }
end

end Cscl
