import Source.Shaper
import Word.Maker

/-! An older way to write concepts, with English words for marks. Only the tests beside it still use it; it goes when they are written with the marks. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

declare_syntax_cat cscl_target
declare_syntax_cat cscl_dif
declare_syntax_cat cscl_end (behavior := both)
declare_syntax_cat cscl_line
declare_syntax_cat cscl_quant (behavior := both)

syntax ident : cscl_target
syntax num : cscl_target
syntax "(" ident &" with " cscl_dif,+ ")" : cscl_target
syntax &"no" : cscl_quant
syntax &"least " num : cscl_quant
syntax &"most " num : cscl_quant
syntax (cscl_quant ppSpace)? ident ppSpace &"itself" : cscl_dif
syntax (cscl_quant ppSpace)? ident ppSpace cscl_target : cscl_dif
syntax (cscl_quant ppSpace)? cscl_target ppSpace ident &" it" : cscl_dif
syntax &"from" : cscl_end
syntax &"to" : cscl_end
syntax &"other" : cscl_end
syntax (&"no ")? ident (ppSpace cscl_end)+ : cscl_line

syntax (name := givenCmd) "given " ident (ppSpace str)* (&" turned " str str)? (" : " term)? " := " term : command
syntax (name := conceptCmd) "concept " ident (ppSpace str)? " is " ident (" with " cscl_dif,+)? : command
syntax (name := relationCmd) "relation " ident (ppSpace str)* (&" turned " str str)? " from " ident " to " ident " with " cscl_line,+ : command
syntax (name := tellCmd) "#tell " ident : command
syntax (name := readCmd) "#read " str : command

/-- A word of the state side: it says what holds. A word that makes one thing from another is of the other side. -/
def stateWord (i : Ident) : CommandElabM Name := do
  let n ← known i
  unless (← getConstInfo n).type.getForallBody.isProp do throwErrorAt i "[FAIL] code:wrong_side / name:{n} / expected:state"
  return n

def quant : Option (TSyntax `cscl_quant) → CommandElabM Quant
  | none => return .some
  | some q => do
    let count (n : TSyntax `num) : CommandElabM Nat := do
      unless 1 ≤ n.getNat && n.getNat ≤ countLimit do throwErrorAt n "[FAIL] code:count_out_of_bounds / count:{n.getNat} / limit:{countLimit}"
      return n.getNat
    match q with
    | `(cscl_quant| least $n:num) => return .least (← count n)
    | `(cscl_quant| most $n:num) => return .most (← count n)
    | _ => return .no

mutual
partial def target : TSyntax `cscl_target → CommandElabM Target
  | `(cscl_target| $i:ident) => return .word (← stateWord i)
  | `(cscl_target| $n:num) => return .lit n.getNat
  | `(cscl_target| ($g:ident with $ds,*)) => return .con (← stateWord g) (← ds.getElems.toList.mapM dif)
  | _ => throwUnsupportedSyntax
partial def dif : TSyntax `cscl_dif → CommandElabM Dif
  | `(cscl_dif| $[$q]? $r:ident itself) => return .mk (← quant q) (← stateWord r) false .itself
  | `(cscl_dif| $[$q]? $r:ident $t:cscl_target) => return .mk (← quant q) (← stateWord r) false (← target t)
  | `(cscl_dif| $[$q]? $t:cscl_target $r:ident it) => return .mk (← quant q) (← stateWord r) true (← target t)
  | _ => throwUnsupportedSyntax
end

/-- The text of a word from what is written after its name. -/
def textOf (n : Name) (ts : Array (TSyntax `str)) (a b : Option (TSyntax `str)) : CommandElabM (Option Text) := do
  let ts := ts.toList.map (·.getString)
  let flip := match a, b with | some a, some b => some (a.getString, b.getString) | _, _ => none
  newText n (ts ++ (flip.map fun (a, b) => [a, b]).getD [])
  match ts, flip with
  | [], none => return none
  | [t], none => return some (.noun t)
  | [y, m], o => return some (.relation y m o)
  | _, _ => throwError "[FAIL] word:{n} / code:text_malformed"

/-- The words of Lean a value is made of. Types and instances are left out: they are how Lean finds the word. -/
partial def leanWords (e : Expr) : MetaM (Array String) := do
  let e := e.consumeMData
  if let some e' := e.etaExpandedStrict? then return ← leanWords e'
  match e with
  | .lam n t b i => withLocalDecl n i t fun x => leanWords (b.instantiate1 x)
  | .forallE n t b i => do
    let a ← if (← isProp t) then leanWords t else pure #[]
    let c ← withLocalDecl n i t fun x => leanWords (b.instantiate1 x)
    return #[if b.hasLooseBVars then "∀" else "→"] ++ a ++ c
  | .app .. => do
    let info ← getFunInfo e.getAppFn
    let mut r ← leanWords e.getAppFn
    -- `object n` and `morphism n` are one word: the number only tells the open words apart.
    if e.getAppFn.isConstOf ``object || e.getAppFn.isConstOf ``morphism then return r
    for (a, i) in e.getAppArgs.zipIdx do
      if (info.paramInfo[i]?.map (·.isExplicit)).getD true then r := r ++ (← leanWords a)
    return r
  | .const n _ => return #[toString n]
  | .lit _ => return #["literal"]
  | _ => return #[]

@[command_elab givenCmd] def elabGiven : CommandElab
  | `(given $n:ident $ts:str* $[turned $a:str $b:str]? $[: $ty]? := $v) => do
    let name ← fresh n
    let text ← textOf name ts a b
    let before ← getEnv
    make { name, text } (← match ty with
      | some ty => `(@[word] def $n : $ty := $v)
      | none => `(@[word] def $n := $v))
    let env ← getEnv
    let u := uses env (words.getState env) name
    unless u.isEmpty do setEnv before; throwError "[FAIL] word:{name} / code:given_uses_words / words:{u}"
    -- One word, one word of Lean. What is made of more is to be written in CSCL, with a genus and a differentia.
    if let some v := (env.find? name).bind (·.value?) then
      let ws ← liftTermElabM (leanWords v)
      if ws.size > 1 then logWarning m!"[WARN] word:{name} / code:more_than_one_word / of:{ws.toList}"
  | _ => throwUnsupportedSyntax

@[command_elab conceptCmd] def elabConcept : CommandElab
  | `(concept $n:ident $[$t:str]? is $g:ident $[with $ds,*]?) => do
    let name ← fresh n
    let t := t.map (·.getString)
    newText name t.toList
    let g ← known g
    let ds ← ((ds.map (·.getElems.toList)).getD []).mapM dif
    make { name, text := t.map .noun, form := some (g, ds) } (← `(@[word] def $n := fun x => $(← conTerm g ds (← `(x)) 1)))
  | _ => throwUnsupportedSyntax

/-- One line of a relation, at a state if one is given. Says also whether `other` occurs. -/
def line (s : Option Term) : TSyntax `cscl_line → CommandElabM (Term × Bool)
  | `(cscl_line| $[no%$q]? $r:ident $es:cscl_end*) => do
    let r := mkCIdent (← known r)
    let names ← es.mapM fun e => match e with
      | `(cscl_end| from) => `(a)
      | `(cscl_end| to) => `(b)
      | _ => `(o)
    let other := es.any fun e => match e with | `(cscl_end| other) => true | _ => false
    let args := s.toArray ++ names.map fun i => (⟨i⟩ : Term)
    let t ← `($r $args*)
    return (← if q.isSome then `(¬ $t) else pure t, other)
  | _ => throwUnsupportedSyntax

def linesTerm (s : Option Term) (ls : Array (TSyntax `cscl_line)) : CommandElabM (List Term × List Term) := do
  let ts ← ls.toList.mapM (line s)
  return ((ts.filter (!·.2)).map (·.1), (ts.filter (·.2)).map (·.1))

def conj : List Term → CommandElabM Term
  | [] => `(True)
  | t :: ts => ts.foldlM (fun a b => `($a ∧ $b)) t

def withOther (ends : List Term) (ls : List Term × List Term) : CommandElabM Term := do
  if ls.2.isEmpty then conj (ends ++ ls.1) else conj (ends ++ ls.1 ++ [← `(∃ o, $(← conj ls.2))])

@[command_elab relationCmd] def elabRelation : CommandElab
  | `(relation $n:ident $ts:str* $[turned $y:str $m:str]? from $a:ident to $b:ident with $ls,*) => do
    let text ← textOf (← fresh n) ts y m
    let (a, b) := (mkCIdent (← known a), mkCIdent (← known b))
    let body ← withOther [← `($a a), ← `($b b)] (← linesTerm none ls.getElems)
    make { name := ← fresh n, text } (← `(@[word] def $n := fun a b => $body))
  | _ => throwUnsupportedSyntax

@[command_elab tellCmd] def elabTell : CommandElab
  | `(#tell $n:ident) => do
    let n ← known n
    let b : Book := entries.getState (← getEnv)
    let some (g, ds) := b.form? n | throwError "[FAIL] word:{n} / code:no_form"
    match b.tell g ds with
    | .ok s => logInfo s
    | .error m => throwError "[FAIL] word:{n} / code:{m}"
  | _ => throwUnsupportedSyntax

/-- The word whose content a text says. -/
@[command_elab readCmd] def elabRead : CommandElab
  | `(#read $s:str) => do
    let b : Book := entries.getState (← getEnv)
    match b.read s.getString with
    | [(g, ds)] =>
      let hit := b.find? fun e => match e.form with
        | some (h, es) => let (h, es) := b.openCon h es; Target.beq (.con g ds) (.con h es)
        | none => false
      logInfo (match hit with
        | some e => m!"[OK] readings:1 / word:{e.name}"
        | none => m!"[OK] readings:1 / word:none")
    | l => throwError "[FAIL] code:readings / count:{l.length}"
  | _ => throwUnsupportedSyntax

end Cscl
