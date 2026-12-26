import Lean

/-! Takes two concepts and tells whether they have the same content.

Two contents are the same when they differ only by names of variables, by words written out, and by order and repetition: of the parts of
"and" and "or", of premises, of neighbouring "there is" and "for all", and of the two sides of "=" and "↔". The rest is left to Lean's own
equality. Statements that are equivalent only by a proof are different contents. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- One step to the shape of a statement: words written out, `≠` as "not" and "=". -/
partial def shape (ws : Array Name) (e : Expr) : MetaM Expr := do
  let e := (← instantiateMVars e).headBeta.consumeMData
  match e.getAppFn with
  | .const n _ =>
    if ws.contains n || n == ``Ne || n.getPrefix == `Cscl.Said then
      match ← delta? e with
      | some e => shape ws e
      | none => return e
    else return e
  | _ => return e

/-- The parts under one connective, without its neutral element. -/
partial def parts (ws : Array Name) (op unit : Name) (e : Expr) : MetaM (Array Expr) := do
  let e ← shape ws e
  match e.getAppFnArgs with
  | (f, #[a, b]) => if f == op then return (← parts ws op unit a) ++ (← parts ws op unit b) else return #[e]
  | _ => return if e.isConstOf unit then #[] else #[e]

inductive Binder where | ex | all
  deriving BEq

/-- Take the neighbouring binders of one kind off, as variables in the context. -/
partial def openAll {α : Type} (ws : Array Name) (b : Binder) (e : Expr) (xs : Array Expr)
    (k : Array Expr → Expr → MetaM α) : MetaM α := do
  let e ← shape ws e
  match b, e.getAppFnArgs, e with
  | .ex, (``Exists, #[t, p]), _ => withLocalDeclD `x t fun x => openAll ws b (mkApp p x).headBeta (xs.push x) k
  | .all, _, .forallE _ t c _ =>
    if c.hasLooseBVars then withLocalDeclD `x t fun x => openAll ws b (c.instantiate1 x) (xs.push x) k else k xs e
  | _, _, _ => k xs e

/-- The premises and the conclusion of an implication. -/
partial def premises (ws : Array Name) (e : Expr) (hs : Array Expr) : MetaM (Array Expr × Expr) := do
  let e ← shape ws e
  match e with
  | .forallE _ h c _ => if c.hasLooseBVars then return (hs, e) else premises ws c (hs ++ (← parts ws ``And ``True h))
  | _ => return (hs, e)

partial def orders (xs : List Expr) : List (List Expr) :=
  match xs with
  | [] => [[]]
  | xs => (List.range xs.length).flatMap fun i => (orders (xs.eraseIdx i)).map (xs[i]! :: ·)

/-- Does some order of `xs` fit `ys` in its types and make `ok` true? -/
def someOrder (xs ys : Array Expr) (ok : Array Expr → MetaM Bool) : MetaM Bool := do
  if xs.size != ys.size then return false
  if xs.size > 6 then throwError "[FAIL] code:too_many_variables / count:{xs.size} / limit:6"
  (orders xs.toList).anyM fun zs => do
    let fits ← (zs.zip ys.toList).allM fun (x, y) => do isDefEq (← inferType x) (← inferType y)
    unless fits do return false
    ok zs.toArray

mutual
partial def sameSet (ws : Array Name) (xs ys : Array Expr) : MetaM Bool := do
  let covers (us vs : Array Expr) := us.allM fun u => vs.anyM fun v => same ws u v
  return (← covers xs ys) && (← covers ys xs)

/-- The same content, for statements. -/
partial def same (ws : Array Name) (a b : Expr) : MetaM Bool := do
  let xs ← parts ws ``And ``True a
  let ys ← parts ws ``And ``True b
  if xs.size != 1 || ys.size != 1 then return ← sameSet ws xs ys
  let (a, b) := (xs[0]!, ys[0]!)
  let xs ← parts ws ``Or ``False a
  let ys ← parts ws ``Or ``False b
  if xs.size != 1 || ys.size != 1 then return ← sameSet ws xs ys
  match a.getAppFnArgs, b.getAppFnArgs with
  | (``Not, #[a]), (``Not, #[b]) => same ws a b
  | (``Eq, #[t, a, a']), (``Eq, #[u, b, b']) =>
    unless ← isDefEq t u do return false
    return ((← sameTerm ws a b) && (← sameTerm ws a' b')) || ((← sameTerm ws a b') && (← sameTerm ws a' b))
  | (``Iff, #[a, a']), (``Iff, #[b, b']) =>
    return ((← same ws a b) && (← same ws a' b')) || ((← same ws a b') && (← same ws a' b))
  | (``Exists, _), (``Exists, _) => under .ex a b
  | _, _ =>
    -- A premise that is `True` is dropped, so `c` and `d` can be shorter without a premise left.
    let (hs, c) ← premises ws a #[]
    let (ks, d) ← premises ws b #[]
    if !hs.isEmpty || !ks.isEmpty then return (← sameSet ws hs ks) && (← same ws c d)
    if c.isForall && d.isForall then under .all c d
    else if a.isForall || b.isForall then if c.isForall || d.isForall then return false else same ws c d
    else sameTerm ws a b
where under (k : Binder) (a b : Expr) : MetaM Bool :=
  openAll ws k a #[] fun xs a' => openAll ws k b #[] fun ys b' =>
    someOrder xs ys fun zs => same ws (a'.replaceFVars zs ys) b'

/-- The same content, for things. -/
partial def sameTerm (ws : Array Name) (a b : Expr) : MetaM Bool := do
  let write (e : Expr) : MetaM Expr := deltaExpand e ws.contains
  isDefEq (← write a) (← write b)
end

/-- The same content, for changes: written out in full they are the same expression. Two programs that come to the same
by different steps are kept apart, for one concept may have several codes. -/
def sameChange (ws : Array Name) (a b : Expr) : MetaM Bool := do
  let write (e : Expr) : MetaM Expr := do Core.betaReduce (← deltaExpand e ws.contains)
  return (← write a) == (← write b)

/-- `some false`: the same content; `some true`: the same content with the places turned round. -/
def sameWord (ws : Array Name) (a b : Name) : MetaM (Option Bool) := do
  let ca ← getConstInfo a
  let cb ← getConstInfo b
  if ca.levelParams.length != cb.levelParams.length then return none
  let us := ca.levelParams.map mkLevelParam
  forallTelescope ca.type fun xs r => forallTelescope (cb.instantiateTypeLevelParams us) fun ys r' => do
    if xs.size != ys.size || !(← isDefEq r r') then return none
    let ws := ws.push a
    let eq (zs : Array Expr) : MetaM Bool :=
      let e := (mkAppN (mkConst a us) xs).replaceFVars zs ys
      let e' := mkAppN (mkConst b us) ys
      if r.isProp then same ws e e' else sameChange ws e e'
    let fits ← (xs.zip ys).allM fun (x, y) => do isDefEq (← inferType x) (← inferType y)
    if fits then if ← eq xs then return some false
    if xs.size > 1 then if ← someOrder xs ys eq then return some true
    return none

end Cscl
