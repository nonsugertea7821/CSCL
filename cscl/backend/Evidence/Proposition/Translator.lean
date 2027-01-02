import Meaning.Concept.Unfolder
import Meaning.Element

/-! Takes a concept and gives what it is for a thing to fall under it, as a proposition of Lean. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- Sentences spoken of, each once. A proof that is not about what they say need not open them. -/
initialize saidOnce : SimplePersistentEnvExtension (Target × Name) (Array (Target × Name)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }

mutual
/-- The statement that `x` falls under the form; `k` gives the bound variables names of their own. -/
partial def conTerm (g : Name) (ds : List Dif) (x : Term) (k : Nat) (out : List Term := []) : CommandElabM Term := do
  ds.foldlM (fun b d => do `($b ∧ $(← difTerm d x k out))) (← `($(mkCIdent g) $x))
/-- What a sentence says, as a proposition. -/
partial def saidTerm (n a d : Bool) (s t : Target) (k : Nat) : CommandElabM Term := do
  let z := mkIdent (.mkSimple s!"z{k}")
  let one (t : Target) : CommandElabM Term := match t with
    | .word n => `($(mkCIdent n) $z)
    | .con g ds => conTerm g ds z (k + 1)
    | _ => throwError "[FAIL] code:not_a_concept"
  let (p, q) := (← one s, ← one t)
  let q ← if d then `(¬ $q) else pure q
  let r ← if a then `(∀ $z:ident, $p → $q) else `(∃ $z:ident, $p ∧ $q)
  if n then `(ToHold $r) else return r
partial def difTerm (d : Dif) (x : Term) (k : Nat) (out : List Term) : CommandElabM Term := do
  let .mk q r u t := d
  if let .just n := q then return ← `($(← difTerm (.mk (.least n) r u t) x k out) ∧ $(← difTerm (.mk (.most n) r u t) x k out))
  let r := mkCIdent r
  if let .itself := t then return ← if q == .no then `(¬ $r $x $x) else `($r $x $x)
  if let .outer i _ := t then
    let some y := (x :: out)[i]? | throwError "[FAIL] code:nothing_there"
    let e ← if u then `($r $y $x) else `($r $x $y)
    return ← if q == .no then `(¬ $e) else pure e
  if let .lit n := t then
    let n : Term := ⟨Syntax.mkNumLit (toString n)⟩
    let n ← if d.ofMorphism (entries.getState (← getEnv)) then `(Element.number $n) else pure n
    let e ← if u then `($r $n $x) else `($r $x $n)
    return ← if q == .no then `(¬ $e) else pure e
  let hits (y : Term) : CommandElabM Term := do
    let t ← match t with
      | .lit _ => throwUnsupportedSyntax
      | .word n => `($(mkCIdent n) $y)
      | .con g ds => conTerm g ds y (k + 1) (x :: out)
      | .said n a d s says => do
        -- The whole sentence, and not only what it says: two that say the same of different things are two.
        let key := Book.openTarget (entries.getState (← getEnv)) t
        let name ← match (saidOnce.getState (← getEnv)).find? (Target.beq ·.1 key) with
          | some (_, name) => pure name
          | none => do
            let name := `Cscl.Said ++ Name.mkSimple s!"s{(saidOnce.getState (← getEnv)).size}"
            elabCommand (← `(def $(mkIdent (`_root_ ++ name)) : Prop := $(← saidTerm n a d s says (k + 1))))
            modifyEnv (saidOnce.addEntry · (key, name))
            pure name
        `(Sentence $y ∧ content $y $(mkCIdent name))
      | .itself | .outer .. => throwUnsupportedSyntax
    if u then `($r $y $x ∧ $t) else `($r $x $y ∧ $t)
  let vars (n : Nat) := (List.range n).map fun i => mkIdent (.mkSimple (if n == 1 then s!"y{k}" else s!"y{k}_{i + 1}"))
  let pairs (l : List Ident) := (l.zipIdx.flatMap fun (a, i) => (l.drop (i + 1)).map (a, ·))
  let both (l : List Term) : CommandElabM Term := l.tail.foldlM (fun a b => `($a ∧ $b)) l.head!
  let many (n : Nat) := do let y := (vars 1).head!; `(Many $(Syntax.mkNumLit (toString n)) (fun $y:ident => $(← hits y)))
  match q with
  | .no => let y := (vars 1).head!; `(¬ ∃ $y:ident, $(← hits y))
  | .least n => if n > namedLimit then many n else do
    let ys := vars n
    let apart ← (pairs ys).mapM fun (a, b) => `($a ≠ $b)
    let body ← both ((← ys.mapM fun y => hits ⟨y.raw⟩) ++ apart)
    ys.foldrM (fun y b => `(∃ $y:ident, $b)) body
  | .most n => if n + 1 > namedLimit then return ← `(¬ $(← many (n + 1))) else do
    let ys := vars (n + 1)
    let eqs ← (pairs ys).mapM fun (a, b) => `($a = $b)
    let one ← eqs.tail.foldlM (fun a b => `($a ∨ $b)) eqs.head!
    let body ← (← ys.mapM fun y => hits ⟨y.raw⟩).foldrM (fun h b => `($h → $b)) one
    ys.foldrM (fun y b => `(∀ $y:ident, $b)) body
  | .just _ => throwUnsupportedSyntax
end

end Cscl
