import Lean

/-! The demand of uniqueness as a check inside Lean. `@[word]` accepts a definition only if
1. it is made of what Lean has on its own and of earlier words, and
2. its content is not the content of an earlier word.
Contents are compared with words unfolded, conjunctions as sets, and the rest by Lean's own equality. -/

set_option autoImplicit false

open Lean Meta

namespace Cscl

initialize words : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun a => a.foldl (· ++ ·) #[] }

/-- What Lean has on its own: the constants of its core library. -/
def given (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!.getRoot == `Init
  | none => false

def unfoldWords (ws : Array Name) (e : Expr) : MetaM Expr :=
  return (← deltaExpand e ws.contains).headBeta

mutual
partial def parts (ws : Array Name) (e : Expr) : MetaM (Array Expr) := do
  let e ← Core.betaReduce (← unfoldWords ws e)
  match e.and? with
  | some (a, b) => return (← parts ws a) ++ (← parts ws b)
  | none => return if e.isConstOf ``True then #[] else #[e]

/-- The same content. -/
partial def same (ws : Array Name) (a b : Expr) : MetaM Bool := do
  let xs ← parts ws a
  let ys ← parts ws b
  let covers (us vs : Array Expr) := us.allM fun u => vs.anyM fun v => sameOne ws u v
  return (← covers xs ys) && (← covers ys xs)

partial def sameOne (ws : Array Name) (a b : Expr) : MetaM Bool := do
  match a.not?, b.not? with
  | some a, some b => return ← same ws a b
  | _, _ => pure ()
  match a.getAppFnArgs, b.getAppFnArgs with
  | (``Exists, #[t, p]), (``Exists, #[u, q]) =>
    if ← isDefEq t u then
      withLocalDeclD `x t fun x => same ws (mkApp p x).headBeta (mkApp q x).headBeta
    else return false
  | _, _ => isDefEq a b
end

def sameWord (ws : Array Name) (a b : Name) : MetaM Bool := do
  let ta := (← getConstInfo a).type
  let tb := (← getConstInfo b).type
  unless ← isDefEq ta tb do return false
  forallTelescope ta fun xs r => do
    let ea := mkAppN (mkConst a) xs
    let eb := mkAppN (mkConst b) xs
    if r.isProp then same (ws.push a) ea eb else isDefEq ea eb

initialize registerBuiltinAttribute {
  name := `word
  descr := "a word of CSCL"
  applicationTime := .afterTypeChecking
  add := fun n _ _ => do
    let env ← getEnv
    let .defnInfo d := ← getConstInfo n | throwError "[FAIL] word:{n} / code:not_a_definition"
    let ws := words.getState env
    for c in d.type.getUsedConstants ++ d.value.getUsedConstants do
      unless given env c || ws.contains c do throwError "[FAIL] word:{n} / code:not_given / used:{c}"
    MetaM.run' do
      for w in ws do
        if ← sameWord ws n w then throwError "[FAIL] word:{n} / code:same_content / as:{w}"
    modifyEnv (words.addEntry · n) }

end Cscl
