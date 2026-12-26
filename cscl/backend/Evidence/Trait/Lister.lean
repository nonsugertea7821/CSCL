import Meaning.Element

/-! Takes a concept and lists the open words it comes down to. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

def aNumber : Nat := 2 ^ 32

/-- The open words a word comes down to, by their numbers. The same content has the same ones, for a link or a kind equals
no other, and so for the numbers that are named in it, which are counted on from `aNumber`. `none`: they cannot be read off, so nothing is
concluded from them. -/
partial def openWords (env : Environment) (n : Name) : Option (Array Nat) :=
  let rec go (todo : List Name) (seen : NameSet) (hit : Array Nat) : Option (Array Nat) :=
    match todo with
    | [] => some (hit.qsort (· < ·))
    | c :: todo =>
      if seen.contains c then go todo seen hit else
      let seen := seen.insert c
      if c == ``Sentence then go todo seen (if hit.contains 0 then hit else hit.push 0) else
      if c == ``Number then go todo seen (if hit.contains (aNumber - 1) then hit else hit.push (aNumber - 1)) else
      if (env.getModuleIdxFor? c).any (env.header.moduleNames[·.toNat]!.getRoot == `Init) then go todo seen hit else
      match (env.find? c).bind (·.value?) with
      | none => go todo seen hit
      | some v =>
        let apps := collect v #[]
        if apps.contains none then none else
        let hit := apps.foldl (fun h x => match x with | some k => if h.contains k then h else h.push k | none => h) hit
        go ((v.getUsedConstants.toList.filter fun c => c != ``object && c != ``morphism) ++ todo) seen hit
  go [n] {} #[]
where
  /-- The numbers put to `kind` and `link`. -/
  collect (e : Expr) (r : Array (Option Nat)) : Array (Option Nat) :=
    match e with
    | .app .. =>
      let f := e.getAppFn
      let args := e.getAppArgs
      let r := args.foldl (fun r a => collect a r) (if f.isConst then r else collect f r)
      if f.isConstOf ``Element.number then match (args[0]?).bind (·.nat?) with | some k => r.push (some (aNumber + k)) | none => r else
      if f.isConstOf ``object || f.isConstOf ``morphism then r.push ((args[0]?).bind (·.nat?)) else
      if f.isConstOf ``objectOf then r.push none else r
    | .const n _ => if n == ``object || n == ``morphism || n == ``objectOf then r.push none else r
    | .lam _ t b _ | .forallE _ t b _ => collect b (collect t r)
    | .letE _ t v b _ => collect b (collect v (collect t r))
    | .mdata _ b | .proj _ _ b => collect b r
    | _ => r

/-- What was read off already, by the word and what it stands for: a name can be given again after a word was refused. -/
initialize readOff : IO.Ref (Std.HashMap (Name × UInt64) (Option (Array Nat))) ← IO.mkRef {}

def openWordsOf (env : Environment) (n : Name) : BaseIO (Option (Array Nat)) := do
  let key := (n, (((env.find? n).bind (·.value?)).map (·.hash)).getD 0)
  if let some r := (← readOff.get)[key]? then return r
  let r := openWords env n
  readOff.modify (·.insert key r)
  return r

end Cscl
