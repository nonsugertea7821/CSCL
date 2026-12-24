import Notation

/-! From a concept to a Japanese sentence. The dictionary holds only the words tied to Lean;
the sentence for every other word is read off its definition. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- The text of a base word: a noun, or a relation with its affirmed and its denied form around the target. -/
inductive Text where
  | noun (t : String)
  | relation (yes no : String × String)

abbrev Dictionary := List (Name × Text)

partial def tell (dict : Dictionary) (n : Name) : MetaM String := do
  if let some (.noun t) := dict.lookup n then return t
  let some v := (← getConstInfo n).value? | throwError "[FAIL] word:{n} / code:no_text"
  lambdaTelescope v fun xs body => do
    let mut e := body
    let mut out := ""
    repeat
      let some (g, d) := e.and? | break
      let (d, yes) := match d.not? with | some d => (d, true.not) | none => (d, true)
      let (``Exists, #[_, p]) := d.getAppFnArgs | throwError "[FAIL] word:{n} / code:no_text / part:{d}"
      out := (← lambdaTelescope p fun _ b => do
        let some (r, t) := b.and? | throwError "[FAIL] word:{n} / code:no_text / part:{b}"
        let some (.relation y no) := dict.lookup r.getAppFn.constName! | throwError "[FAIL] word:{n} / code:no_text / part:{r}"
        let (before, after) := if yes then y else no
        let t := t.getAppFn.constName!
        let s ← tell dict t
        return before ++ (if (dict.lookup t).isSome then s else "「" ++ s ++ "」") ++ after) ++ out
      e := g
    unless e.getAppArgs == xs do throwError "[FAIL] word:{n} / code:no_text / part:{e}"
    return out ++ (← tell dict e.getAppFn.constName!)

end Cscl
