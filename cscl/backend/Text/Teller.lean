import Meaning.Concept.Unfolder
import Text.Speller

/-! Takes a concept and gives its text. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

mutual
/-- `out`: what the braces around this one speak of, the nearest first. -/
partial def Book.tellCon (b : Book) (g : Name) (ds : List Dif) (out : List Name := []) (many : Bool := false) : Except String String := do
  let some (.noun t) := b.text? g | throw s!"no_text / of:{g}"
  let own ← ds.mapM (b.tellDif · (g :: out) many)
  let t := if many then b.many t else t
  if !b.nounFirst then return b.join (own ++ [t])
  return b.join (t :: own.zipIdx.flatMap fun (d, i) => [if i == 0 then "" else b.mark? "and", b.mark? "which", d])
partial def Book.tellDif (b : Book) (d : Dif) (out : List Name) (many : Bool := false) : Except String String := match d with
  | .mk q r u t => do
    let some (.relation y n o) := b.text? r | throw s!"no_text / of:{r}"
    let (y, n) ← match u, o with
      | false, _ => pure (y, n)
      | true, some o => pure o
      | true, none => if b.verbFirst true != b.verbFirst false then pure (y, n) else throw s!"no_turned_text / of:{r}"
    let fixed := match t with | .word w => (b.numeral? w).isSome | .con .. => false | _ => true
    let e := if q == .no && (fixed || (b.mark? "none").isEmpty) then n else if (if u then !fixed && q.many else many) then b.many y else y
    let e := if q == .no && fixed && !u && many then b.many e else e
    let thing ← match t with
      | .itself => pure (b.mark "self")
      | .outer k _ => do
        let some (.noun t) := (out[k]?).bind b.text? | throw s!"no_text / of:{r}"
        pure (b.join [b.mark "that", t])
      | .lit n => pure (toString n)
      | .said n a d s t => return b.join (let s := [b.mark "open", (← b.tellSaid n a d s t), b.mark "close"]; if b.verbFirst u then e :: s else s ++ [e])
      | .word w => if let some n := b.numeral? w then pure (toString n) else do
        let some (.noun t) := b.text? w | throw s!"no_text / of:{w}"
        pure (b.join [b.quant q, if q.many then b.many t else t])
      | .con g ds => pure (b.join [b.quant q, b.mark "open", (← b.tellCon g ds out q.many), b.mark "close"])
    return b.join (if b.verbFirst u then [e, thing] else [thing, e])
partial def Book.tellSaid (b : Book) (n a d : Bool) (s t : Target) : Except String String := do
  let one (t : Target) := match b.openTarget t with
    | .word n => b.tellCon n []
    | .con g ds => b.tellCon g ds
    | _ => throw "not_a_concept"
  return b.join (← b.sentenceOrder.mapM fun
    | "start" => pure (b.mark (if a then "every" else "some"))
    | "first" => one s
    | "second" => one t
    | "topic" => pure (b.mark (if a then "also" else "topic"))
    | "end" => pure (((b.ends.find? fun (m, x, _) => m == n && x == d).map (·.2.2)).getD "")
    | m => pure (b.mark m))
end

end Cscl
