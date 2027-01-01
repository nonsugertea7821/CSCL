import Evidence.Model.Exemplifier
import Text.Domain.Placer

/-! Writes down the examples of the laws of a domain that describes the language, and holds those that were written down against the laws as they are now. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- An example on a line: the law, whether it is so, the things, each with its word or its number, and the lines between them. -/
def Example.told (x : Example) (law : String) : String :=
  let things := x.model.elements.toList.zipIdx.map fun (e, i) => match e with | .thing n => s!"{i}:{n.getString!}" | .number n => s!"{i}:{n}"
  let lines := (List.range x.model.elements.size).flatMap fun i => (x.model.at' i).toList.filterMap fun (r, u, j) => if u then none else some s!"{r.getString!}:{i}:{j}"
  " ".intercalate ([law, if x.holds then "illustrates" else "violates"] ++ things ++ lines)

/-- Holds the examples in a file, each on a line, against the laws `rules` of a directory. What is so in one that was to break the law tells that the law asks for
less than it did; what is not so in one that was to agree with it, that it asks for more. A law has to have all the examples that are made from it: where one
cannot be made, nothing falls under it or nothing breaks it, as far as was looked. -/
def examplesHeld (norms : System.FilePath) (book : Book) (rules : Array Record) (lines : Array String) : CommandElabM Unit := do
  let space ← getCurrNamespace
  let b := book.sight
  let word (s : String) : CommandElabM Name := do
    match book.entry? (space ++ .mkSimple s) with
    | some e => pure e.name | none => throwError "[FAIL] file:{norms} / code:no_word / wanted:{s}"
  let mut of : Std.HashMap String (Array String) := {}
  for l in lines do of := of.alter ((l.splitOn " ").headD "") fun o => some ((o.getD #[]).push l)
  for r in rules do
    let law := r.name.getString!
    let (subject, says) := (book.deep r.what.subject, book.deep r.what.says)
    let (made, missing, implied) := b.examples subject says r.what.denied
    for m in missing do logError m!"[FAIL] example:{law} / code:{match m with | none => "nothing_agrees" | some _ => "nothing_breaks"}{match m with | some k => s!" / condition:{k}" | none => ""}"
    for k in implied do logInfo m!"[INFO] example:{law} / code:implied / condition:{k}"
    let now := made.toArray.map (·.told law)
    let kept := of.getD law #[]
    of := of.erase law
    for l in now do unless kept.contains l do logError m!"[FAIL] example:{law} / code:{if kept.isEmpty then "not_written_down" else "another_one"} / made:\"{l}\""
    for (l, k) in kept.zipIdx do
      let mut d : PartialModel := {}
      let (way, rest) := match l.splitOn " " with | _ :: w :: rest => (w, rest) | _ => ("", [])
      for p in rest do match p.splitOn ":" with
        | [_, w] => d := (d.add (← match w.toNat? with | some n => pure (.number n) | none => .thing <$> word w)).1
        | [m, i, j] => d := d.line (← word m) (i.toNat?.getD 0) (j.toNat?.getD 0)
        | _ => throwError "[FAIL] code:no_fact / of:{p}"
      let under := b.counts d subject 0 [] == some true
      let so' := under && (b.counts d says 0 [] == some true) != r.what.denied
      let broken := under && !so'
      if way == "illustrates" && !so' then logError m!"[FAIL] example:{law} / code:asks_for_more / {way}:{law} / of:\"{l}\""
      else if !["illustrates", "violates"].contains way then logError m!"[FAIL] example:{law} / code:{way} / of:\"{l}\""
      else if way == "violates" && !broken then logError m!"[FAIL] example:{law} / code:asks_for_less / {way}:{law} / of:\"{l}\""
      else
        let lacks := if r.what.denied then [0] else b.unmet d says 0
        logInfo m!"[OK] example:{law}:{k} / {way}:{law}{if way == "violates" then s!" / lacks:[{", ".intercalate (lacks.map toString)}]" else ""}"
  for (law, _) in of.toArray.qsort (·.1 < ·.1) do logError m!"[FAIL] example:{law} / code:no_such_law"

end Cscl
