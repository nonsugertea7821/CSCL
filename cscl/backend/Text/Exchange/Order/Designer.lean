import Text.Exchange.Order.Runner

/-! Makes a source of what is wanted, said in sentences, one to a line. First those that say what a new word is, then the others. -/

set_option autoImplicit false

namespace Cscl

def lines (f : System.FilePath) : IO (List String) := return (← IO.FS.lines f).toList.filter (!·.isEmpty)

/-- `seen`: a file of what was seen to happen, also in sentences; of each it is said whether it fits what is wanted. -/
def design (source words wanted : System.FilePath) (made : String) (seen : Option System.FilePath) : IO (Array String) := do
  let (book, lexicon) := (s!"{made}.cscl", s!"{made}.en.cscl")
  let marks ← lines ("dict" / "en.cscl")
  let mark (n : String) := (marks.findSome? fun l => between s!"mark {n} \"" "\"" l).getD ""
  let ones := mark "one" :: marks.filterMap fun l => (between s!"sound \"{mark "one"}\" before \"" "\"" l).bind fun r => (r.splitOn "\" \"")[1]?
  -- "A session is an ...": what a new word is.
  let defines (l : String) : Bool := match l.toLower.splitOn " " with
    | a :: _ :: _ :: is :: b :: _ => ones.contains a && is == mark "is" && ones.contains b
    | _ => false
  let fail (code : String) (l : List String) := (l ++ [s!"[FAIL] command:design / code:{code}"]).toArray
  -- The words alone may not be told apart yet: that is looked at when all is in.
  let said (l : List String) : IO (List String) := do
    return (← heard "en" [book] [lexicon] l).toList.filter fun l => ((l.splitOn " text:\"").length > 1 || failed l) && (l.splitOn "code:automorphism").length < 2
  let isOpen (l : String) := failed l || l.startsWith "[OPEN]"
  IO.FS.writeFile book (← IO.FS.readFile source)
  IO.FS.writeFile lexicon (← IO.FS.readFile words)
  let add (f : String) (l : List String) : IO Unit := do IO.FS.writeFile f ((← IO.FS.readFile f) ++ String.join (l.map (· ++ "\n")))
  let all ← lines wanted
  let mut new := all.filter defines
  -- In whatever order they are said: what can be read by now goes in, and then the rest is tried again.
  while !new.isEmpty do
    let s ← said new
    let good := s.filter (·.startsWith "[OK]")
    if good.isEmpty then return fail "open" (s.filter isOpen)
    add book (good.filterMap (between " / define:\"" "\" / dictionary:"))
    add lexicon (good.filterMap fun l => (between " / dictionary:\"" "\"" l).map (·.replace "'" "\""))
    let done := good.filterMap (between "[OK] text:\"" "\" / define:")
    new := new.filter (!done.contains ·)
  let needs := all.filter (!defines ·)
  let whole := s!"source:{book} / words:{lexicon}"
  if needs.isEmpty then return #[s!"[OK] command:design / {whole}"]
  let s ← said needs
  if s.any isOpen then return fail "open" (s.filter isOpen)
  let stated (s : List String) := s.filterMap (between " / source:\"" "\" / reads:\"")
  add book ((stated s).zipIdx.map fun (t, i) => s!"need_{i + 1} = {t}")
  let asked ← match seen with
    | none => pure ""
    | some f =>
      let s ← said (← lines f)
      if s.any isOpen then return fail "open" (s.filter isOpen)
      pure s!" fit {", ".intercalate ((stated s).map String.quote)}"
  let held ← run (asking s!"{dictionaries "en"}#shape {paths [book]} in {paths [lexicon]}{asked}")
  if held.any failed then return held.push "[FAIL] command:design / code:does_not_hold"
  -- A need of which no case can be made, in the words it was said in.
  let none' := (held.toList.filterMap (between " / no_case_of:[" "]")).flatMap (·.splitOn ", ")
  if none'.isEmpty then return held.push s!"[OK] command:design / {whole}"
  return held ++ (none'.map fun n => s!"[OPEN] of:{n} / code:no_case / text:\"{needs[((n.drop 5).toString.toNat?.getD 1) - 1]?.getD ""}\"").toArray

end Cscl
