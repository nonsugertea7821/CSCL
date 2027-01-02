import Text.Domain
import Text.Exchange.Order
import Text.Exchange.Order.Announcer

/-! Lays down a new program: a domain that tells what it is to do, in words that no system has of its own, and for each system a configuration
that settles by which interpretations a file is made of it, and what is
expected of the file when it runs. The least there is: it ends, and gives 0. What is laid down is told in no part of this: it is copied from sources
that stand as they will, under a name of their own. -/

set_option autoImplicit false

namespace Cscl

/-- Where the sources stand that are copied, each below the place it goes to, and the name they have there. -/
def templateAt : System.FilePath := "template"
def templateName : String := "program"

/-- A source of the template with the name of the new program for its own, where that is a whole word. -/
def renamedIn (name text : String) : String := Id.run do
  let mut (out, word) := ("", "")
  for c in text.toList do
    if nameChar c then word := word.push c else
      out := out ++ (if word == templateName then name else word) |>.push c
      word := ""
  return out ++ word

def found (dir : System.FilePath) (told : String) : IO (Array String) := do
  let fail (code rest : String) := #[s!"[FAIL] command:new / code:{code} / {rest}"]
  let name := dir.fileName.getD ""
  if name.isEmpty || name.any fun c => !(c.isLower || c == '_') then return fail "not_a_name" s!"name:{name}"
  let near := dir.parent.getD "."
  let (own, configuration, expectation) := (← wayTo "domain", ← wayTo "configuration", ← wayTo "expectation")
  unless (beneath near own).isSome do return fail "not_a_place" s!"place:{told} / wanted:{own}/{name}"
  let (root, places) ← placesOf dir
  let listed (p : System.FilePath) : IO (List String) := return ((← p.readDir).map (·.fileName)).qsort (· < ·) |>.toList
  let called (d : String) : String := name ++ (d.drop templateName.length).toString
  let settled ← listed (templateAt / configuration)
  for n in name :: settled.map called do
    if let some p := (← standing places n)[0]? then return fail "already_there" s!"domain:{n} / place:{← placeName p}"
  -- Those it speaks of have to be there.
  let mut laid : Array (System.FilePath × String) := #[]
  for (way, d) in (own, templateName) :: (settled.map fun d => (configuration, d)) ++ (← listed (templateAt / expectation)).map fun d => (expectation, d) do
    for f in ← listed (templateAt / way / d) do
      let text ← IO.FS.readFile (templateAt / way / d / f)
      if f.endsWith ".cscl" then for l in toldIn templateName text do for w in l.words do
        let n := (w.splitOn ".").headD ""
        if n != templateName && (← standing places n).isEmpty then return fail "no_such_domain" s!"name:{n}"
      laid := laid.push ((root / way / called d) / (if f == s!"{templateName}.cscl" then s!"{name}.cscl" else f), renamedIn name text)
  for (p, text) in laid do
    IO.FS.createDirAll (p.parent.getD ".")
    IO.FS.writeFile p text
  let of (way : String) := ", ".intercalate (settled.map fun d => s!"{way}/{called d}")
  return #[s!"[OK] command:new / wanted:{told}/{name}.cscl / settled:[{of configuration}] / expected:[{of expectation}]"]

end Cscl
