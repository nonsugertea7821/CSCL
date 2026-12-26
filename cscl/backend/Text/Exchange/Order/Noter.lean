import Text.Exchange.Order.Runner

/-! Puts a record into the memory from a sentence written freely. It goes in only if the sentence is read in one way and the memory holds with
it; else it is said what is open, and nothing is changed. -/

set_option autoImplicit false

namespace Cscl

def note (kind name reasons sentence : String) (more : Option (String × String)) : IO (Array String) := do
  let fail (code : String) := s!"[FAIL] command:note / code:{code}"
  unless ["interpretation", "report", "aim"].contains kind do return #[s!"{fail "no_such_kind"} / kind:{kind}"]
  let dir : System.FilePath := ".." / "memory"
  let log := dir / "log.cscl"
  let old ← IO.FS.readFile log
  -- To read a sentence the words are enough; the records before it are not needed.
  let made ← IO.FS.withTempFile fun h words => do
    for l in old.splitOn "\n" do unless (l.splitOn "{ because(").length > 1 do h.putStrLn l
    h.flush
    heard "en" [dir / "canon.cscl", words] (dir / "words.en.cscl") [sentence]
  let some said := made.find? fun l => (l.splitOn " text:\"").length > 1 | return made.filter failed
  unless said.startsWith "[OK]" do return #[said]
  let some source := between " / source:\"" "\" / reads:\"" said | return #[said]
  let reasons := "), because(".intercalate (reasons.splitOn ",")
  let more := (more.map fun (r, o) => s!"{r}({o}), ").getD ""
  let line := s!"{name} = {kind} \{ because({reasons}), {more}saying({source}) }"
  IO.FS.writeFile log (old ++ line ++ "\n")
  let found ← try memory [] catch e => do IO.FS.writeFile log old; throw e
  if found.any failed then
    IO.FS.writeFile log old
    return #[said] ++ found.filter failed ++ #[s!"{fail "not_kept"} / of:{name}"]
  let of (l : String) := [s!"record:{name} /", s!"word:{name} /", "[LIST]"].any fun w => (l.splitOn w).length > 1
  return #[said] ++ found.filter of ++ #[line]

end Cscl
