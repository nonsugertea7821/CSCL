import Text.Exchange.Order.Runner

/-! Puts a record into the memory from a sentence written freely. It goes in only if the sentence is read in one way and the memory holds with
it; else it is said what is open, and nothing is changed. -/

set_option autoImplicit false

namespace Cscl

/-- Where the records of this change go: the last proposal that has not landed; else a new one, under the next number and the name of the branch. -/
def ownProposal : IO System.FilePath := do
  let git (args : Array String) : IO String := return (← IO.Process.output { cmd := "git", args, cwd := memoryAt }).stdout
  let landed := (← git #["ls-tree", "--name-only", "origin/main", "proposals/"]).splitOn "\n"
  let there ← proposals
  if let some own := (there.filter fun p => !landed.contains s!"proposals/{p}").getLast? then return memoryAt / "proposals" / own
  let last := (there.filterMap fun p => (p.splitOn "_").head?.bind (·.toNat?)).foldl max 0
  let digits := toString (last + 1)
  let branch := ((← git #["branch", "--show-current"]).trimAscii.toString.splitOn "/").getLastD ""
  let name := if branch.isEmpty then "unnamed" else branch.map fun c => if c.isAlphanum then c else '_'
  return memoryAt / "proposals" / s!"{"".pushn '0' (4 - digits.length)}{digits}_{name}"

def note (kind name reasons sentence : String) (more : Option (String × String)) : IO (Array String) := do
  let fail (code : String) := s!"[FAIL] command:note / code:{code}"
  unless ["interpretation", "report", "aim"].contains kind do return #[s!"{fail "no_such_kind"} / kind:{kind}"]
  let own ← ownProposal
  let log := own / "log.cscl"
  let old ← if ← log.pathExists then some <$> IO.FS.readFile log else pure none
  let restore : IO Unit := do match old with
    | some t => IO.FS.writeFile log t
    | none => IO.FS.removeFile log
  let made ← heardInMemory [sentence]
  let some said := made.find? fun l => (l.splitOn " text:\"").length > 1 | return made.filter failed
  unless said.startsWith "[OK]" do return #[said]
  let some source := between " / source:\"" "\" / reads:\"" said | return #[said]
  let reasons := "), because(".intercalate (reasons.splitOn ",")
  let more := (more.map fun (r, o) => s!"{r}({o}), ").getD ""
  let line := s!"{name} = {kind} \{ because({reasons}), {more}saying({source}) }"
  IO.FS.createDirAll own
  IO.FS.writeFile log (old.getD "" ++ line ++ "\n")
  let found ← try memory [] catch e => do restore; throw e
  if found.any failed then
    restore
    return #[said] ++ found.filter failed ++ #[s!"{fail "not_kept"} / of:{name}"]
  let of (l : String) := [s!"record:{name} /", s!"word:{name} /", "[LIST]"].any fun w => (l.splitOn w).length > 1
  return #[said] ++ found.filter of ++ #[s!"[INFO] file:{log}", line]

end Cscl
