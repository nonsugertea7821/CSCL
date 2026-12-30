import Text.Exchange.Order.Mutator

/-! Tries the mutants of one definition of the backend: each is built in a place of its own, asked what the source as it stands is asked, and what it
takes is counted. The best goes on as the source of the next round, as long as one is better. It is told and laid down, not put in: that the answers
are the same for the domains it was asked is no proof that they always are. -/

set_option autoImplicit false

namespace Cscl

/-- What came of one: what it answered and what that took, for each domain, or why it was given up. -/
structure Trial where
  answers : Array String := #[]
  counts : Array Nat := #[]
  givenUp : Option String := none

/-- A place in which the backend can be built and run beside others. What is built here goes along, Lean itself is not copied. -/
def sandbox (root place : System.FilePath) : IO Unit := do
  if ← place.pathExists then IO.FS.removeDirAll place
  IO.FS.createDirAll (place / ".cache")
  let run (cmd : String) (args : Array String) : IO Unit := do
    let o ← IO.Process.output { cmd, args }
    if o.exitCode != 0 then throw <| .userError s!"[FAIL] place:{place} / code:not_made / said:{o.stderr.trimAscii}"
  run "cp" #["-a", (root / "cscl").toString, (root / "library").toString, (root / "domain").toString, place.toString]
  run "cp" #["-a", (root / ".cache" / "backend").toString, (place / ".cache").toString]
  for e in ← (root / ".cache").readDir do
    if e.fileName.length == 64 then run "ln" #["-s", (← IO.FS.realPath e.path).toString, (place / ".cache" / e.fileName).toString]

/-- What a command says there; `none` when one process of it takes more than so many seconds of a processor: a mutant may never end. It is the time in
which it is worked at, not the time that goes by, so that whatever else is run at the same time does not decide it. The other is only for one that
waits for ever. -/
def saidThere (place : System.FilePath) (seconds : Nat) (words : List String) : IO (Option (UInt32 × String)) := do
  let run := s!"ulimit -t {seconds}; exec sh \"$0\" \"$@\""
  let args := #["-k", "5", toString (60 * seconds), "sh", "-c", run, (place / "cscl" / "run.sh").toString] ++ words.toArray
  let o ← IO.Process.output { cmd := "timeout", args, env := #[("LEAN_SYSROOT", none)] }
  return if [124, 137, 152].contains o.exitCode || ((o.stdout ++ o.stderr).splitOn "code:ended_by_the_system").length > 1 then none else some (o.exitCode, o.stdout)

/-- `wanted`: what has to be answered; the first other answer ends it. The domains are asked in the order they are given, so the small ones come first. -/
def tried (place : System.FilePath) (count : String) (seconds : Nat) (domains : List System.FilePath) (wanted : Option Trial) : IO Trial := do
  let some (_, usage) ← saidThere place 900 [] | return { givenUp := "not_built_in_time" }
  if (usage.splitOn "commands:[").length < 2 then return { givenUp := "not_built" }
  let mut t : Trial := {}
  for (d, i) in domains.zipIdx do
    let some (_, answer) ← saidThere place seconds ["domain", d.toString] | return { t with givenUp := s!"out_of_time / at:{d.fileName.getD ""}" }
    if let some w := wanted then if w.answers[i]? != some answer then return { t with givenUp := s!"other_answer / at:{d.fileName.getD ""}" }
    let some (_, told) ← saidThere place (100 * seconds) [count, d.toString] | return { t with givenUp := s!"out_of_time / at:{d.fileName.getD ""}" }
    let some n := ((told.splitOn ":").getLast?).bind (·.trimAscii.toString.toNat?) | return { t with givenUp := s!"not_counted / at:{d.fileName.getD ""}" }
    t := { t with answers := t.answers.push answer, counts := t.counts.push n }
  return t

/-- What the last and largest domain takes, and how much that is in hundredths of the one before: how it grows is what counts most. -/
def Trial.said (t : Trial) (of : String) (base : Trial) : String :=
  let grown := (t.counts.toList.zip (t.counts.toList.drop 1)).map fun (a, b) => 100 * b / max 1 a
  let left := (t.counts.toList.zip base.counts.toList).map fun (a, b) => 1000 * a / max 1 b
  match t.givenUp with
  | some code => s!"[INFO] {of} / given_up:{code}"
  | none => s!"[INFO] {of} / answers:same / counts:{t.counts.toList} / hundredths_of_the_one_before:{grown} / thousandths_of_the_source:{left}"

/-- So many at a time, each in its own place. -/
def eachAtOnce {α : Type} (most : Nat) (jobs : List (IO α)) : IO (Array α) := do
  let mut out := #[]
  let mut rest := jobs
  while !rest.isEmpty do
    let tasks ← (rest.take most).mapM fun j => IO.asTask j .dedicated
    for t in tasks do out := out.push (← IO.ofExcept t.get)
    rest := rest.drop most
  return out

/-- Is one better than another: some domain takes less by more than one in a hundred, less than that being told by chance, and none takes more by as
much. What is gained in one domain can be lost many times over in another. -/
def Trial.better (t than : Trial) : Bool := t.givenUp.isNone &&
  let both := t.counts.zip than.counts
  both.any (fun (a, b) => 100 * a < 99 * b) && both.all fun (a, b) => 100 * a ≤ 101 * b

/-- `count`: `cost` or `profile`. The domains should differ in what is asked of the definition: one that is never at work there finds nothing amiss. -/
def trial (count : String) (file : System.FilePath) (name : String) (domains : List System.FilePath) (most : Nat := 3) (seconds : Nat := 120) : IO (Array String) := do
  let root ← IO.FS.realPath ".."
  let file ← IO.FS.realPath file
  let some inside := (file.toString.dropPrefix? (root.toString ++ "/")).map (·.toString) | return #[s!"[FAIL] file:{file} / code:outside"]
  let domains ← domains.mapM fun d => IO.FS.realPath d
  let here := root / ".cache" / "trials"
  sandbox root (here / "source")
  let base ← tried (here / "source") count seconds domains none
  if base.givenUp.isSome then return #[base.said "trial:source" base]
  let mut out := #[base.said "trial:source" base]
  let mut best := base
  let mut round := 0
  let mut going := true
  while going do
    going := false
    round := round + 1
    let source := if round == 1 then here / "source" / inside else here / "best.lean"
    let mutants ← mutantsOf source name
    let results ← eachAtOnce most (mutants.toList.zipIdx.map fun ((_, text), i) => do
      let place := here / s!"mutant_{i % most}"
      -- From what was copied first, so that whoever goes on writing in the repository does not get into it.
      sandbox (here / "source") place
      IO.FS.writeFile (place / inside) text
      return (← tried place count seconds domains (some base)))
    let mut next := none
    for (((m, text), t), i) in (mutants.zip results).zipIdx do
      let better := t.better ((next.map (·.1)).getD best)
      out := out.push (t.said s!"trial:{round}.{i + 1} / of:{name} / employs:{m.employs} / skips:{m.told}" base)
      if better then next := some (t, text)
    if let some (t, text) := next then
      IO.FS.writeFile (here / "best.lean") text
      best := t
      going := true
  return out.push (if best.counts == base.counts then s!"[INFO] of:{name} / better:none" else s!"[INFO] of:{name} / better:{here / "best.lean"} / rounds:{round - 1}")

end Cscl
