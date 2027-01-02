import Text.Exchange.Order.Loader

/-! What is seen of a program when it runs: what it exits with, and what each of its commands leaves behind. What was seen is said as
statements, so that it can be held against what is claimed. -/

set_option autoImplicit false

open Lean

namespace Cscl

def has (l w : String) : Bool := (l.splitOn w).length > 1

/-- What is asked of a domain; where it cannot be read at all, that is the answer. `out`: the file that this has written. -/
def askOf (domain : System.FilePath) (asked : String) (out : Option System.FilePath := none) : IO (Array String) := do
  try load domain "en" asked out catch e => return #[toString e]

/-- Runs a program: what it gives back and what it exits with, or nothing if it goes on for ten seconds. -/
def ran (program : System.FilePath) (args : List String) (fed : ByteArray := .empty) : IO (Option (ByteArray × UInt32)) := do
  let child ← IO.Process.spawn { cmd := program.toString, args := args.toArray, stdin := .piped, stdout := .piped }
  let (stdin, child) ← child.takeStdin
  -- One that ends without reading all it is fed has not failed by that.
  let feeding ← IO.asTask do try stdin.write fed; stdin.flush catch _ => pure ()
  let back ← IO.asTask (prio := .dedicated) child.stdout.readBinToEnd
  -- Its input ends when nothing holds it any more.
  let _ ← IO.wait feeding
  let mut left := 1000
  let mut code := none
  while left > 0 && code.isNone do
    code ← child.tryWait
    if code.isNone then IO.sleep 10
    left := left - 1
  match code with
  | some c => return some (← IO.ofExcept (← IO.wait back), c)
  | none => child.kill; return none

structure Seen where
  fed : Nat
  given : Nat
  /-- The one before it, if it goes on from one: what that was fed, was given and exits with. -/
  after : Option (Nat × Nat × Nat) := none
  exits : Nat

/-- A login program on every case: the byte it is fed and how many arguments it is given; then two in a row, the second given as many as the
first exits with. -/
def observed (program : System.FilePath) : IO (Array Seen) := do
  let exits (byte given : Nat) : IO Nat := do
    match ← ran program (List.replicate given "x") ⟨#[byte.toUInt8]⟩ with
    | some (_, c) => return c.toNat
    | none => throw (.userError s!"[FAIL] program:{program} / code:does_not_end")
  let mut all := #[]
  for given in [0, 1, 2, 3] do for byte in [42, 120] do all := all.push { fed := byte, given, exits := ← exits byte given }
  for given in [0, 1, 2, 3] do
    let before ← exits 120 given
    for byte in [42, 120] do all := all.push { fed := byte, given := before, after := some (120, given, before), exits := ← exits byte before }
  return all

/-- In no word of the login. -/
def Seen.said (s : Seen) : String := match s.after with
  | none => s!"Some execution that is fed {s.fed} and that is given {s.given} exits with {s.exits}."
  | some (b, g, e) => s!"Some execution that is fed {s.fed} and that continues an execution that is fed {b} and that is given {g} and that exits with {e} exits with {s.exits}."

/-- The forms of what is observed, each by its name, with a hole for each thing that was seen. -/
def observationForms : IO (String → List (String × String) → String) := do
  let forms := (← IO.FS.readFile (templateAt / "observation" / "observation.txt")).splitOn "\n" |>.filterMap fun l => match l.splitOn " = " with
    | n :: rest@(_ :: _) => some (n, " = ".intercalate rest)
    | _ => none
  return fun n holes => filled holes ((forms.lookup n).getD "")

def Seen.stated (form : String → List (String × String) → String) (s : Seen) : String :=
  let holes := [("fed", toString s.fed), ("given", toString s.given), ("exits", toString s.exits)]
  match s.after with
  | none => form "alone" holes
  | some (b, g, e) => form "following" (holes ++ [("fed_before", toString b), ("given_before", toString g), ("exits_before", toString e)])

/-- What was found before a command and after it: ax cx dx bx, the top of the stack, di, whether the last comparison was met, where the next
command stands, si, what stands there, r8. -/
structure Step where
  code : List Nat
  before : List Nat
  after : List Nat
  off : Bool := false
  deriving BEq

def numbers (s : String) : List Nat := (s.splitOn " ").filterMap String.toNat?

def Step.isCall (s : Step) : Bool := [15, 5].isPrefixOf s.code

/-- The same with what the command changed off by one: where it goes on for a jump, si or bx if one of them changed, else the last thing that
changed, else di. -/
def Step.wrong (s : Step) : Step :=
  let differs (i : Nat) := s.before[i]? != s.after[i]?
  let at' := ((List.range 7).filter differs).getLastD 5
  let at' := if differs 3 then 3 else at'
  let at' := if differs 8 then 8 else at'
  let at' := if differs 10 then 10 else at'
  let at' := if [255, 226].isPrefixOf s.code || [255, 227].isPrefixOf s.code then 7 else at'
  { s with off := true, after := s.after.modify at' fun n => if at' == 6 then 1 - n else n + 1 }

/-- The processor runs the program one command at a time. That is asked of the system, by a program of its own. -/
def watched (program : System.FilePath) (fed : Nat) : IO (Array Step) := do
  let dir : System.FilePath := ".." / ".cache"
  let source : System.FilePath := "tool" / "watch.rs"
  let watch := dir / s!"watch_{hash (← IO.FS.readFile source)}"
  let h ← IO.FS.Handle.mk (dir / "watch.lock") .write
  h.lock
  try
    unless ← watch.pathExists do
      let o ← IO.Process.output { cmd := "rustc", args := #["-O", "-o", s!"{watch}.new", source.toString] }
      if o.exitCode != 0 then throw (.userError o.stderr)
      IO.FS.rename s!"{watch}.new" watch
  finally h.unlock
  let some (out, _) ← ran watch [program.toString, toString fed, "x", "x"] | throw (.userError s!"[FAIL] program:{program} / code:does_not_end")
  return ((String.fromUTF8! out).splitOn "\n").toArray.filterMap fun l => match l.splitOn " | " with
    | [c, b, a] => some { code := numbers c, before := numbers b, after := numbers a }
    | _ => none

def letter (c : Char) : Bool := c.isLower || c == '_'

def sources (dir : System.FilePath) : IO (Array String) := do
  let files := (← dir.readDir).filter (·.path.extension == some "cscl") |>.qsort (·.fileName < ·.fileName)
  return (← files.mapM fun f => return (← IO.FS.readFile f.path).splitOn "\n" |>.toArray).flatten

/-- The words before a brace, each with what stands from it to the next one. -/
def braces (line : String) : List (String × String) :=
  let parts := line.splitOn "{"
  (parts.zip (parts.drop 1)).filterMap fun (a, b) =>
    if a.endsWith " " then some (String.ofList ((a.dropEnd 1).toString.toList.reverse.takeWhile letter).reverse, b) else none

/-- How long the number after a command is, as the source has it: where the next command stands is counted from it, not taken from what was
seen. -/
def lengths (lines : Array String) : Std.HashMap String Nat := Id.run do
  let lines := lines.map (·.replace "assembly." "")
  let hops := lines.toList.filterMap fun l => match l.splitOn "=" with
    | n :: r :: _ => if r.startsWith " hop " && n.trimAscii.toString.all letter then some (n.trimAscii.toString) else none
    | _ => none
  let mut found := {}
  for l in lines do
    for (w, b) in braces l do
      for (n, k) in [("one", 1), ("four", 4), ("hop", 4)] do
        if has b s!"before(_, {n} " || has b s!"before(_, {n})" then found := found.insert w k
      for n in hops do
        if b.startsWith s!" before(_, {n} " || b.startsWith s!" before(_, {n})" then found := found.insert w 4
  return found

/-- The commands of the assembly by the bytes they are of. -/
def commandsOf (lines : Array String) : List (List Nat × String) :=
  lines.toList.filterMap fun l =>
    let bytes := ((l.replace "given(_, " "worth(_, ").splitOn "worth(_, ").drop 1 |>.filterMap fun s => (String.ofList (s.toList.takeWhile Char.isDigit)).toNat?
    match l.splitOn "=" with
    | n :: r :: _ => if !bytes.isEmpty && (r.trimAsciiStart.startsWith "piece " || r.trimAsciiStart.startsWith "one ") then some (bytes, n.trimAscii.toString) else none
    | _ => none

/-- What the interpretation says a command makes. -/
def meanings (lines : Array String) : List (String × String) :=
  lines.toList.filterMap fun l => do
    guard (l.startsWith "does_" && l.endsWith " }) }")
    let name ← between "= assembly." "[all]" ((l.splitOn " : ").headD "")
    let what ← between "[all] : assembly.piece { makes(_, " " }) }" l
    return (name, what.replace "cpu." "")

/-- A step as a statement: what the command is said to do, with the number it was given, from what was there before to what was there after. -/
def Step.stated (form : String → List (String × String) → String) (s : Step) (fed : Nat) (command does : String) (size long : Nat) : String :=
  let at' := [0, 1, 2, 3, 4, 7, 16, 17, 6, 18, 8]
  let cells (l : List Nat) := ", ".intercalate ((at'.zip l).map fun (a, n) => form "cell_left" [("place", toString a), ("number", toString n)])
  let told := ((s.code.drop size).take long).foldr (fun b n => n * 256 + b) 0
  -- A call to the system leaves on the stack what was read, if it is one that reads (ax is 0), and else what was there.
  let told := if command == "syscall" then some (if s.before.headD 0 == 0 then fed else s.before[4]?.getD 0) else if long > 0 then some told else none
  let holes := [("does", does), ("next", toString (s.before[7]?.getD 0 + size + long)), ("cells_after", cells s.after), ("cells_before", cells s.before)]
  match told with
  | some n => form "step_told" (("number", toString n) :: holes)
  | none => form "step_untold" holes

/-- Holds what each command of a program did against what the interpretation between the assembly and the processor says it does; then the
same with one thing off by one in the result of each command. `of`: the domain the program is of. -/
def commands (domains program : System.FilePath) (fed : Nat) (of : String) : IO (Array String) := do
  let form ← observationForms
  let seen ← watched program fed
  let mut wrong := #[]
  for s in seen do
    let same := seen.filter (·.code == s.code)
    if let some one := if s.isCall then same[0]? else same[1]? then
      unless wrong.contains one.wrong do wrong := wrong.push one.wrong
  let own ← sources (domains / "assembly")
  let long := lengths ((← sources (domains / of)) ++ own)
  let does := meanings (← sources (domains / "cpu_assembly"))
  let known := (commandsOf own).filter fun (_, n) => (does.lookup n).isSome
  let mut asked : Array (String × Bool × String) := #[]
  let mut there : Std.HashSet String := {}
  for s in seen ++ wrong do
    let fits := known.filter fun (b, _) => b.isPrefixOf s.code
    let some (bytes, name) := fits.foldl (fun m x => match m with | some y => if x.1.length ≥ y.1.length then some x else m | none => some x) none
      | return #[s!"[FAIL] command:commands / code:not_known / bytes:{s.code}"]
    let t := s.stated form fed name ((does.lookup name).getD "") bytes.length (long.getD name 0)
    unless there.contains s!"{s.off} {t}" do
      there := there.insert s!"{s.off} {t}"
      asked := asked.push (name, s.off, t)
  let said ← askOf (domains / "cpu") s!"fit {", ".intercalate (asked.toList.map (·.2.2.quote))}"
  let fits := said.filter (has · " fits:")
  let mut out := said.filter fun l => failed l && !has l " fits:"
  if fits.size != asked.size || asked.isEmpty then out := out.push "[FAIL] command:commands / code:cases_missing"
  let kinds := asked.foldl (fun l (n, off, _) => if l.contains (n, off) then l else l.push (n, off)) (#[] : Array (String × Bool))
  for (n, off) in kinds do
    let mine := (asked.zip fits).filter fun ((m, o, _), _) => m == n && o == off
    let good := (mine.filter (·.2.startsWith "[OK]")).size
    let state := if off then "[INFO] off_by_one:yes / " else if good == mine.size then "[OK] " else "[FAIL] "
    out := out.push s!"{state}command:{n} / cases:{mine.size} / as_told:{good}"
  return out

end Cscl
