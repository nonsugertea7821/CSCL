import Text.Exchange.Order.Loader
import Text.Exchange.Order.Announcer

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

/-- What a statement speaks of: a thing, and for each morphism at it whether the thing is the one it starts from, and what is at the other end. A
morphism of which there is none is left out. -/
inductive Term where
  | mk (head : String) (at' : List (String × Bool × Term))
  deriving Inhabited

def Term.head : Term → String | .mk h _ => h
def Term.ends : Term → List (String × Bool × Term) | .mk _ l => l

mutual
/-- A term from the parts of a statement, and the parts behind it. -/
def termFrom : Nat → List String → Term × List String
  | 0, l => (.mk "" [], l)
  | fuel + 1, h :: l =>
    let (_, l) := countOff l
    match l with
    | "{" :: l => let (at', l) := endsFrom fuel l; (.mk h at', l)
    | _ => (.mk h [], l)
  | _, [] => (.mk "" [], [])
/-- What stands within braces. -/
def endsFrom : Nat → List String → List (String × Bool × Term) × List String
  | 0, l => ([], l)
  | _, [] => ([], [])
  | fuel + 1, "}" :: l => ([], l)
  | fuel + 1, "," :: l => endsFrom fuel l
  | fuel + 1, r :: l =>
    let (none', l) := countOff l
    match l with
    | "(" :: l =>
      let (a, l) := termFrom fuel l
      -- Where there is one thing alone, the morphism starts from what is spoken of.
      let (b, l) := match l with | "," :: l => let (b, l) := termFrom fuel l; (some b, l) | _ => (none, l)
      let (rest, l) := endsFrom fuel (l.drop 1)
      let one := match b with | none => (r, true, a) | some b => if b.head == "_" then (r, false, a) else (r, true, b)
      (if none' then rest else one :: rest, l)
    | _ => endsFrom fuel l
/-- Takes off a count, `[..1]`, and tells whether it is none. -/
def countOff : List String → Bool × List String
  | "[" :: l => let (n, l) := l.span (· != "]"); (n == ["0"], l.drop 1)
  | l => (false, l)
end

def termOf (says : List String) : Term := (termFrom (2 * says.length + 2) says).1

/-- The definitions of domains, by what they define. -/
def definitions (lines : List Line) : Std.HashMap String Term :=
  .ofList (lines.filterMap fun l => if l.what == .defined then some (l.name, termOf l.says) else none)

/-- What a thing is in the end a species of. -/
def rootOf (defs : Std.HashMap String Term) : Nat → String → String
  | 0, n => n
  | fuel + 1, n => match defs[n]? with | some t => rootOf defs fuel t.head | none => n

/-- How many things of one kind stand in a row in what a term tells of: itself, and what it leads to of its own kind. -/
partial def extent (defs : Std.HashMap String Term) (t : Term) : Nat :=
  let root := rootOf defs 64
  let own := t.ends.foldl (fun m (_, out, x) => if out && root x.head == root t.head then max m (extent defs x) else m) 0
  max (own + 1) (match defs[t.head]? with | some d => extent defs d | none => 0)

/-- How many bytes a piece holds of what it takes, by its definition. `kind`: what such a piece takes. -/
partial def holding (defs : Std.HashMap String Term) (kind : String) (t : Term) : Nat :=
  let own := t.ends.foldl (fun m (_, out, x) => if out && rootOf defs 64 x.head == kind then max m (extent defs x) else m) 0
  max own (match defs[t.head]? with | some d => holding defs kind d | none => 0)

/-- Which command a term tells of, if it is one. -/
def commandIn (defs : Std.HashMap String Term) (known : List String) : Nat → String → Option String
  | 0, _ => none
  | fuel + 1, n => if known.contains n then some n else defs[n]?.bind fun d => commandIn defs known fuel d.head

/-- How many bytes of a number follow on a term: of all the pieces behind it that are none of the commands. -/
partial def trailing (defs : Std.HashMap String Term) (kind : String) (known : List String) (t : Term) : Nat :=
  let next := t.ends.foldl (init := 0) fun m (_, out, x) =>
    if !out || (commandIn defs known 64 x.head).isSome || rootOf defs 64 x.head != rootOf defs 64 t.head then m
    else match holding defs kind x with | 0 => m | k => max m (k + trailing defs kind known x)
  max next (match defs[t.head]? with | some d => if known.contains t.head then 0 else trailing defs kind known d | none => 0)

partial def Term.all (t : Term) : List Term := t :: t.ends.flatMap (·.2.2.all)

/-- How long the number after each command is, as the sources have it: where the next command stands is countOff from it, not taken from what
was seen. -/
def lengths (lines : List Line) (kind : String) (known : List String) : Std.HashMap String Nat := Id.run do
  let defs := definitions lines
  let mut found := {}
  for l in lines do if l.what != .declared then
    let (about, says) := l.says.span (· != ":")
    for t in (termOf about).all ++ (termOf (says.drop 1)).all do
      if let some c := commandIn defs known 64 t.head then found := found.insert c (max (found.getD c 0) (trailing defs kind known t))
  return found

/-- The kinds of steps that leave the very number that a morphism, `carried`, gives them, as the laws have it: `x[all] : x { holds(_, n { carried(step { leaves(_x, _) }, _) }) }`. -/
def leaving (lines : List Line) (carried : String) : List String :=
  let defs := definitions lines
  lines.flatMap fun l => if l.what != .claimed then [] else
    let (about, says) := l.says.span (· != ":")
    let about := termOf about
    let direct := (termOf (says.drop 1)).ends.any fun (_, out, n) => out && n.ends.any fun (f, out, _) => f == carried && !out
    if direct then (defs[about.head]?.map fun d => d.ends.filterMap fun (_, out, x) => if out then some x.head else none).getD [] else []

/-- What an interpretation says each thing of one domain does in another, by the form of its laws alone, `a.x[all] : a.g { r(_, b.y {..}) }`:
the two domains, and for each thing what it does. -/
def meanings (lines : Array String) : Option (String × String) × List (String × String) :=
  let all := lines.toList.filterMap fun l => do
    guard (!has l "must(")
    let (_, law) ← match l.splitOn " = " with | n :: rest => some (n, " = ".intercalate rest) | _ => none
    let [about, says] := law.splitOn "[all] : " | none
    guard (about.all fun c => nameChar c || c == '.')
    let genus :: rest@(_ :: _) := says.splitOn " { " | none
    let says := " { ".intercalate rest
    let _ :: what@(_ :: _) := says.splitOn "(_, " | none
    let what := "(_, ".intercalate what
    guard (what.endsWith " }) }")
    let [one, name] := about.splitOn "." | none
    let [other, _] := ((what.splitOn " ").headD "").splitOn "." | none
    guard (genus.startsWith s!"{one}." && about != genus && other != one)
    return ((one, other), (name, ((what.dropEnd 4).toString.replace s!"{other}." "")))
  (all.head?.map (·.1), (all.filter fun x => some x.1 == all.head?.map (·.1)).map (·.2))

/-- The things of a domain by the bytes they are of: the numbers their definitions have. -/
def commandsOf (lines : Array String) : List (List Nat × String) :=
  lines.toList.filterMap fun l => match l.splitOn " = " with
    | n :: rest@(_ :: _) =>
      let bytes := (" = ".intercalate rest).splitOn "(_, " |>.drop 1 |>.filterMap fun s => (String.ofList (s.toList.takeWhile Char.isDigit)).toNat?
      if bytes.isEmpty || has l "[all]" then none else some (bytes, n.trimAscii.toString)
    | _ => none

/-- A step as a statement: what the command is said to do, with the number it was given, from what was there before to what was there after. -/
def Step.stated (form : String → List (String × String) → String) (s : Step) (fed : Nat) (calls : Bool) (does : String) (size long : Nat) : String :=
  let at' := [0, 1, 2, 3, 4, 7, 16, 17, 6, 18, 8]
  let cells (l : List Nat) := ", ".intercalate ((at'.zip l).map fun (a, n) => form "cell_left" [("place", toString a), ("number", toString n)])
  let told := ((s.code.drop size).take long).foldr (fun b n => n * 256 + b) 0
  -- A call to the system leaves on the stack what was read, if it is one that reads (ax is 0), and else what was there.
  let told := if calls then some (if s.before.headD 0 == 0 then fed else s.before[4]?.getD 0) else if long > 0 then some told else none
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
  -- The interpretation that tells what commands do: the one of whose things another domain has the bytes.
  let mut ends := none
  for d in (← domains.readDir).qsort (·.fileName < ·.fileName) do if ends.isNone && (← d.path.isDir) then
    if let (some (one, other), does) := meanings (← sources d.path) then if ← (domains / one).isDir then
      let known := (commandsOf (← sources (domains / one))).filter fun (_, n) => (does.lookup n).isSome
      unless known.isEmpty do ends := some (one, other, does, known)
  let some (one, other, does, known) := ends | return #["[FAIL] command:commands / code:nothing_told"]
  let (lines, _) := parseSources (← filesBelow domains ["cscl"])
  let whole (n : String) := s!"{one}.{n}"
  let defs := definitions lines
  let names := does.map (whole ·.1)
  -- What a piece takes is what one holds that is told by no number of its own, and of which one leads on to another: so it can be long.
  let long' (n : String) := lines.any fun l => l.what != .claimed && match l.says with | [_, "(", a, ",", b, ")"] => a == n && b == n | _ => false
  let taken := lines.filterMap fun l => if l.what == .defined && l.name.startsWith s!"{one}." && l.says.head? == some (rootOf defs 64 (whole known.head!.2)) then
      if (termOf l.says).all.any (fun t => t.head.front.isDigit) then none else match (termOf l.says).ends with | [(_, true, x)] => if (rootOf defs 64 x.head).startsWith s!"{one}." || !long' (rootOf defs 64 x.head) then none else some (rootOf defs 64 x.head) | _ => none
    else none
  let some kind := taken.head? | return #["[FAIL] command:commands / code:nothing_taken"]
  unless taken.all (· == kind) do return #[s!"[FAIL] command:commands / code:taken_apart / of:{taken.eraseDups}"]
  let long := lengths lines kind names
  -- The morphism by which a step is told its number is the one that stands before the number where a step is told.
  let given := ((form "step_told" [("number", "#")]).splitOn "(_, #").headD "" |>.toList.reverse.takeWhile nameChar |>.reverse
  let calls' := leaving lines s!"{other}.{String.ofList given}"
  -- A command that leaves the number it is given and has none in the file is given it by the system.
  let calls (n : String) := long.getD (whole n) 0 == 0 && calls'.contains s!"{other}.{(((does.lookup n).getD "").splitOn " ").headD ""}"
  let mut asked : Array (String × Bool × String) := #[]
  let mut there : Std.HashSet String := {}
  for s in seen ++ wrong do
    let fits := known.filter fun (b, _) => b.isPrefixOf s.code
    let some (bytes, name) := fits.foldl (fun m x => match m with | some y => if x.1.length ≥ y.1.length then some x else m | none => some x) none
      | return #[s!"[FAIL] command:commands / code:not_known / bytes:{s.code}"]
    let t := s.stated form fed (calls name) ((does.lookup name).getD "") bytes.length (long.getD (whole name) 0)
    unless there.contains s!"{s.off} {t}" do
      there := there.insert s!"{s.off} {t}"
      asked := asked.push (name, s.off, t)
  let said ← askOf (domains / other) s!"fit {", ".intercalate (asked.toList.map (·.2.2.quote))}"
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
