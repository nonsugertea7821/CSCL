import Text.Exchange.Order.Attester
import Text.Exchange.Order.Announcer
import Text.Exchange.Order.Founder
import Text.Exchange.Order.Profiler
import Text.Exchange.Order.Publisher
import Text.Exchange.Order.Surveyor
import Text.Exchange.Order.Watcher

/-! Lays the domains of this repository and those under cases/input/integration/analysis/reading/login beside one another, reads them, and asks of them what they are for: what
is said in sentences beside a source has to be that source, the program written out from its domain is run, and what was seen of it and of each
of its commands is held against the domains. Then one thing at a time is put in that has to be refused. -/

set_option autoImplicit false

open Lean

namespace Cscl

abbrev Path := System.FilePath

partial def copyInto (source place : Path) : IO Unit := do
  IO.FS.createDirAll place
  for f in ← source.readDir do
    if ← f.path.isDir then copyInto f.path (place / f.fileName)
    else IO.FS.writeBinFile (place / f.fileName) (← IO.FS.readBinFile f.path)

def freshly (dir : Path) : IO Unit := do if ← dir.pathExists then IO.FS.removeDirAll dir

/-- What the repository has: its own domains and those of the standard library, all in one place. -/
def given' (dir : Path) : IO Unit := do
  for w in ["requirement", "description"] do copyInto (".." / (← wayTo w)) dir
  for l in ← librariesIn (".." / "library") do for d in ← suppliedBy l do copyInto d (dir / d.fileName.getD "")

/-- The domains beside one another, to be changed at will. -/
def tree (place : Path) (name : String) : IO Path := do
  freshly (place / name)
  given' (place / name)
  copyInto ("cases" / "input" / "integration" / "analysis" / "reading" / "login") (place / name)
  return place / name

def edit (f : Path) (change : List String → List String) : IO Unit := do
  IO.FS.writeFile f ("\n".intercalate (change ((← IO.FS.readFile f).splitOn "\n")))

def add (f : Path) (l : List String) : IO Unit := do IO.FS.writeFile f ((← IO.FS.readFile f) ++ String.join (l.map (· ++ "\n")))

def keep (l : Array String) (words : List String) : Array String := l.filter fun x => words.any (has x)

def quoted (f : Path) : IO String := return ", ".intercalate (((← IO.FS.lines f).toList).map String.quote)

/-- Each sentence beside a source, in turn, has to be read as the laws of the source that are numbered. -/
def said (at' : Path) (domain name laws : String) : IO (Array String) := do
  let sentences := at' / domain / s!"{name}.en.txt"
  let out ← askOf (at' / domain) s!"hear {← quoted sentences}"
  let head := (keep out ["FAIL", "hold_together"]).map fun l => s!"[INFO] domain:{domain} / {if l.startsWith "[INFO] " then (l.drop 7).toString else l}"
  let read := out.filterMap fun l => if l.startsWith "[OK] text:" then between " / source:\"" "\" / reads:" l else none
  let one (l : String) := " ".intercalate ((l.splitOn " ").filter (!·.isEmpty))
  let there := (← IO.FS.lines (at' / domain / s!"{name}.cscl")).filterMap fun l => do
    let (n :: r) := l.splitOn " = " | none
    guard (n.startsWith s!"{laws}_" && (n.drop (laws.length + 1)).toString.all Char.isDigit)
    return one (" = ".intercalate r)
  if read == there then return head.push s!"[OK] domain:{domain} / sentences:{read.size} / same_as:{name}.cscl"
  let differ := (Array.range (max read.size there.size)).filter fun i => read[i]? != there[i]?
  return (head.push s!"[FAIL] domain:{domain} / code:said_otherwise") ++ differ.map fun i => s!"wanted:{there[i]?.getD ""} / found:{read[i]?.getD ""}"

/-- A program written out as the file it is; what is said of it. -/
def writtenOut (domain file : Path) (words : List String := ["FAIL", "bytes:", "certified_laws:", "bytes_at_once:"]) : IO (Array String) := do
  if ← file.pathExists then IO.FS.removeFile file
  let out ← askOf domain s!"write runnable by file.part_of file.stands_at file.worth file.followed_by assembly.starts to {file.toString.quote}" file
  if ← file.pathExists then runnable file
  return keep out words

/-- What of the head of a program is of the login alone is taken from its words. -/
def bared (lexicon : Path) (more : List (String × String)) : IO Unit := do
  edit lexicon fun l => l.filter fun x => !(x.endsWith " of assembly.piece" && ["closing", "bounding", "checking", "doublingTest", "hearing", "listening"].any fun w => has x s!"\"{w}\"")
  add lexicon (more.map fun (n, t) => s!"noun {n} \"{t}\" of assembly.piece")

/-- A tree in which the program is another: of the source `source`, in a domain of the name `name`. -/
def other (place : Path) (name dir source : String) (more : List (String × String)) : IO Path := do
  let at' ← tree place name
  IO.FS.removeFile (at' / "program" / "program.cscl")
  if dir != "program" then IO.FS.rename (at' / "program") (at' / dir)
  IO.FS.writeFile (at' / dir / source) (← IO.FS.readFile ("cases" / "input" / "integration" / "program" / source))
  bared (at' / dir / "en.lexicon") more
  return at'

def least (place : Path) (name : String) (wanted : Nat) (change : Path → IO Unit) : IO (Array String) := do
  let at' ← other place name "program" "ending.cscl" [("exit", "last")]
  change at'
  let file := place / s!"{name}.out"
  let out ← writtenOut (at' / "program") file
  unless ← file.pathExists do return out.push s!"[INFO] program:{name} / written:no"
  let some (_, code) ← ran file [] | return out.push s!"[FAIL] program:{name} / code:does_not_end"
  return out.push s!"{if code.toNat == wanted then "[OK]" else "[FAIL]"} program:{name} / exits_with:{code}"

/-- What a program is written with is made wrong in one place after the other: the kernel refuses each, and where is told. -/
def faulty (place : Path) : IO (Array String) := do
  let at' ← other place "faulty" "program" "ending.cscl" [("exit", "last")]
  let file := place / "faulty.out"
  return keep (← askOf (at' / "program") s!"write runnable by file.part_of file.stands_at file.worth file.followed_by assembly.starts to {file.toString.quote} faulty" file) ["FAIL", "fault:"]

/-- So many parts of twelve commands, joined by laws and not by words: each ends at a command that is marked with its number, and a law tells what comes after
the one so marked. No word of a part reaches those of the next, so a program can be longer than the 48 commands that one word can tell. -/
def partChain (n : Nat) : List (String × String) × List String :=
  let letter (i : Nat) := s!"{Char.ofNat (97 + i / 26)}{Char.ofNat (97 + i % 26)}"
  let move (after : String) := s!"assembly.mov_di \{ assembly.before(_, assembly.four \{ assembly.given(_, 7), assembly.before(_, {after}) }) }"
  let pairs (s : Nat) := if s + 1 == n then 6 else 5
  let opening (s : Nat) := s!"part{s}_{pairs s - 1}"
  let last (s : Nat) := if s + 1 == n then "exit" else s!"end{s}"
  let each := List.range n
  let joined := List.range (n - 1)
  (joined.flatMap (fun s => [(s!"cut{s}", s!"cutting{letter s}"), (s!"end{s}", s!"ending{letter s}")]) ++
    each.flatMap (fun s => (List.range (pairs s)).map fun i => (s!"part{s}_{i}", s!"stretching{letter s}{letter i}")),
   ["one_mark = assembly.piece[all] : assembly.piece { marks[..1](_, number.integer) }"] ++
   joined.flatMap (fun s => [s!"cut{s} = assembly.four \{ assembly.given(_, 7), marks(_, {s}) }", s!"end{s} = assembly.mov_di \{ assembly.before(_, cut{s}) }"]) ++
   each.flatMap (fun s => (List.range (pairs s)).map fun i => s!"part{s}_{i} = {move (move (if i == 0 then last s else s!"part{s}_{i - 1}"))}") ++
   [s!"code = assembly.preparing \{ assembly.before(_, assembly.four \{ assembly.given(_, 7), assembly.before(_, {opening 0}) }) }"] ++
   joined.map fun s => s!"joint{s} = cut{s}[all] : cut{s} \{ assembly.before(_, {opening (s + 1)}) }")

/-- So many jumps, one after the other, each to the command that comes next. -/
def jumpChain (n : Nat) : List (String × String) × List String :=
  let each := List.range n
  let goal (i : Nat) := if i == 0 then "exit" else s!"assembly.preparing \{ assembly.before(_, pass{i - 1}) }"
  (each.flatMap fun i => let c := Char.ofNat (97 + i); [(s!"telling{i}", s!"reporting{c}"), (s!"pass{i}", s!"passing{c}")],
   (each.flatMap fun i =>
    [s!"telling{i} = assembly.mov_di \{ assembly.before(_, assembly.four \{ assembly.given(_, {i + 5}), assembly.before(_, {goal i}) }) }",
     s!"pass{i} = assembly.hop \{ assembly.before(_, assembly.high \{ assembly.before(_, assembly.jumping \{ assembly.before(_, telling{i}) }) }) }"]) ++
   [s!"code = assembly.preparing \{ assembly.before(_, assembly.four \{ assembly.given(_, 7), assembly.before(_, {goal n}) }) }"] ++
   each.map fun i => s!"goes_{i + 1} = pass{i}[all] : pass{i} \{ assembly.goes_to(_, telling{i} \{ assembly.piece_of(_, file.file \{ assembly.piece_of(_pass{i}, _) }) }) }")

def exiting : String := "exit = assembly.mov_ax { assembly.before(_, assembly.four { assembly.given(_, 60), assembly.before(_, assembly.syscall { assembly.before[0](_, assembly.piece) }) }) }"

/-- What is told to mark the parts of a program by. -/
def marking : List (String × String) := [("marks = morphism(assembly.piece, number.integer)", "verb marks \"mark\" s")]

/-- The program that ends with a number, made of these commands. -/
def chainedAt (place : Path) (named : String) (rows : List (String × String) × List String) (own : List (String × String)) : IO Path := do
  let at' ← other place named named "ending.cscl" (("exit", "last") :: rows.1)
  edit (at' / named / "ending.cscl") fun l => own.map (·.1) ++ l.flatMap fun x => if x.startsWith "exit = " then [exiting] else if x.startsWith "code = " then rows.2 else [x]
  add (at' / named / "en.lexicon") (own.map (·.2))
  return at' / named

/-- A jump that is told by a law where it goes. -/
def jumping (after : String) : String := s!"leap = assembly.hop \{ assembly.before(_, assembly.high \{ assembly.before(_, assembly.jumping \{ assembly.before(_, {after}) }) }) }"
def goingTo (goal : String) : String := s!"leaps = leap[all] : leap \{ assembly.goes_to(_, {goal} \{ assembly.piece_of(_, file.file \{ assembly.piece_of(_leap, _) }) }) }"

/-- So many parts, where a jump in each from `start` on goes back into the midst of the first part, all told so by one law. `single`: a law tells that a file has
one such command only. -/
def loopChain (single : Bool) (start n : Nat) : List (String × String) × List String :=
  let (nouns, rows) := partChain n
  let jumps := (List.range n).filter (start ≤ ·)
  let last (s : Nat) := if s + 1 == n then "exit" else s!"end{s}"
  (("leap", "crossing") :: jumps.flatMap (fun s => let c := Char.ofNat (97 + s); [(s!"leap{s}", s!"crossing{c}"), (s!"back{s}", s!"repeating{c}")]) ++ nouns,
   "leap = assembly.hop { marks(_, 99) }" :: rows.flatMap (fun x => match jumps.find? fun s => x.startsWith s!"part{s}_0 = " with
      | some s => [s!"leap{s} = assembly.hop \{ marks(_, 99), assembly.before(_, assembly.high \{ assembly.before(_, assembly.jumping \{ assembly.before(_, {last s}) }) }) }",
        s!"back{s} = assembly.preparing \{ assembly.before(_, leap{s}) }", x.replace s!"assembly.before(_, {last s})" s!"assembly.before(_, back{s})"]
      | none => [x]) ++
    (if single then ["one_goal = file.file[all] : file.file { assembly.piece_of[..1](part0_0, _) }"] else []) ++ [goingTo "part0_0"])

/-- What is built in stages is what is built at once: of a program in three parts, where a jump in the first goes to the last, of one where a jump in the last goes back
into the midst of the first, of one where jumps in three of four parts do, and of one in which some jump to the command that comes next. Where no law tells that a file has one such command only, more than
one may be what the jump back goes to: such a program is not written. And of eight such parts it is still seen that what is told of them holds together. -/
def staged (place : Path) : IO (Array String) := do
  let mut out := #[]
  let (nouns, rows) := partChain 3
  let onward := rows.flatMap (fun x => if x.startsWith "code = " then
    [jumping "part0_4", "code = assembly.preparing { assembly.before(_, assembly.four { assembly.given(_, 7), assembly.before(_, assembly.preparing { assembly.before(_, leap) }) }) }"] else [x]) ++ [goingTo "part2_5"]
  for (name, rows, own) in [("crossed", (("leap", "crossing") :: nouns, onward), marking), ("returned", loopChain true 2 3, marking), ("repeated", loopChain true 1 4, marking), ("unmarked", loopChain false 2 3, marking), ("hopped", jumpChain 2, [])] do
    let at' ← chainedAt place name rows own
    let file := place / s!"{name}.out"
    let how := if name == "unmarked" then "" else " staged"
    out := out ++ keep (← askOf at' s!"write runnable by file.part_of file.stands_at file.worth to {file.toString.quote}{how}" file) ["FAIL", "stages_of:"]
  let long ← chainedAt place "returned_8" (loopChain true 7 8) marking
  return out ++ (keep (← askOf long "") ["FAIL", "hold_together:"]).map fun l => if has l "hold_together:yes" then "[OK] stages_of:returned_8 / hold_together:yes" else l

/-- One instruction and its number more: no other line changes. -/
def more (at' : Path) : IO Unit := do
  edit (at' / "program" / "ending.cscl") fun l => l.flatMap fun x => if x.startsWith "code = " then
    ["first = assembly.mov_di { assembly.before(_, assembly.four { assembly.given(_, 7), assembly.before(_, exit) }) }",
     "code = assembly.mov_ax { assembly.before(_, assembly.four { assembly.given(_, 9), assembly.before(_, first) }) }"] else [x]
  add (at' / "program" / "en.lexicon") ["noun first \"former\" of assembly.piece"]

/-- What is told in the manifest that stands beside a file. -/
def checkedManifest (name : String) (file : Path) : IO (Array String) := do
  let bad (code : String) := #[s!"[FAIL] manifest_of:{name} / code:{code}"]
  let .ok told := Json.parse (← IO.FS.readFile (manifestOf file)) | return bad "no_json"
  let at' (j : Json) (keys : List String) : Json := keys.foldl (fun j k => (j.getObjVal? k).toOption.getD .null) j
  let each (j : Json) : List Json := (j.getArr?.toOption.getD #[]).toList
  let text (j : Json) : String := (j.getStr?).toOption.getD j.compress
  let inRow (l : List Json) : String := s!"[{", ".intercalate (l.map text)}]"
  let subject := (each (at' told ["subject"])).map fun s => text (at' s ["digest", "sha256"])
  unless subject == [sha256 (← IO.FS.readBinFile file)] do return bad "other_file"
  let said := at' told ["predicate"]
  let named (j : Json) := (each j).map (at' · ["name"])
  let digests := (each (at' said ["dependencies"])).flatMap (fun l => each (at' l ["domains"])) ++ each (at' said ["sources"]) |>.flatMap fun d => each (at' d ["files"])
  if digests.isEmpty || digests.any fun f => (text (at' f ["digest", "sha256"])).length != 64 then return bad "source_without_digest"
  let mut out := #[s!"[INFO] manifest_of:{name} / type:{text (at' told ["_type"])} / subject:{inRow (named (at' told ["subject"]))} / predicate:{inRow [at' told ["predicateType"]]}"]
  for l in each (at' said ["dependencies"]) do out := out.push s!"[INFO] manifest_of:{name} / dependency:{text (at' l ["name"])} / domains:{inRow (named (at' l ["domains"]))}"
  let ties := each (at' said ["dictionaries"])
  if ties.isEmpty || ties.any fun f => (text (at' f ["digest", "sha256"])).length != 64 then return bad "dictionary_without_digest"
  out := out.push s!"[INFO] manifest_of:{name} / dictionaries:{inRow (ties.map (at' · ["name"]))}"
  -- That it was run and what came of it is told elsewhere: a manifest is of the file alone.
  let runs := (["result", "passedTests", "failedTests", "configuration"].filter fun k => (said.getObjVal? k).toOption.isSome)
  out := out.push s!"[INFO] manifest_of:{name} / told_of_runs:[{", ".intercalate runs}]"
  return out.push s!"[INFO] manifest_of:{name} / sources:{inRow (named (at' said ["sources"]))} / unclaimed:{inRow (each (at' said ["unclaimed"]))} / assumptions:{inRow (each (at' said ["assumptions"]))} / interpretations_of:{inRow ((each (at' said ["interpretations"])).map (at' · ["domain"]))}"

/-- The number a file is known by, for some whose number is known: none, a word, and as many bytes as stand on each side of a block. -/
def knownAnswers : IO (Array String) := do
  let same (n : Nat) (want : String) : String :=
    let got := sha256 ⟨Array.replicate n 97⟩
    s!"[{if got == want then "OK" else "FAIL"}] sha256:{n}_bytes"
  return #[same 0 "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
    same 1 "ca978112ca1bbdcafac231b39a23dc4da786eff8147c4e72b9807785afee48bb",
    same 55 "9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318",
    same 56 "b35439a4ac6f0948b6d6f9e3c6af0f5f590ce20f1bde7090ef7970686ec6738a",
    same 63 "7d3e74a05d7db15bce4ad9ec0658ea98e3f06eeecf16b4c6fff2da457ddc2f34",
    same 64 "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb",
    same 65 "635361c48bb9eab14198e76ea8ab7f1a41685d6ad62aa9146d301d4f17eb0ae0",
    same 1000 "41edece42d63e8d9bf515a9ba6932e1c20cbc9f5a5d134645adb5db1b9737ea3"]

/-- Is what writing a program allocates within what is allowed for it? That is told of the input and the backend alone, and time is not. Where it
is above, to make it less comes before what else there is to do; more is allowed only by who changes the number. -/
def withinCeiling (program : String) (lines : Array String) : IO String := do
  let some (_, ceiling, _) := (← ceilings).find? (·.1 == program) | return s!"[FAIL] program:{program} / code:no_ceiling / file:cases/expectation/bound/allocations.txt"
  let some found := lines.findSome? fun l => ((l.splitOn " / allocations:")[1]?).bind (·.toNat?) | return s!"[FAIL] program:{program} / code:not_counted"
  return if found ≤ ceiling then s!"[OK] program:{program} / allocations_within:{ceiling}" else s!"[FAIL] program:{program} / code:above_ceiling / allocations:{found} / ceiling:{ceiling}"

/-- What the README tells one to do first: lay a new program down, write it out and run it. It is told in words that no system has of its own:
which commands it takes is told in the interpretations. With another number in it, and nothing else changed, it gives that. For the other
system it is written out too; it is run where that system is. -/
def made (place : Path) : IO (Array String) := do
  let dir := place / "made"
  freshly dir
  copyInto (".." / "library") (dir / "library")
  let mut out := (← again ["new", (dir / "domain" / "hello").toString]).map (·.replace s!"{dir}/" "")
  for (settled, gives) in [("hello_linux", 0), ("hello_linux", 7), ("hello_windows", 7)] do
    edit (dir / "domain" / "hello" / "hello.cscl") (·.map (·.replace "(_, 0)" s!"(_, {gives})"))
    let file := place / s!"{settled}_{gives}"
    if ← file.pathExists then IO.FS.removeFile file
    let told ← again ["write", (dir / "configuration" / settled).toString, file.toString]
    out := (out ++ keep told ["FAIL", "bytes:", "certified_laws:", "bytes_at_once:"]).push (← withinCeiling settled told)
    unless ← file.pathExists do out := out.push s!"[FAIL] program:{settled} / written:no"; continue
    out := out ++ (← checkedManifest settled file)
    if gives == 7 then out := out ++ keep (← askOf (dir / "configuration" / settled) "") [" untested:"]
    if settled.endsWith "linux" then out := out.push s!"[INFO] program:{settled} / exits_with:{((← ran file []).map (·.2.toNat)).getD 256}"
  -- What each gives is held against what is expected of it. The one for the other system is not run here: that is neither good nor bad.
  let expected := dir / "expectation" / "hello_linux"
  let tried (settled : String) : IO (Array String) := do
    let file := place / s!"{settled}_7"
    let said ← again ["test", (dir / "configuration" / settled).toString, file.toString]
    let result := (← (try some <$> IO.FS.readFile (attestationOf file) catch _ => pure none)).bind fun t => (Json.parse t).toOption
    let told := (result.bind fun j => ((j.getObjVal? "predicate").bind (·.getObjValAs? String "result")).toOption).getD "none"
    -- What it says it is of: the file, the system it ran on, and what it was held against.
    let field (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD .null
    let names (j : Json) : List String := (j.getArr?.toOption.getD #[]).toList.filterMap fun x => (x.getObjValAs? String "name").toOption
    let seen := result.map fun j =>
      let on := names (field (field j "predicate") "configuration")
      let row (l : List String) := s!"[{", ".intercalate l}]"
      s!"[INFO] attestation_of:{settled} / subject:{row (names (field j "subject"))} / on:{row (on.filter (· == "environment"))} / against:{row (on.filter (· != "environment"))}"
    return said ++ seen.toArray |>.push s!"[INFO] program:{settled} / attested:{told}"
  if !System.Platform.isWindows then
    out := out ++ (← tried "hello_linux")
    IO.FS.writeFile (expected / "ends.json") "{ \"exitCode\": 7 }\n"
    out := out ++ (← tried "hello_linux") ++ (← tried "hello_windows")
    IO.FS.writeFile (expected / "slip.json") "{ \"exitcode\": 7 }\n"
    out := out ++ (← tried "hello_linux")
  -- One that takes the program, and none of the interpretations by which a file is made of it, is refused: it is told which there are.
  let bare := dir / "configuration" / "hello_bare"
  copyInto (dir / "configuration" / "hello_linux") bare
  IO.FS.writeFile (bare / "runnable.cscl") "runnable = file.file { os_assembly.performs(_, hello.finish) }\n"
  -- What is refused leaves neither the file nor the manifest that stood there.
  let file := place / "hello_linux_7"
  let _ ← again ["write", bare.toString, file.toString]
  out := out.push s!"[INFO] program:hello_bare / written:{if ← file.pathExists then "yes" else "no"} / manifest:{if ← (manifestOf file).pathExists then "yes" else "no"}"
  return out ++ (keep (← askOf bare "") ["[FAIL]", "chosen:none"]).map (·.replace s!"{dir}/" "")

/-- What is told of the numbers below one that is written, and that no number is held against one that is not written. -/
def limit (place : Path) : IO (Array String) := do
  let dir := place / "limit"
  freshly dir
  copyInto (".." / "library" / "primitive" / "number" / "number") (dir / "number")
  IO.FS.createDir (dir / "box")
  for f in ["box.cscl", "en.lexicon"] do IO.FS.writeFile (dir / "box" / f) (← IO.FS.readFile ("cases" / "input" / "integration" / "analysis" / "reading" / "box" / f))
  let out := keep (← askOf (dir / "box") s!"why {← quoted ("cases" / "input" / "integration" / "analysis" / "reading" / "box" / "below.why")}") ["FAIL", "why:", "hold_together"]
  add (dir / "box" / "box.cscl") ["loose = box { sized(_, number.integer { number.below(_, number.integer) }) }"]
  return out ++ ((← askOf (dir / "box") "").filter failed).extract 0 1

/-- An answer that is kept is given again only while nothing it is made of has changed: neither the domain nor one it rests on. When that is
taken back, it is the first answer again; a file that was written with it is there again too. -/
def cacheInvalidation (place : Path) : IO (Array String) := do
  let dir := place / "reused"
  freshly dir
  for d in ["base", "box"] do IO.FS.createDirAll (dir / d)
  IO.FS.writeFile (dir / "base" / "base.cscl") "thing = object\nholds = morphism(thing, thing)\nlaw = thing[all] : thing { holds[1..](_, thing) }\n"
  IO.FS.writeFile (dir / "base" / "en.lexicon") "noun thing \"thing\" with plural\nverb holds \"hold\" s\n"
  IO.FS.writeFile (dir / "box" / "box.cscl") "box = base.thing { base.holds[2..](_, base.thing) }\n"
  IO.FS.writeFile (dir / "box" / "en.lexicon") "noun box \"box\" with plural\n"
  -- A box is told of with a number, so that each of the three makes the answer another.
  let answer := askOf (dir / "box") "why \"base.thing[all] : base.thing { base.holds(_, base.thing) }\", \"box[all] : base.thing { base.holds[2..](_, base.thing) }\""
  let original ← answer
  let mut out := #[s!"[INFO] reused:first / follows:{original.any (·.startsWith "[YES]")}"]
  for (what, file, line) in [("below", dir / "base" / "base.cscl", "law = "), ("words", dir / "base" / "en.lexicon", "verb holds"), ("own", dir / "box" / "box.cscl", "box = ")] do
    let before ← IO.FS.readFile file
    edit file (·.map fun l => if l.startsWith line then (l.replace "[1..]" "[..1]").replace "\"hold\"" "\"keep\"" |>.replace "[2..]" "" else l)
    let changed ← answer
    IO.FS.writeFile file before
    out := out.push s!"[INFO] reused:{what} / changed:{if changed == original then "same" else "other"} / taken_back:{if (← answer) == original then "same" else "other"}"
  let file := place / "reused.out"
  let made (text : String) (of : String) := do
    if ← file.pathExists then IO.FS.removeFile file
    let _ ← memoized of file (do IO.FS.writeFile file text; return (#["[INFO] made"], []))
    IO.FS.readFile file
  let key := s!"reused {(← IO.getRandomBytes 8).toUInt64LE!}"
  let (a, b, c) := (← made "one" key, ← made "two" key, ← made "two" (key ++ "1"))
  out := out.push s!"[INFO] reused:file / again:{a == b} / of_another:{if a == c then "same" else "other"}"
  -- An answer that is given again is charged at what it was read at; what lies beside it in the cache, above every ceiling, is no matter of this check.
  let (own, stray) := ("reused.cost", "stray.cost")
  let told (name : String) : IO Bool := return (← charged).any (·.fileName == some name)
  IO.FS.writeFile ((← cacheDir) / own) ""
  IO.FS.writeFile ((← cacheDir) / stray) "[COST] of:ask / allocations:999999999999 / words:1\n"
  let answer := memoized s!"{key}2" none (return (#["[INFO] made"], [own]))
  let _ ← answer
  if let some dir := ← ledger then IO.FS.removeFile (dir / own)
  let _ ← answer
  out := out.push s!"[INFO] reused:cost / told_again:{← told own} / told_of_others:{← told stray}"
  IO.FS.removeFile ((← cacheDir) / stray)
  return out

/-- The program: written out, watched by the command, and held against what is wanted of a login; four things not seen are put in. -/
def login (place at' : Path) : IO (Array String) := do
  let file := place / "program"
  let out ← writtenOut (at' / "program") file
  let watching ← IO.asTask (again ["commands", at'.toString, file.toString, "42", "program"])
  let seen ← observed file
  let (alone, after) := (seen.filter (·.after.isNone), seen.filter (·.after.isSome))
  let none' : Array Seen := #[{ fed := 120, given := 1, exits := 3 }, { fed := 42, given := 3, exits := 0 }, { fed := 42, given := 1, exits := 2 }, { fed := 120, given := 0, exits := 0 }]
  let form ← observationForms
  let asked := ", ".intercalate ((alone ++ none' ++ after).toList.map fun s => (s.stated form).quote)
  let held ← askOf (at' / "login_system") s!"fit {asked} review"
  return out ++ keep held ["FAIL", " fits:", " interpretation:", " untested:"] ++ (← IO.ofExcept (← IO.wait watching))

/-- A program of its own domain, what it is to give back for what it is told and fed, and each of its commands. -/
def told (place : Path) (name : String) (nouns : List (String × String)) (tries : Path → IO (Array String)) : IO (Array String) := do
  let at' ← other place name name s!"{name}.cscl" nouns
  let file := place / s!"{name}.out"
  let out ← writtenOut (at' / name) file ["FAIL", "bytes:", "certified_laws:", "bytes_at_once:", "hold_together"]
  return out ++ (← tries file) ++ (← again ["commands", at'.toString, file.toString, "120", name])

def ends (r : Option (ByteArray × UInt32)) (want : ByteArray) (code : Option UInt32 := none) : Bool :=
  match r with | some (b, c) => b.data == want.data && code.all (· == c) | none => false

/-- It goes back to where it was: it repeats what it is fed, one byte at a time, until there is no more. -/
def echo (place : Path) : IO (Array String) :=
  told place "echo" [("finish", "finish"), ("quit", "quit"), ("one_byte", "one-byte"), ("to_turn", "rejoining"), ("to_finish", "outgoing"), ("leaving", "departing"), ("send", "send"), ("answer", "answer"), ("judge", "judge"), ("ask", "ask"), ("turn", "turn")] fun file => do
    let long := (← IO.FS.readBinFile ("tool" / "watch.rs")) ++ (← IO.FS.readBinFile file)
    #[("0", ByteArray.empty), ("256", ⟨(Array.range 256).map (·.toUInt8)⟩), ("long", long)].mapM fun (n, fed) => do
      return if ends (← ran file [] fed) fed (some 0) then s!"[OK] program:echo / fed:{n} / given_back:same" else s!"[FAIL] program:echo / fed:{n}"

/-- It reads what it is told when it is started: it goes along it, a byte at a time, to the zero at its end. -/
def tellIt (place : Path) : IO (Array String) :=
  told place "tell" [("finish", "finish"), ("quit", "quit"), ("one_byte", "one-byte"), ("to_judge", "rejoining"), ("send", "send"), ("answer", "answer"), ("judge", "judge"), ("at_start", "starting"), ("at_byte", "parting")] fun file => do
    let long := ((← IO.FS.readFile ("cases" / "input" / "integration" / "program" / "tell.cscl")).dropEndWhile (· == '\n')).toString
    let all ← #["", "x", "two words", long].mapM fun w => do
      let state := if ends (← ran file [w, "further"]) w.toUTF8 then ("[OK]", " / given_back:same") else ("[FAIL]", "")
      return s!"{state.1} program:tell / told:{w.utf8ByteSize}{state.2}"
    return all.push (if ends (← ran file []) .empty then "[OK] program:tell / told:nothing / given_back:nothing" else "[FAIL] program:tell / told:nothing")

/-- It writes its two words with a colon between them: one paragraph writes all three, and goes back each time to where it was called from. The
colon stands in the file itself. -/
def pair (place : Path) : IO (Array String) :=
  told place "pair" [("finish", "parting"), ("quit", "quit"), ("one_byte", "one-byte"), ("colon", "colon"), ("back", "backing"), ("to_tell", "heading"), ("send", "send"), ("answer", "answer"), ("tell", "tell"), ("between", "middling"), ("more", "further"), ("later", "later"),
      ("at_start", "starting"), ("at_later", "following"), ("at_byte", "biting"), ("opening", "first"), ("middle", "central"), ("closing", "final"), ("to_finish", "outgoing"), ("leaving", "departing")] fun file =>
    #[("key:value", ["key", "value"]), ("key:", ["key"]), ("", []), (":b c", ["", "b c", "further"])].mapM fun (want, args) => do
      return if ends (← ran file args) want.toUTF8 (some 0) then s!"[OK] program:pair / told:{args.length} / given_back:\"{want}\"" else s!"[FAIL] program:pair / told:{args.length}"

/-- A program given line by line in place of the last two of the least one. -/
def laid (place : Path) (name : String) (nouns : List (String × String)) (rows : List String) : IO (Array String × Bool) := do
  let at' ← other place name "program" "ending.cscl" nouns
  edit (at' / "program" / "ending.cscl") fun l => l.flatMap fun x => if x.startsWith "exit = " then [] else if x.startsWith "code = " then rows else [x]
  let file := place / s!"{name}.out"
  let out ← writtenOut (at' / "program") file
  return (out, ← file.pathExists)

/-- What is told of no place is not used: a program that uses it is not written out. The first tells nothing of what it exits with. The next goes
past the command that tells it, so only one of its two ways is told; going to that command, it is. -/
def unsafely (place : Path) (name : String) : IO (Array String) := do
  let goal := if name == "told" then "telling" else "exit"
  let rows := if name == "untold" then ["code = assembly.preparing { assembly.before(_, assembly.four { assembly.given(_, 7), assembly.before(_, exit) }) }"] else
    ["telling = assembly.mov_di { assembly.before(_, assembly.four { assembly.given(_, 5), assembly.before(_, exit) }) }",
     "skip = assembly.hop { assembly.before(_, assembly.high { assembly.before(_, assembly.jumping { assembly.before(_, telling) }) }) }",
     "code = assembly.preparing { assembly.before(_, skip) }",
     s!"once_1 = file.file[all] : file.file \{ assembly.piece_of[..1]({goal}, _) }",
     s!"goes_1 = skip[all] : skip \{ assembly.goes_to(_, {goal} \{ assembly.piece_of(_, file.file \{ assembly.piece_of(_skip, _) }) }) }"]
  let (out, written) ← laid place name [("exit", "last"), ("telling", "reporting"), ("skip", "skipping")] (exiting :: rows)
  unless written do return out.push s!"[INFO] program:{name} / written:no"
  return out.push s!"[INFO] program:{name} / exits_with:{((← ran (place / s!"{name}.out") []).map (·.2.toNat)).getD 256}"

/-- Nothing is read or written but where there is something: what stands in the way is the law that is named. A place that may be none, one past
the end, the count of what was told taken for a place, more taken away than there is, more written than one byte, a jump to a number, a return to
what is no place to go back to, a text that has no end, a jump into a text. The last is right: the same, with an end. -/
def astray (place : Path) (name : String) : IO (Array String) := do
  let start (rest : String) := s!"code = assembly.{rest}"
  let writes (n : Nat) := ["telling = assembly.pointing { assembly.before(_, assembly.syscall { assembly.before(_, leaving) }) }",
    s!"long = assembly.preparing \{ assembly.before(_, assembly.four \{ assembly.given(_, {n}), assembly.before(_, telling) }) }",
    start "mov_di { assembly.before(_, assembly.four { assembly.given(_, 1), assembly.before(_, assembly.mov_ax { assembly.before(_, assembly.four { assembly.given(_, 1), assembly.before(_, long) }) }) }) }"]
  let text (closed : Bool) (goal : String) :=
    let after := if closed then "assembly.one { assembly.given(_, 0), assembly.before(_, leaving) }" else "leaving"
    let goes (n : Nat) (w goal : String) := s!"goes_{n} = {w}[all] : {w} \{ assembly.goes_to(_, {goal} \{ assembly.piece_of(_, file.file \{ assembly.piece_of(_{w}, _) }) }) }"
    [s!"text = assembly.one \{ assembly.given(_, 58), assembly.before(_, {after}) }",
     "to_leave = assembly.hop { assembly.before(_, assembly.high { assembly.before(_, assembly.jumping { assembly.before(_, text) }) }) }",
     "quoting = assembly.cited { assembly.before(_, assembly.high { assembly.before(_, assembly.preparing { assembly.before(_, to_leave) }) }) }",
     start "citing { assembly.before(_, quoting) }",
     "once_1 = file.file[all] : file.file { assembly.piece_of[..1](leaving, _), assembly.piece_of[..1](text, _) }",
     goes 1 "to_leave" goal, goes 2 "quoting" "text"]
  let rows := match name with
    | "none" => ["look = assembly.looking { assembly.before(_, assembly.one { assembly.given(_, 0), assembly.before(_, leaving) }) }",
        start "popping { assembly.before(_, assembly.taking { assembly.before(_, look) }) }"]
    | "end" => [start "pointing { assembly.before(_, assembly.stepping { assembly.before(_, leaving) }) }"]
    | "count" => [start "taking { assembly.before(_, leaving) }"]
    | "under" => [start "popping { assembly.before(_, assembly.popping { assembly.before(_, assembly.popping { assembly.before(_, assembly.popping { assembly.before(_, leaving) }) }) }) }"]
    | "long" => writes 2
    | "short" => writes 1
    | "home" => [start "popping { assembly.before(_, assembly.returning { assembly.before(_, leaving) }) }"]
    | "open" => text false "leaving"
    | "into" => text true "text"
    | "closed" => text true "leaving"
    | _ => [start "preparing { assembly.before(_, assembly.four { assembly.given(_, 7), assembly.before(_, assembly.jumping { assembly.before(_, leaving) }) }) }"]
  let nouns := [("exit", "last"), ("leaving", "departing"), ("telling", "reporting"), ("long", "lengthy"), ("look", "peering"), ("text", "letter"), ("to_leave", "heading"), ("quoting", "quoting")]
  let (out, written) ← laid place s!"far_{name}" nouns
    (exiting :: "leaving = assembly.mov_di { assembly.before(_, assembly.four { assembly.given(_, 5), assembly.before(_, exit) }) }" :: rows)
  let short := out.map fun l => ((if l.startsWith "error: " then (l.drop 7).toString else l).splitOn " / thing:").headD ""
  return #[s!"[INFO] program:far_{name} / written:{if written then "yes" else "no"}"] ++ short

/-- One thing put in a file that has to be refused. -/
def wrong (place : Path) (name file what : String) : IO (Array String) := do
  let at' ← tree place name
  add (at' / file) [what]
  return #[s!"[INFO] put_in:\"{what}\" / file:{file}"] ++ ((← askOf (at' / "login_system") "").filter failed).extract 0 1

/-- What a program is to do is told in a domain of its own, and the program is an interpretation of it: one that does otherwise is not written. -/
def specified (place : Path) (name : String) (gives : Nat) (leaving : String := " ") : IO (Array String) := do
  let at' ← tree place name
  copyInto ("cases" / "input" / "integration" / "program" / "hello") at'
  let dir := at' / "hello_assembly"
  IO.FS.writeFile (dir / "runnable.cscl") (← IO.FS.readFile (at' / "program" / "runnable.cscl"))
  bared (at' / "program" / "en.lexicon") []
  add (dir / "en.lexicon") (← IO.FS.lines (at' / "program" / "en.lexicon")).toList
  edit (dir / "main.cscl") (·.map (·.replace "given(_, 0)" s!"given(_, {gives})"))
  edit (dir / "interpretation.cscl") (·.filter fun l => !l.startsWith leaving)
  let file := place / s!"{name}.out"
  let out := (← writtenOut dir file).map fun l => (l.splitOn " / thing:").headD ""
  unless ← file.pathExists do return (out ++ (← out.mapM (located dir)).flatten).push s!"[INFO] program:{name} / written:no"
  return out.push s!"[INFO] program:{name} / exits_with:{((← ran file []).map (·.2.toNat)).getD 256}"

/-- A guarantee of which the genus of the file does not tell is named when it is written out; one of which it does, is not. The guarantee
takes the place of the law that says the same of every file: beside that law it would tell nothing apart. -/
def promised (place : Path) (name genus : String) : IO (Array String) :=
  least place name 42 fun t => do
    edit (t / "assembly" / "places.cscl") (·.map fun l => if l.startsWith "kept " then "settled = file.file { piece_of[0](piece { needs(_, number.integer { bare(_piece, _) }) }, _) }" else l)
    add (t / "assembly" / "en.lexicon") ["noun settled \"settled\" of file.file"]
    -- What Linux loads is told by the word that is replaced here, so the form of the file is told by one of the program's own.
    edit (t / "program" / "runnable.cscl") ("imaged = executable.executable { executable.last_of(executable_elf.closing, _) }" :: ·)
    add (t / "program" / "en.lexicon") ["noun imaged \"imaged\" of executable.executable"]
    edit (t / "program" / "runnable.cscl") (·.map (·.replace "executable_linux.loaded {" s!"{genus} \{ assembly_executable.written(imaged, _), assembly_linux.executes(linux.process, _),"))

/-- Domains where they stand: one's own may rest on what a library supplies, but not the other way about, nor the standard library on another;
nothing rests on a configuration; a library defines one domain, and stands under where it comes from; and a name is that of one domain. -/
def supplied (place : Path) : IO (Array String) := do
  let mut out := #[]
  for (name, tried, on) in [("resting", "domain/box", ""), ("turned", "library/other/box/box", "domain/crate"), ("leaning", "library/standard/box/box", "library/other/crate/crate"),
      ("lumped", "library/other/box/box", "library/other/box/crate"), ("misnamed", "library/other/shelf/box", ""), ("shallow", "library/standard/box", ""),
      ("twice", "domain/box", "domain/number"), ("inward", "domain/box", "domain/backend/description/crate"), ("settled", "domain/box", "configuration/crate"),
      ("barren", "library/other/box/box", ""), ("borrowed", "library/other/box/box", ""), ("lawless", "library/other/box/box", ""), ("idle", "domain/box", "")] do
    let dir := place / s!"supplied_{name}"
    freshly dir
    copyInto (".." / "library" / "primitive" / "number" / "number") (dir / "library" / "primitive" / "number" / "number")
    let lay (at' : String) (lines words : List String) : IO Unit := do
      let to' := System.FilePath.mk s!"{dir}/{at'}"
      IO.FS.createDirAll to'
      IO.FS.writeFile (to' / "it.cscl") ("\n".intercalate lines ++ "\n")
      IO.FS.writeFile (to' / "en.lexicon") ("\n".intercalate words ++ "\n")
    let under := if on.endsWith "crate" then ["lies_in = morphism(box, crate.crate)"] else []
    -- One that declares no object of its own, and one whose morphism goes between what others declare.
    let own := if name == "barren" then [] else ["box = object"]
    let sized := if ["barren", "borrowed"].contains name then "sized = morphism(number.integer, number.integer)" else "sized = morphism(box, number.integer)"
    -- One of which no law speaks.
    let laws := if name == "lawless" then [] else if name == "idle" then ["small = box { sized(_, 1) }"] else
      [s!"one_size = {if ["barren", "borrowed"].contains name then "number.integer[all] : number.integer" else "box[all] : box"} \{ sized[..1](_, number.integer) }"]
    lay tried (own ++ [sized] ++ under ++ laws) ((own.map fun _ => "noun box \"box\" with plural") ++ (if name == "idle" then ["noun small \"small\" of box"] else []) ++ ["verb sized \"measure\" s"] ++ under.map fun _ => "verb lies_in \"lie\" s before in")
    if on.endsWith "crate" then lay on ["crate = object"] ["noun crate \"crate\" with plural"]
    if on.endsWith "number" then lay on ["zero = object"] ["noun zero \"zero\" with plural"]
    let said ← askOf (System.FilePath.mk s!"{dir}/{tried}") ""
    out := out.push s!"[INFO] standing:{name} / refused:{if said.any failed then "yes" else "no"}" ++ (said.filter fun l => failed l || (l.splitOn "idle:").length > 1).map (·.replace s!"{dir}/" "")
  return out

/-- An interpretation in a library is called by the two domains it joins, that of its library after the other; and it rests on both. -/
def joined (place : Path) : IO (Array String) := do
  let mut out := #[]
  for name in ["crate_box", "box_crate", "start_box", "number_box"] do
    let dir := place / s!"joined_{name}"
    freshly dir
    copyInto (".." / "library" / "primitive" / "number" / "number") (dir / "library" / "primitive" / "number" / "number")
    let lay (at' : String) (lines words : List String) : IO Unit := do
      let to' := System.FilePath.mk s!"{dir}/library/other/{at'}"
      IO.FS.createDirAll to'
      IO.FS.writeFile (to' / "it.cscl") ("\n".intercalate lines ++ "\n")
      IO.FS.writeFile (to' / "en.lexicon") ("\n".intercalate words ++ "\n")
    lay "box/box" ["box = object"] ["noun box \"box\" with plural"]
    lay "crate/crate" ["crate = object"] ["noun crate \"crate\" with plural"]
    lay s!"box/{name}" ["lies_in = morphism(box.box, crate.crate)", "each = box.box[all] : box.box { lies_in[1](_, crate.crate) }"] ["verb lies_in \"lie\" s before in"]
    let said ← askOf (dir / "library" / "other" / "box" / name) ""
    out := out.push s!"[INFO] joined:{name} / refused:{if said.any failed then "yes" else "no"}" ++ (said.filter failed).map (·.replace s!"{dir}/" "")
  return out

/-- A library stands within that of its genus, and in no other: one that does, one that is a species of what it does not stand in, and one that
stands in what it is no species of. -/
def sheltered (place : Path) : IO (Array String) := do
  let mut out := #[]
  -- `own`: the domain has an object of its own name, as one that is no species has to. `isOne`: it is told to be a species. `other`: of another one too.
  for (name, way, own, isOne, other) in [("within", "box/crate", false, true, false), ("beside", "crate", false, true, false), ("unfounded", "box/crate", true, false, false),
      ("topmost", "crate", true, false, false), ("untold", "crate", false, false, false), ("told_twice", "box/crate", true, true, false), ("of_two", "box/crate", false, true, true)] do
    let dir := place / s!"nested_{name}"
    freshly dir
    let lay (at' : String) (lines words : List String) : IO Unit := do
      let to' := System.FilePath.mk s!"{dir}/library/other/{at'}"
      IO.FS.createDirAll to'
      IO.FS.writeFile (to' / "it.cscl") ("\n".intercalate lines ++ "\n")
      IO.FS.writeFile (to' / "en.lexicon") ("\n".intercalate words ++ "\n")
    lay "box/box" ["box = object"] ["noun box \"box\" with plural"]
    lay s!"{way}/crate" [if own then "slat, crate = object" else "slat = object"] (["noun slat \"slat\" with plural"] ++ if own then ["noun crate \"crate\" with plural"] else [])
    if other then
      lay "bin/bin" ["bin = object"] ["noun bin \"bin\" with plural"]
      lay s!"{way}/bin_crate" ["lined_by = morphism(bin.bin, crate.slat)", "any = bin.bin[all] : bin.bin { lined_by[..3](_, crate.slat) }", "crate = bin.bin { lined_by(_, crate.slat) }"]
        ["verb lined_by \"border\" s before on", "noun crate \"bordered\" of bin.bin"]
    lay s!"{way}/box_crate" (["made_of = morphism(box.box, crate.slat)", "each = box.box[all] : box.box { made_of[..3](_, crate.slat) }"] ++ if isOne then ["crate = box.box { made_of(_, crate.slat) }"] else [])
      (["verb made_of \"consist\" s before of"] ++ if isOne then ["noun crate \"slatted\" of box.box"] else [])
    let said ← askOf (System.FilePath.mk s!"{dir}/library/other/{way}/box_crate") ""
    out := out.push s!"[INFO] nested:{name} / refused:{if said.any failed then "yes" else "no"}" ++ (said.filter failed).map (·.replace s!"{dir}/" "")
  return out

/-- The libraries the language comes with, read where they stand: there the laws of the layout hold them, and each has a case in which all
of it holds. Each is read with all it supplies. -/
def housed : IO (Array String) := do
  let ls ← librariesIn (".." / "library")
  let looks ← ls.mapM fun l => do
    let one ← IO.asTask (prio := .dedicated) do
      let mut out := #[]
      for d in ← suppliedBy l do
        let said ← askOf d ""
        -- Not refused is not enough: there has to be a case in which all of it holds.
        let told (w : String) := said.any fun l => (l.splitOn w).length > 1
        let held := if told "hold_together:yes" then "yes" else if told "hold_together:" then "unknown" else "nothing_claimed"
        let end' := if held != "unknown" && !said.any failed then "[OK]" else "[FAIL]"
        out := out.push s!"{end'} library:{l.fileName.getD ""} / domain:{d.fileName.getD ""} / hold_together:{held}" ++ said.filter failed
      return out
    return (l.fileName.getD "", one)
  looks.flatMapM fun (n, one) => do match ← IO.wait one with
    | .ok out => pure out
    | .error e => pure #[s!"[FAIL] library:{n} / code:part_failed / said:{toString e}"]

/-- What a domain takes for granted of another is named; what it says of its own word, and what follows already, is not. -/
def granted (place : Path) : IO (Array String) := do
  let dir := place / "granted"
  freshly dir
  IO.FS.createDirAll dir
  for (name, lines, words) in [("crate", ["crate, nail = object", "holds = morphism(crate, nail)", "few = crate[all] : crate { holds[..1](_, nail) }"], ["noun crate \"crate\" with plural", "noun nail \"nail\" with plural", "verb holds \"hold\" s"]),
      ("box", ["box = object", "lies_in = morphism(box, crate.crate)", "own_law = box[all] : box { lies_in[1](_, crate.crate) }", "follows = crate.crate[all] : crate.crate { crate.holds[..2](_, crate.nail) }",
        "guess = crate.crate[all] : crate.crate { crate.holds(_, crate.nail) }"], ["noun box \"box\" with plural", "verb lies_in \"lie\" s before in"])] do
    IO.FS.createDir (dir / name)
    IO.FS.writeFile (dir / name / "it.cscl") ("\n".intercalate lines ++ "\n")
    IO.FS.writeFile (dir / name / "en.lexicon") ("\n".intercalate words ++ "\n")
  return keep (← askOf (dir / "box") "") ["FAIL", "already_follows", "hold_together"]

/-- What a domain shields is not broken by another that uses it, however far round it goes about it. -/
def shielded (place : Path) : IO (Array String) := do
  let dir := place / "shielded"
  freshly dir
  for d in ["vault", "shop"] do copyInto ("cases" / "input" / "integration" / "analysis" / "reading" / "shop" / d) (dir / d)
  return keep (← askOf (dir / "shop") "") ["FAIL", "record:went_round", "hold_together"]

/-- A root in which the domains that describe the language stand under another name than that of their definition. -/
def misdirected (place : Path) : IO (Array String) := do
  let dir := place / "misdirected"
  freshly dir
  for d in ["domain/inner/layout", "library/standard/box/box", "library/primitive/box/box"] do IO.FS.createDirAll (dir / d)
  directoriesHeld dir

/-- What is asked of the domains of the library: each directory of cases/input/integration/analysis/question has the name of a domain, and the questions that are put to it. -/
def asked (of : String → Path) : IO (Array String) := do
  let sorted (d : Path) : IO (Array Path) := return ((← d.readDir).map (·.path)).qsort (·.toString < ·.toString)
  let mut out := #[]
  for d in ← sorted ("cases" / "input" / "integration" / "analysis" / "question") do
    let name := d.fileName.getD ""
    let questions ← (← sorted d).mapM quoted
    out := out ++ #[s!"[INFO] asked_of:{name}"] ++ keep (← askOf (of name) s!"why {", ".intercalate questions.toList}") ["FAIL", "why:", "hold_together"]
  return out

/-- Whether what was tried is logged as the laws ask for: a definition that goes against them is seen only where it is asked for a case, so each is.
Then the same is asked where a trial is logged that must not be: one that changes what judges it, one that is adopted though it failed, and one that
was logged before. -/
def logged (place : Path) (of : String → Path) : IO (Array String) := do
  let genus (l : String) : Option String := do
    let [name, rest] := l.splitOn " = " | none
    let kind ← (rest.splitOn " {").head?
    return (s!"{name}[1..] : {kind}").quote
  let held (at' : Path) : IO (Array String) := do
    let mut asked := #[]
    for f in ((← at'.readDir).map (·.path)).qsort (·.toString < ·.toString) do
      if f.extension == some "cscl" && f.fileName != some "interpretation.cscl" then asked := asked ++ (← IO.FS.lines f).filterMap genus
    return (← askOf at' s!"fit {", ".intercalate asked.toList}").filter failed
  let mut out := #[]
  let bad ← held (of "lean_trial")
  out := out.push s!"[INFO] logged:own / refused:{if bad.isEmpty then "no" else "yes"}" ++ bad
  let entry (part : String) := s!"skipped = trial.optimizing \{ trial.alters(_, trial.component \{ realized_by(_, lean.{part}) }), trial.employs(_, trial.skipping) }"
  for (name, lines) in [("sound", [entry "propagator", "attempt = trial.adopted { trial.tries(_, skipped) }"]),
      ("judging", [entry "garbler", "attempt = trial.adopted { trial.tries(_, skipped) }"]),
      ("failed", [entry "propagator", "attempt = trial.adopted { trial.tries(_, skipped), trial.fails_at(_, trial.checking) }"]),
      ("repeated", [entry "propagator", (entry "propagator").replace "skipped" "again"])] do
    let dir := place / "logged" / name
    freshly dir
    for d in ["node", "sequence", "bits", "lean", "trial"] do copyInto (of d) (dir / d)
    let own := dir / "lean_trial"
    IO.FS.createDirAll own
    for f in ["interpretation.cscl", "en.lexicon"] do IO.FS.writeFile (own / f) (← IO.FS.readFile (of "lean_trial" / f))
    IO.FS.writeFile (own / "log.cscl") ("\n".intercalate lines ++ "\n")
    let bad ← held own
    out := out.push s!"[INFO] logged:{name} / refused:{if bad.isEmpty then "no" else "yes"}" ++ bad
  return out

/-- How many there are changes with every record: only what comes out of it is told. -/
def uncounted (l : Array String) : Array String := l.map fun x => if x.startsWith "[OK]" then (x.splitOn " / of:").headD x else x

/-- Sources of which each breaks one of the norms for how they are put together. -/
def decomposed (place : Path) : IO (Array String) := do
  let dir := place / "decomposed"
  freshly dir
  IO.FS.createDirAll (dir / "domain" / "box")
  IO.FS.writeFile (dir / "domain" / "box" / "box.cscl") ("\n".intercalate ["box = object", "holds = morphism(box, box)",
    "deep = box { holds(_, box { holds(_, box { holds(_, box { holds(_, box { holds(_, box) }) }) }) }) }", "late = object"] ++ "\n")
  return (keep (← compositions dir) ["FAIL"]).map (·.replace s!"{dir}/" "")

/-- One line for each norm for what comes out, which breaks it: every one of them has to be told of. -/
def misrehearsed (place : Path) : IO (Array String) := do
  let program := ["[OK] word:runnable / bytes:3 / determined:yes / assumptions:[box.guess]"]
  let lines := program ++ ["[OK] program:box / allocations_within:1", "[INFO] manifest_of:box / type:x / subject:[box_1] / predicate:[y]", "[INFO] manifest_of:box / dictionaries:[cscl/dict/en.cscl]",
    "[INFO] manifest_of:box / told_of_runs:[result]", "[INFO] manifest_of:box / sources:[box] / unclaimed:[] / assumptions:[] / interpretations_of:[box_crate]", "[INFO] untested:[] / untested_in:[]",
    "[INFO] attestation_of:box / subject:[box_1] / on:[] / against:[ends]", "error: [FAIL] why:x / code:does_not_follow / case:[]", "[FAIL] fault:byte / refused_at:none",
    "[OK] command:popping / cases:5 / as_told:4", "[INFO] of:standing / reconciled:10 / unsettled:[one]"]
  let halfway := ["[INFO] word:runnable / certified_laws:3 / equated:2 / vacuous:0", "error: [FAIL] word:runnable / code:may_be_loose"]
  let short (l : Array String) := (keep l ["FAIL"]).map fun x => (x.splitOn " / such_as:").headD x
  -- An answer that took more than it may, one for which nothing is told, a file that looks at the clock and does no part, a language that rests on an
  -- example, and a memory in which nothing is told of when the language is mature.
  let dir := place / "misrehearsed"
  freshly dir
  IO.FS.createDirAll (dir / "backend")
  IO.FS.writeFile (dir / "slow.cost") "[COST] of:ask / allocations:999999999999 / words:1\n[COST] of:nothing / allocations:1 / words:1\n"
  IO.FS.writeFile (dir / "backend" / "Stray.lean") s!"def now := IO.{"mono"}MsNow\n"
  IO.FS.writeFile (dir / "leaning.cscl") "odd = login.state\n"
  IO.FS.writeFile (dir / "log.cscl") "kept = report { because(purpose), saying(box) }\n"
  let rest := short (← costs #[dir / "slow.cost"]) ++ short (← implementations (dir / "backend") [dir]) ++ short (← aims (some [dir / "log.cscl"]))
  return rest ++ keep (← rehearsals #[lines.toArray, (program ++ halfway ++ ["[OK] program:crate / allocations_within:1"]).toArray]) ["FAIL"]

/-- The dependences of a library in which each norm that is reached is broken once: every one of them has to be told of. -/
def entangled (place : Path) : IO (Array String) := do
  let dir := place / "entangled"
  freshly dir
  copyInto (".." / "library") dir
  add (dir / "standard" / "file" / "file" / "file.cscl") ["odd_seam = os.state[all] : assembly.piece", "odd = cpu.state"]
  add (dir / "standard" / "os" / "os" / "os.cscl") ["odd = cpu.state"]
  for d in [dir / "standard" / "nothing" / "stray" / "stray"] do
    IO.FS.createDirAll d
    IO.FS.writeFile (d / "stray.cscl") "stray = object\n"
  return keep (← dependences dir) ["FAIL"]

/-- One thing at a time is changed in a small library, and of which kind the change is has to be told. -/
def compared (place : Path) : IO (Array String) := do
  let words := ["noun box \"box\" with plural", "verb holds \"hold\" s", "noun wide \"wide\" of box", "numeral box by holds"]
  let base := ["box = object", "holds = morphism(box, number.integer)", "one_held = box[all] : box { holds[..1](_, number.integer) }", "wide = box { holds(_, 9) }"]
  let lay (name : String) (lines words : List String) : IO Path := do
    let dir := place / "compared" / name / "box"
    IO.FS.createDirAll dir
    IO.FS.writeFile (dir / "box.cscl") ("\n".intercalate lines ++ "\n")
    IO.FS.writeFile (dir / "en.lexicon") ("\n".intercalate words ++ "\n")
    return place / "compared" / name
  freshly (place / "compared")
  let old ← lay "first" base words
  let swap (a b : String) := base.map (·.replace a b)
  let mut out := #[]
  for (name, lines, words) in [("reordered", base.reverse, words), ("set_apart", swap " { " "  {\n  ", words), ("renamed", swap "one_held" "held_once", words),
      ("more", base ++ ["flat = box { holds(_, 1) }"], words), ("bounded", base ++ ["nears = morphism(box, box)", "one_near = box[all] : box { nears[..1](_, box) }"], words),
      ("forced", base ++ ["nears = morphism(box, box)", "one_near = box[all] : box { nears(_, box) }"], words), ("narrowed", base ++ ["none_wide = box[all] : box { holds[0](_, 9) }"], words),
      ("loosened", base.filter (!·.startsWith "one_held"), words), ("changed", swap "9" "8", words), ("respelled", base, words.map (·.replace "\"wide\"" "\"broad\""))] do
    let new ← lay name lines words
    out := out.push s!"[INFO] compared:{name} / {((← versionDiff old.toString old new).back?.getD "").replace "[" "" |>.replace "]" ""}"
  return out

/-- A number that no command takes, one that is not as wide as its command takes, half of a place that no command takes: with these the processor would
read other commands than are told of. -/
def misplaced (place : Path) (name code : String) (more : List String := []) : IO (Array String) := do
  let (out, written) ← laid place name (("exit", "last") :: if more.isEmpty then [] else [("leap", "hurried")]) ([exiting] ++ more ++ [s!"code = {code}"])
  return out.push s!"[INFO] program:{name} / written:{if written then "yes" else "no"}"

/-- That there is one such piece in each file follows from there being one of the next: which of three are seen to follow, with one law left out. -/
def singled (place : Path) (without : String) : IO (Array String) := do
  let dir := place / s!"single_{without}" / "chain"
  copyInto ("cases" / "input" / "integration" / "analysis" / "reading" / "chain") dir
  edit (dir / "chain.cscl") (·.filter (!·.startsWith s!"{without} "))
  let seen := (← askOf dir "").filterMap fun l => if has l "already_follows" then (between "record:" "already_follows" l).map (·.replace " / code:" "") else none
  return #[s!"[INFO] single:without_{without} / follow:[{", ".intercalate seen.toList}]"]

/-- A library in which what a cell holds, which its laws tell, is declared to be an input; and one in which that with which an execution exits is declared to be one, beside being a result. -/
def misdeclared (place : Path) : IO (Array String) := do
  let mut out := #[]
  for (relation, subject, way) in [("cpu.holds", "cpu.cell", "cpu"), ("execution.exits_with", "execution.execution", "execution")] do
    let dir := place / s!"misdeclared_{way}"
    copyInto (".." / "library") dir
    add (dir / "standard" / way / s!"variable_bits_{way}" / "interpretation.cscl")
      [s!"input_0 = {subject} \{ {relation}(_, bits.bits) }[all] : {subject} \{ accepts(_, variable.variable \{ variable_bits.shows(_, bits.bits \{ {relation}(_{subject}, _) }) }) }"]
    out := out.push s!"[INFO] input:{relation}" ++ (← verifications dir #[]).filter fun l => has l "norm:outcome_input" || has l "norm:outcome_apart"
  return out

/-- A relation of which a law tells no more than that there is such a thing: whatever it is said of, nothing refuses it. -/
def unrefused (place : Path) : IO (Array String) := do
  let dir := place / "unrefused"
  copyInto (".." / "library") dir
  add (dir / "standard" / "os" / "os" / "os.cscl") ["lends = morphism(program, request)", "lent = program[all] : program { lends(_, request) }"]
  return #["[INFO] unrefused:os.lends"] ++ (← terminologies dir #[]).filter (has · "norm:refusal_told")

/-- A dictionary in which two words are tied to what Lean has as one meaning under two names. -/
def synonymous (place : Path) : IO (Array String) := do
  let dictionary := place / "synonymous.cscl"
  IO.FS.writeFile dictionary ((← IO.FS.readFile ("dict" / "lean.cscl")) ++ "tie several to Cscl.Many\ntie enough to Cscl.NoFewer\n")
  let unit : Path := "cases" / "input" / "unit"
  return (keep (← shaped ["dict" / "ja.cscl", dictionary] [unit / "shape.cscl"] [unit / "shape.ja.cscl"] "") ["tied_twice"]).map (·.replace s!"{place}/" "")

/-- That what comes of the same things is the same is told of a comparison and of a subtraction by their laws. With one law left out there is a case in which it is not, or none is found and no proof either. -/
def indeterminate (place : Path) (without : String) : IO (Array String) := do
  let dir := place / s!"indeterminate_{without}"
  for (of, name) in [("bits", "bits"), ("node", "node"), ("sequence", "sequence")] do copyInto (".." / "library" / "standard" / of / name) (dir / name)
  for f in ["comparison", "subtraction"] do edit (dir / "bits" / s!"{f}.cscl") (·.filter (!·.startsWith s!"{without} "))
  let said := (← askOf (dir / "bits") "settle").filter fun l => has l "norm:"
  return #[s!"[INFO] indeterminate:without_{without}"] ++ said.map fun l => ((l.splitOn " / case:").headD l)

/-- What is stripped of two datums that are alike is the same by the laws. Where a law only says so, or it is told of some of them only, that is no proof of it. -/
def presupposed (place : Path) : IO (Array String) := do
  let dir := place / "presupposed"
  for of in ["bits", "node", "sequence", "file"] do copyInto (".." / "library" / "standard" / of / of) (dir / of)
  copyInto (".." / "library" / "primitive" / "number" / "number") (dir / "number")
  let same := "strips_2(_, bits.bits { strips_2(datum { mirrors(_mirroring, _) }, _) }) }"
  let on (more : String) := "mirroring { strips_2(_, bits.bits)" ++ more ++ " }[all] : mirroring { "
  let mut out := #[]
  for (way, lines) in [("supposed", [s!"same_strip_1 = {on ""}{same}", s!"same_strip_2 = must({on ", remains_as(_, datum)"}{same})"]), ("partial", [s!"same_strip_2 = must({on ", remains_as(_, datum)"}{same})"])] do
    edit (dir / "file" / "determination.cscl") fun ls => ls.filter (!·.startsWith "same_strip_") ++ lines
    out := out.push s!"[INFO] presupposed:file.strips_2 / way:{way}" ++ ((← askOf (dir / "file") "settle").filter fun l => has l "norm:").map fun l => ((l.splitOn " / case:").headD l)
  return out

/-- What is at the top of the stack after a pop is the same of two runs that are alike: among all laws of the processor the proof is found. Where no law tells that it is what lay under the top, there is a case
in which it is not. -/
def unstacked (place : Path) (without : String) : IO (Array String) := do
  let dir := place / s!"unstacked_{without}"
  for of in ["bits", "node", "sequence", "cpu"] do copyInto (".." / "library" / "standard" / of / of) (dir / of)
  copyInto (".." / "library" / "primitive" / "number" / "number") (dir / "number")
  let twin : Path := "cases" / "input" / "integration" / "analysis" / "reading" / "twin"
  IO.FS.writeFile (dir / "cpu" / "twin.cscl") (← IO.FS.readFile (twin / "twin.cscl"))
  add (dir / "cpu" / "en.lexicon") (← IO.FS.lines (twin / "en.lexicon")).toList
  edit (dir / "cpu" / "cpu.cscl") (·.filter (!·.startsWith s!"{without} "))
  let said := (← askOf (dir / "cpu") "settle").filter fun l => has l "norm:cpu.same_top" || has l "code:refused"
  return #[s!"[INFO] unstacked:without_{without}"] ++ said.map fun l => ((l.splitOn " / case:").headD l)

/-- An aim that no feature of the plan comes to is missed. -/
def unplanned (without : String) : IO (Array String) := do
  return #[s!"[INFO] unplanned:without_{without}"] ++ (← features (some s!".{without}")).filter fun l => has l "norm:features_told"

/-- An aim is not met while it, or what is told in detail of it, is still to be; and what is seen to be so is not to be any more. -/
def undetailed (place : Path) : IO (Array String) := do
  let log := place / "undetailed.cscl"
  IO.FS.writeFile log "outcome_told = aim { because(wanted) }\nhasty = report { because(outcome_told), meeting(outcome_told) }\n"
  return #["[INFO] undetailed:outcome_told"] ++ (← aims (some [log])).filter fun l => has l "norm:details_told" || has l "norm:released_told"

/-- A law that asks for less than it did, one that nothing falls under, and one that nothing can break are each told of; what was written down stays. -/
def vacuous (place : Path) : IO (Array String) := do
  let own := layoutAt.parent.getD "." / "agenda"
  let text ← IO.FS.readFile (own / "agenda.cscl")
  let before ← keptExamples
  let mut out := #[]
  for (way, old, new) in [
      ("weakened", "fulfilled_told = fulfilled[all] : fulfilled { demands[0](language, _) }", "fulfilled_told = fulfilled { witnesses(fact, _) }[all] : fulfilled { demands[0](language, _) }"),
      ("shortened", ", violates(case, _) }", " }"),
      ("unfulfillable", "credited_told = aim", "told_never = must(met[all] : met { meets[0](report, _) })\ncredited_told = aim"),
      ("unbreakable", "credited_told = aim", "told_again = fulfilled[all] : law { satisfies(fact, _) }\ncredited_told = aim")] do
    let dir := place / s!"vacuous_{way}" / "agenda"
    IO.FS.createDirAll dir
    IO.FS.writeFile (dir / "agenda.cscl") (text.replace old new)
    IO.FS.writeFile (dir / "en.lexicon") (← IO.FS.readFile (own / "en.lexicon"))
    let said := (← examples [("agenda", dir)]).filter failed
    out := out ++ #[s!"[INFO] vacuous:{way}"] ++ (if text.contains old then said else #["[INFO] code:nothing_replaced"])
  return if (← keptExamples) == before then out else out.push "[FAIL] vacuous:regenerated"

/-- The examples that were written down: how many, and what is not as it was. -/
def exemplified : IO (Array String) := do
  let (good, rest) := (← examples).partition (·.startsWith "[OK] example:")
  return rest.push s!"[INFO] examples:{good.size}"

/-- What is seen to be so, and is still told as what has to be. -/
def overdue (place : Path) : IO (Array String) := do
  let log := place / "overdue.cscl"
  IO.FS.writeFile log "outcome_told = aim { because(wanted) }\n"
  let seen (n : String) := do return (← aims (some [log]) (some #[s!"[OK] norm:{n} / of:1 / not_so:0"])).filter fun l => has l "norm:fulfilled_told"
  return #["[INFO] overdue:[mutation_us10296330, outcome_told]"] ++ (← seen "mutation_us10296330") ++ (← seen "outcome_told")

/-- So many commands in a row, two in a word: more would be nested too deep. As a word reaches 59 others at most, 48 are the most that can be told so. -/
def linearChain (n : Nat) : List (String × String) × List String :=
  let parts := List.range (n / 2)
  let goal (i : Nat) := if i == 0 then "exit" else s!"part{i - 1}"
  let part (i : Nat) := (List.range 2).foldl (fun after _ => s!"assembly.mov_di \{ assembly.before(_, assembly.four \{ assembly.given(_, 7), assembly.before(_, {after}) }) }") (goal i)
  (parts.map fun i => (s!"part{i}", s!"stretching{Char.ofNat (97 + i / 26)}{Char.ofNat (97 + i % 26)}"), parts.map (fun i => s!"part{i} = {part i}") ++
    [s!"code = assembly.preparing \{ assembly.before(_, assembly.four \{ assembly.given(_, 7), assembly.before(_, {goal parts.length}) }) }"])

/-- How what is allocated grows with a program is what counts, not what it is for a small one. It is taken for a size, for twice and for four times as
much: what each command more takes, as a coefficient, and how that coefficient changes, in hundredths, where the size is doubled. In proportion is 100,
the square is 200. Both have their ceilings, in cases/expectation/bound/growth.txt. -/
def doublingTest (place : Path) (name : String) (least gives : Nat) (of' : Nat → List (String × String) × List String)
    (own : List (String × String) := []) : IO (Array String) := do
  let mut out := #[]
  let mut found : Array (Nat × Nat) := #[]
  for n in [least, 2 * least, 4 * least] do
    let (nouns, rows) := of' n
    let named := s!"{name}_{n}"
    let at' ← chainedAt place named (nouns, rows) own
    let said ← writtenOut at' (place / s!"{named}.out") ["FAIL", "allocations:", "bytes_at_once:"]
    out := out ++ said.filter fun l => failed l || (l.splitOn "bytes_at_once:").length > 1
    let gave := (← ran (place / s!"{named}.out") []).map (·.2.toNat)
    if gave != some gives then out := out.push s!"[FAIL] growth:{named} / code:runs_otherwise / exits_with:{gave.getD 256}"
    let some forWriting := said.findSome? fun l => ((l.splitOn " / allocations:")[1]?).bind (·.toNat?) | return out.push s!"[FAIL] growth:{named} / code:not_counted / of:write"
    let forReading ← match ← allocationsOf at' with | .ok n => pure n | .error m => return out.push m
    found := found.push (forReading, forWriting)
  let limits := (← IO.FS.lines ("cases" / "expectation" / "bound" / "growth.txt")).map (·.splitOn " ")
  for (kind, l) in [("read", found.map (·.1)), ("write", found.map (·.2))] do
    let (a, b, c) := (l.getD 0 0, l.getD 1 0, l.getD 2 0)
    let (coefficient, ratio) := ((c - b) / (2 * least), 100 * (c - b) / (2 * (max 1 (b - a))))
    let some [_, most, steepest] := limits.find? (·.head? == some s!"{name}:{kind}") | out := out.push s!"[FAIL] growth:{name} / of:{kind} / code:no_ceiling / file:cases/expectation/bound/growth.txt"
    let within := most.toNat?.any (coefficient ≤ ·) && steepest.toNat?.any (ratio ≤ ·)
    out := out.push (if within then s!"[OK] growth:{name} / of:{kind} / coefficient_within:{most} / when_doubled_within:{steepest}"
      else s!"[FAIL] growth:{name} / of:{kind} / code:above_ceiling / coefficient:{coefficient} / ceiling:{most} / when_doubled:{ratio} / ceiling:{steepest}")
  return out

/-- A domain that is another under other names, and one on top of each that differ by no more than of which of the two they speak. -/
def restated (place : Path) : IO (Array String) := do
  let shelf := place / "restated" / "library" / "standard"
  freshly (place / "restated")
  for l in ["sequence", "node"] do copyInto (".." / "library" / "standard" / l) (shelf / l)
  let upper := shelf / "sequence" / "node_sequence"
  IO.FS.createDirAll upper
  IO.FS.writeFile (upper / "interpretation.cscl") "stems = morphism(sequence.item, node.node)\n\nstemmed = sequence.item { sequence.precedes(_, sequence.item { stems(_, node.node) }) }[all] : sequence.item { stems(_, node.node) }\n"
  IO.FS.writeFile (upper / "en.lexicon") "verb stems \"stem\" s before from\n"
  for d in ["sequence", "node_sequence"] do
    let to' (s : String) := s.replace "sequence" "series"
    IO.FS.createDirAll (shelf / "series" / to' d)
    for f in ← (shelf / "sequence" / d).readDir do IO.FS.writeFile (shelf / "series" / to' d / to' f.fileName) (to' (← IO.FS.readFile f.path))
  renamings (place / "restated" / "library")

/-- One domain of norms that stands beside the shelf that accepts it. -/
def misshelved (place : Path) : IO (Array String) := do
  let root := place / "misshelved"
  freshly root
  let (backend, shelf) := (← wayTo "backend", ← wayTo "requirement")
  copyInto (".." / backend) (root / backend)
  IO.FS.rename (root / shelf / "renaming") (root / backend / "renaming")
  shelvings root

/-- All of it, those that do not wait for one another at the same time, told in this order. -/
def rehearse (place : Path) : IO (Array String) := do
  IO.FS.createDirAll place
  let place ← IO.FS.realPath place
  if (← ledger).isNone then setLedger (place / "charged")
  let at' ← tree place "whole"
  let of (n : String) := at' / n
  let fars := ["none", "end", "count", "under", "long", "short", "number", "home", "open", "into", "closed"]
  let system := "login_system/interpretation.cscl"
  let all : List (IO (Array String)) :=
    [said at' "cpu" "cpu" "law", said at' "cpu_assembly" "interpretation" "does", said at' "login" "need" "need", said at' "login_system" "interpretation" "interpretation",
     -- The parts of the backend, by what each takes and gives; where their files stand is held against it by the tool.
     do return (keep (← askOf (of "lean") "") ["FAIL", "hold_together"]).map fun l => s!"[INFO] domain:lean / {l.replace "[INFO] " ""}",
     asked of, logged place of,
     -- Where the cases themselves stand; then a loose one, one of a suite that is told of nowhere, one that is put to
     -- no domain there is, one of which nothing is expected, and an expectation of nothing.
     directoriesHeld, directoriesHeld ".." (".." / "layout"), misdirected place,
     renamings (".." / "library"), restated place, dependences (".." / "library"), entangled place, uncounted <$> compositions "..", decomposed place, implementations, shelvings, misshelved place,
     casesHeld, casesHeld ["loose.cscl"], casesHeld ["temp/stray.cscl"], casesHeld ["input/integration/analysis/question/nowhere/stray.why"], casesHeld ["input/unit/unexpected.cscl"], casesHeld ["expectation/exact/unit/unfounded.txt"],
     limit place, cacheInvalidation place, supplied place, joined place, sheltered place, housed, knownAnswers, compared place, granted place, shielded place, login place at', faulty place, staged place, least place "least" 42 fun _ => pure (), made place, least place "more" 7 more,
     -- With a rule taken away it is not one file.
     least place "loose" 42 fun t => edit (t / "file" / "file.cscl") (·.filter (!·.startsWith "none_loose")),
     misplaced place "stray" "assembly.four { assembly.given(_, 7), assembly.before(_, exit) }",
     misplaced place "narrow" "assembly.mov_di { assembly.before(_, assembly.one { assembly.given(_, 7), assembly.before(_, exit) }) }",
     misplaced place "alone" "assembly.mov_di { assembly.before(_, assembly.four { assembly.given(_, 7), assembly.before(_, leap) }) }"
      ["leap = assembly.hop { assembly.before(_, assembly.high { assembly.before(_, assembly.jumping { assembly.before(_, exit) }) }) }",
       "once_1 = file.file[all] : file.file { assembly.piece_of[..1](exit, _) }",
       "goes_1 = leap[all] : leap { assembly.goes_to(_, exit { assembly.piece_of(_, file.file { assembly.piece_of(_leap, _) }) }) }"],
     specified place "met" 0, specified place "unmet" 7, specified place "unborne" 0 "interpretation_4", promised place "promised" "assembly.settled", promised place "unpromised" "file.file",
     echo place, tellIt place, pair place, doublingTest place "chain" 12 7 linearChain, doublingTest place "jumps" 2 5 jumpChain, doublingTest place "parts" 2 7 partChain (own := marking)] ++
    ["none", "one_line", "one_file", "one_close", "led_in", "ending", "once_exit"].map (singled place) ++ ["even_later", "one_pad", "first_unlent"].map (indeterminate place) ++ ["none", "law_49"].map (unstacked place) ++ [misdeclared place, unrefused place, synonymous place, presupposed place, unplanned "borrowing_feature", undetailed place, overdue place, vacuous place, exemplified] ++ ["untold", "skipped", "told"].map (unsafely place) ++ fars.map (astray place) ++
    [wrong place "own" "login/login.cscl" "stuck = login.locked", wrong place "plain" system "odd = state", wrong place "none" system "odd = shop.state { shop.sells(_, 3) }",
     wrong place "circle" "bits/bits.cscl" "odd = login.state", wrong place "deep" "bits/bits.cscl" "deep = bits { rests_on(_, bits { rests_on(_, bits { rests_on(_, bits { rests_on(_, bits { rests_on(_, bits) }) }) }) }) }", wrong place "unrelated" "login/login.cscl" "turns_to = sequence.item(state, state)",
     wrong place "concrete" "bits/bits.cscl" "turns_to = rests_on(bits, bits)", wrong place "uneven" "bits/bits.cscl" "turns_to = node.next(bits, bit)",
     wrong place "other" "login/login.cscl" "bits.zero = object",
     wrong place "astray" system "astray = login.clear[all] : login.state { login.counts[1..](_, bits.bits) }"]
  let tasks ← all.mapM fun one => IO.asTask (prio := .dedicated) one
  let outs ← tasks.mapM fun t => do match ← IO.wait t with
    | .ok l => pure l
    | .error e => pure #[s!"[FAIL] code:part_failed / said:{toString e}"]
  -- What came out is itself held against the norms for it; so are the decisions, those of the case that clash and those of the memory.
  let unit : Path := "cases" / "input" / "unit"
  let clashing ← shaped ["dict" / "ja.cscl", "dict" / "lean.cscl"] [unit / "reconcile.cscl"] [unit / "reconcile.ja.cscl"] " reconcile standing"
  let more ← rehearsals (outs ++ [clashing, ← reconciled []]).toArray
  let all := outs.toArray.flatten ++ more
  let all := all ++ (← surveys (".." / "library") all)
  return all ++ (← aims (lines := all)) ++ (← misrehearsed place)

end Cscl
