import Text.Exchange.Order.Rehearser

/-! Holds the notation against the cases under cases/, the tests of the parts and the domains. -/

set_option autoImplicit false

open Lean

namespace Cscl

def wordly (c : Char) : Bool := c.isAlphanum || c == '_'

/-- A text in its words and what stands between them. -/
partial def pieces' (l : List Char) : List String := match l with
  | [] => []
  | c :: _ => let (a, b) := l.span (wordly · == wordly c); String.ofList a :: pieces' b

abbrev Names := Std.HashMap String String

/-- Each word that has another name gets it; a label, which is followed by a colon, is no name. -/
def renamed (names : Names) (labels : Bool) (text : String) : String :=
  let rec go : List String → List String
    | w :: r => (if labels && (r.headD "").startsWith ":" then w else names.getD w w) :: go r
    | [] => []
  String.join (go (pieces' text.toList))

def signs' : List (String × String) :=
  [("..", "*"), ("=", "~"), ("{", "<"), ("}", ">"), ("(", "%"), (")", "^"), ("[", ";"), ("]", "|"), (":", "&"), (",", "+"), ("--", "!!")]

/-- The marks too: each is replaced by another, in the source and in the dictionary. -/
def otherSigns (text : String) : String :=
  let words := (pieces' text.toList).map fun w => if w == "_" then "@" else if w.startsWith "_" && ((w.drop 1).toString.toList.headD ' ').isLower then "@" ++ (w.drop 1).toString else w
  signs'.foldl (fun t (a, b) => t.replace a b) (String.join words)

def uncommented (text : String) : String := "\n".intercalate ((text.splitOn "\n").filter fun l => !l.startsWith "--")

/-- The words of Lean, each with a name that means nothing. -/
def tieNames (dictionary : String) : Names :=
  .ofList (((dictionary.splitOn "\n").filterMap fun l => match l.splitOn " " with | "tie" :: w :: _ => some w | _ => none).zipIdx.map fun (w, i) => (w, s!"t{i + 1}"))

def ownNames (ties : Names) (source : String) : Names :=
  let words := (source.splitOn "\n").flatMap fun l => match l.splitOn "=" with
    | n :: _ :: _ => if n.toList.all fun c => c.isLower || c.isDigit || c == '_' || c == ',' || c == ' ' then ((n.replace " " "").splitOn ",").filter (!·.isEmpty) else []
    | _ => []
  .ofList ((words.eraseDups.filter (!ties.contains ·)).zipIdx.map fun (w, i) => (w, s!"n{i + 1}"))

/-- In a dictionary only the word an entry is for is a name; what a tie leads to is Lean itself. -/
def renamedEntries (names : Names) (text : String) : String :=
  "\n".intercalate ((text.splitOn "\n").map fun l => match l.splitOn " " with
    | "sign" :: r => " ".intercalate ("sign" :: r.map fun w => match (("_", "@") :: signs').lookup ((w.replace "\"" "")) with | some s => s.quote | none => w)
    | "kind" :: k :: "of" :: r => s!"kind {k} of " ++ ", ".intercalate (((" ".intercalate r).splitOn ", ").map fun w => names.getD w w)
    | k :: w :: r => " ".intercalate (k :: names.getD w w :: r)
    | _ => l)

structure Case where
  source : Path
  words : Path
  lean : Path := "dict" / "lean.cscl"
  asked : Option String := none
  shown : Bool := false
  /-- The kind of record of which it is asked whether what they say can be so together. -/
  kind : Option String := none

def Case.outcome (c : Case) : IO (Array String) := do
  let more := (c.asked.map fun a => s!" ask {", ".intercalate (((a.splitOn "\n").filter (!·.isEmpty)).map String.quote)}").getD ""
  shaped ["dict/ja.cscl", c.lean] [c.source] [c.words] s!"{if c.shown then " show" else ""}{(c.kind.map (" reconcile " ++ ·)).getD ""}{more}"

def sourceCases : Path := "cases" / "input" / "unit"

def caseOf (name : String) : IO Case := do
  let own := sourceCases / s!"{name}.ja.cscl"
  let said := sourceCases / s!"{name}.ask"
  return { source := sourceCases / s!"{name}.cscl", words := if ← own.pathExists then own else sourceCases / "shape.ja.cscl"
           asked := ← if ← said.pathExists then some <$> IO.FS.readFile said else pure none, shown := ["outside", "texts"].contains name
           kind := if name == "reconcile" then some "standing" else none }

/-- Two outcomes line by line: the lines in which they differ. -/
def differing (code of : String) (want found : Array String) : Array String :=
  let bad := (Array.range (max want.size found.size)).filter fun i => want[i]? != found[i]?
  if bad.isEmpty then #[] else
    (bad.extract 0 10).flatMap (fun i => #[s!"wanted:{want[i]?.getD "nothing"}", s!"found:{found[i]?.getD "nothing"}"]) |>.push s!"[FAIL] check:language / code:{code} / of:{of} / lines:{bad.size}"

/-- What is to come out of a source. -/
def expected (name : String) : IO (Array String) := IO.FS.lines ("cases" / "expectation" / "exact" / "unit" / s!"{name}.txt")

/-- The same with every name replaced by one that means nothing in any language, also those of the words of Lean: the outcome has to be the same
but for the names. What English (or Japanese) makes one feel in a name has no part in it. -/
def nameless (place : Path) (name : String) : IO (Array String) := do
  let c ← caseOf name
  let source := uncommented (← IO.FS.readFile c.source)
  let lean ← IO.FS.readFile c.lean
  let ties := tieNames lean
  let own := ownNames ties source
  let both := own.fold (fun m k v => m.insert k v) ties
  let to' (e : String) := place / s!"{name}.{e}"
  let other (t : String) := renamed both false (otherSigns t)
  IO.FS.writeFile (to' "cscl") (other source)
  IO.FS.writeFile (to' "ja.cscl") (renamedEntries own (← IO.FS.readFile c.words))
  IO.FS.writeFile (to' "lean.cscl") (renamedEntries ties lean)
  let found ← Case.outcome { source := to' "cscl", words := to' "ja.cscl", lean := to' "lean.cscl", asked := c.asked.map other, shown := c.shown }
  -- Lines are not the same: the comments are left out.
  let lineless (l : String) : String := match l.splitOn "line:" with
    | [a, b] => a ++ "line" ++ (b.dropWhile Char.isDigit).toString
    | _ => l
  let want := (← expected name).map fun l => renamed both true ((lineless l).replace "[[all], [1..]]" "[;all|, ;1*|]")
  return differing "depends_on_names" name want (found.map lineless)

/-- What a test of a part says that it was not to say. -/
def tested (f : Path) : IO (Array String) := do
  let bad := (← run (← IO.FS.readFile f)).filter failed
  return if bad.isEmpty then #[] else bad.push s!"[FAIL] check:language / code:part_failed / of:{f}"

partial def leanFiles (dir : Path) : IO (Array Path) := do
  let mut found := #[]
  for f in ← dir.readDir do
    if ← f.path.isDir then found := found ++ (← leanFiles f.path)
    else if f.path.extension == some "lean" then found := found.push f.path
  return found

def japanese (c : Char) : Bool := (0x3041 ≤ c.val && c.val ≤ 0x30F6) || (0x4E00 ≤ c.val && c.val ≤ 0x9FA0)

/-- `place`: where what is made on the way is laid down. Two checks at a time would take it away from one another, so the second waits. -/
def test (place : Path) : IO (Array String) := do
  let h ← IO.FS.Handle.mk (place.addExtension "lock") .write
  h.lock
  try unlocked finally h.unlock
where unlocked : IO (Array String) := do
  evictStale
  freshly place
  IO.FS.createDirAll place
  let place ← IO.FS.realPath place
  setLedger (place / "charged")
  let files ← leanFiles "backend"
  let inTest (f : Path) := f.components.contains "Test"
  let shapes := ["texts", "shape", "comment", "shape_refused", "ends", "memory", "invariant", "outside", "moved_pair", "moved_group", "moved_turn", "breaks", "reconcile"]
  let all : List (IO (Array String)) :=
    -- All that came out is laid down beside, as only the first lines that differ are told.
    (do
      let found ← rehearse (place / "domains")
      IO.FS.writeFile (place / "integration.txt") ("\n".intercalate found.toList ++ "\n")
      return differing "case_differs" "domains" (← IO.FS.lines ("cases" / "expectation" / "exact" / "integration.txt")) found) ::
    shapes.map (fun n => do return differing "shape_differs" n (← expected n) (← (← caseOf n).outcome)) ++
    ["shape", "shape_refused", "ends", "memory", "outside"].map (nameless place) ++ (files.toList.filter inTest).map tested
  let tasks ← all.mapM fun one => IO.asTask (prio := .dedicated) one
  let mut bad := (← tasks.mapM fun t => do IO.ofExcept (← IO.wait t)).toArray.flatten
  -- Every answer that this check rests on, whether it was given here or before.
  let told ← charged
  if told.isEmpty then bad := bad.push "[FAIL] check:language / code:no_cost_told"
  bad := bad ++ (← allocationBoundCheck told) ++ (← costs told)
  for f in files do
    if !inTest f && (← IO.FS.readFile f).toList.any japanese then bad := bad.push s!"[FAIL] check:language / code:language_in_lean / file:{f}"
  -- The canon that a session is given is the canon of the memory.
  let style := (← IO.FS.readFile (".." / ".claude" / "output-styles" / "cscl-canon.md")).splitOn "```"
  unless ((style[1]?.getD "").drop 1).toString == (← IO.FS.readFile (".." / "memory" / "canon.cscl")) do bad := bad.push "[FAIL] check:language / code:canon_differs / of:output_style"
  return if bad.isEmpty then #["[OK] check:language"] else bad

end Cscl
