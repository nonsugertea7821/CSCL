import Text.Domain
import Text.Domain.Placer
import Text.Exchange.Order

/-! Takes two versions of a library and tells what a release of the second changes for those who rest on the first, and of which kind that
is: `BREAKING` if what was laid down is gone or told otherwise, or if something may be refused now that passed; `EXTENDING` if there is only
more; `KEEPING` if nothing that is told is another. Where it cannot be seen that nothing is refused, it is taken to be so. -/

set_option autoImplicit false

namespace Cscl

inductive LineKind where | declared | defined | claimed
  deriving BEq

/-- One statement of a source: what it gives a name to, and what it says, with every word called by its domain. -/
structure Line where
  name : String
  what : LineKind
  says : List String

/-- The words that no domain has. They are those the dictionary ties to words of Lean: where the two differ, it is told as a failure. -/
def reservedWords : List String := ["object", "morphism", "sentence", "successor", "magnitude", "supply", "all", "not", "must"]

/-- The words of a statement and what stands between them, each a part: so that how it is laid out makes no difference. -/
def partsIn (domain text : String) : List String := Id.run do
  let mut found : List String := []
  let mut word := ""
  let close (w : String) : String :=
    let bare := (w.dropWhile (· == '_')).toString
    if bare.isEmpty || bare.front.isDigit || bare.contains '.' || reservedWords.contains bare then w
    else (w.takeWhile (· == '_')).toString ++ domain ++ "." ++ bare
  -- What stands between brackets counts: a dot there is none of a name.
  let mut inside := false
  for c in text.toList do
    if nameChar c || (c == '.' && !inside && !word.isEmpty) then word := word.push c
    else
      unless word.isEmpty do found := close word :: found; word := ""
      if c == '[' then inside := true
      if c == ']' then inside := false
      unless c.isWhitespace do found := c.toString :: found
  unless word.isEmpty do found := close word :: found
  return found.reverse

def toldIn (domain text : String) : List Line :=
  -- A line that is set in goes on with the one before.
  let whole := (text.splitOn "\n").foldl (init := ([] : List String)) fun l x => match l with
    | y :: rest => if x.startsWith " " then (y ++ x) :: rest else x :: l
    | [] => [x]
  whole.reverse.flatMap fun x => match x.splitOn " = " with
    | h :: b :: more =>
      let says := partsIn domain (" = ".intercalate (b :: more))
      let what := if says == ["object"] || ["morphism", "supply"].any (says.head? == some ·) then LineKind.declared
        else if says.contains ":" then LineKind.claimed else LineKind.defined
      (h.splitOn ",").map fun n => ⟨s!"{domain}.{n.trimAscii}", what, says⟩
    | _ => []

/-- The files below a directory, by their path. -/
partial def filesBelow (dir : System.FilePath) (endings : List String := ["cscl", "lexicon"]) : IO (Array (System.FilePath × String)) := do
  let mut found := #[]
  for f in (← dir.readDir).qsort (·.fileName < ·.fileName) do
    if f.fileName.startsWith "." then continue
    if ← f.path.isDir then found := found ++ (← filesBelow f.path endings)
    else if endings.any (f.path.extension == some ·) then found := found.push (f.path, ← IO.FS.readFile f.path)
  return found

/-- The same as git has them in a version. -/
def snapshotAt (version : String) (dir : System.FilePath) : IO (Option (Array (System.FilePath × String))) := do
  let git (args : Array String) := IO.Process.output { cmd := "git", args, cwd := dir }
  if version.startsWith "-" then return none
  let there ← git #["ls-tree", "-r", "--name-only", version, "--", "."]
  if there.exitCode != 0 then return none
  let mut found := #[]
  for n in there.stdout.splitOn "\n" do
    let p := dir / n
    if ["cscl", "lexicon"].any (p.extension == some ·) then
      let one ← git #["show", s!"{version}:./{n}"]
      if one.exitCode != 0 then return none
      found := found.push (p, one.stdout)
  return some found

/-- The statements in these files, and the words of a tongue for them. -/
def parseSources (files : Array (System.FilePath × String)) : List Line × List (String × String) := Id.run do
  let mut (lines, words) := (([] : List Line), ([] : List (String × String)))
  for (p, text) in files do
    let domain := (p.parent.bind (·.fileName)).getD ""
    if p.extension == some "cscl" then lines := lines ++ toldIn domain text
    else for l in text.splitOn "\n" do match l.splitOn " " with
      | n :: "=" :: rest => lines := lines ++ [⟨s!"{domain}.{n}", .declared, rest⟩]
      | _ :: n :: rest => words := words ++ [(s!"{p.fileName.getD ""}:{domain}.{n}", " ".intercalate rest)]
      | _ => pure ()
  return (lines, words)

/-- The words in a statement, without what marks that one is spoken of again. -/
def Line.words (l : Line) : List String :=
  l.says.filterMap fun w => if w.contains '.' && !w.front.isDigit then some (w.dropWhile (· == '_')).toString else none

/-- Is it seen from a law that nothing is refused by it that passed before? So it is when it speaks of what was not there: of a thing told
apart by a new word, or by how many there may be at most along a new morphism. -/
def Line.isConservative (l : Line) (fresh : List String) : Bool :=
  let (about, says) := l.says.span (· != ":")
  let names (w : String) := (w.dropWhile (· == '_')).toString
  if about.any (fresh.contains <| names ·) then true else
  let rec most : List String → Bool
    | w :: "(" :: rest => (!w.contains '.' || w.front.isDigit) && most rest
    | w :: "[" :: "." :: "." :: rest => (!w.contains '.' || fresh.contains (names w)) && most rest
    | w :: "[" :: "0" :: rest => (!w.contains '.' || fresh.contains (names w)) && most rest
    | w :: "[" :: rest => !w.contains '.' && most rest
    | _ :: rest => most rest
    | [] => true
  most (says.drop 1)

/-- What is told of the change from the one to the other. The one before is a directory, or a version that git has of the other. -/
def versionDiff (told : String) (old new : System.FilePath) : IO (Array String) := do
  unless ← new.isDir do return #[s!"[FAIL] command:compare / code:no_such_directory / name:{new}"]
  let some before ← (if ← old.isDir then some <$> filesBelow old else snapshotAt told new)
    | return #[s!"[FAIL] command:compare / code:no_such_version / name:{told}"]
  let ((was, wasWords), (now, nowWords)) := (parseSources before, parseSources (← filesBelow new))
  if was.isEmpty then return #[s!"[FAIL] command:compare / code:no_source / name:{told}"]
  let at' (ls : List Line) : Std.HashMap String Line := ls.foldl (fun m l => m.insert l.name l) {}
  let (before, after) := (at' was, at' now)
  let gone := was.filter (!after.contains ·.name)
  let come := now.filter (!before.contains ·.name)
  -- One that says the same under another name is only called otherwise.
  let renamed := gone.filterMap fun l => if l.what != .claimed then none else
    (come.find? fun n => n.what == .claimed && n.says == l.says).map fun n => (l.name, n.name)
  let lost := (gone.filter fun l => !renamed.any (·.1 == l.name)).map (·.name)
  let come := come.filter fun l => !renamed.any (·.2 == l.name)
  let altered := (was.filter fun l => after[l.name]?.any fun n => n.says != l.says || n.what != l.what).map (·.name)
  -- What is defined with a new word is new too.
  let fresh := now.foldl (init := (come.filter (·.what == .declared)).map (·.name)) fun fs l =>
    if l.what == .defined && !before.contains l.name && l.words.any fs.contains then l.name :: fs else fs
  let tightened := (come.filter fun l => l.what == .claimed && !l.isConservative fresh).map (·.name)
  let added := (come.filter fun l => !tightened.contains l.name).map (·.name)
  let kept (key : String) := after.contains (((key.splitOn ":").getD 1 ""))
  let reworded := wasWords.filterMap fun (k, t) => if kept k && !nowWords.contains (k, t) then some k else none
  let breaks := [("lost", lost), ("altered", altered), ("tightened", tightened), ("reworded", reworded)].filter (!·.2.isEmpty)
  let more := [("added", added), ("renamed", renamed.map fun (a, b) => s!"{a}->{b}")].filter (!·.2.isEmpty)
  let kind := if !breaks.isEmpty then "BREAKING" else if !added.isEmpty then "EXTENDING" else "KEEPING"
  let domains := ((lost ++ altered ++ tightened ++ added ++ renamed.map (·.2) ++ reworded.map fun k => (k.splitOn ":").getD 1 "").map fun n => (n.splitOn ".").headD "").eraseDups
  let list (l : List String) := s!"[{", ".intercalate l}]"
  return (breaks ++ more).toArray.map (fun (k, l) => s!"[INFO] {k}:{list l}") |>.push
    s!"[{kind}] of:{if domains.isEmpty then "nothing" else list domains}{String.join ((breaks ++ more).map fun (k, l) => s!" / {k}:{l.length}")}"

end Cscl
