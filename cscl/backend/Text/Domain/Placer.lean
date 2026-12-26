import Text.Domain
import Text.Word.Definer

/-! Takes the sources and tells whether each sentence stands in a file where it may stand. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- The files of which a word uses what was declared there, or defined there with what others declare. A word of the same file that is only
defined says no more than what it is defined by. -/
def filesOf (env : Environment) (ws : Array Name) (files : Array Source) (n : Name) : Array String :=
  let used := (reach env ws n).insert n
  let of := used.toList.filterMap fun m => if m.getPrefix == n.getPrefix then none else some (m.getPrefix.componentsRev.headD .anonymous).toString
  files.filterMap fun f => if f.declares.any used.contains || of.contains f.name then some f.name else none

/-- The words and the sentences of `layout.cscl`, which say what an interpretation is and where it stands. They are read apart, so that they
are no words of the sources. -/
def layout : CommandElabM (Book × Array Record) := do
  let env ← getEnv
  let b : Book := entries.getState env
  let before := (records.getState env).size
  -- Of the language only its grammar is taken: a source may have the same words.
  let grammar : Array (String × String × Array String) := (pieces.getState env).filter fun (k, _) => !["noun", "verb"].contains k
  let forms : Array Entry := (entries.getState env).filter fun e => !["many", "single", "bare"].contains e.name.getPrefix.toString
  setEnv (lexicon.setState (entries.setState (pieces.setState env grammar) forms) #[])
  try
    dictionary s!"{layoutAt}/{if b.nounFirst then "en" else "ja"}.lexicon"
    for (s, l) in ← readSigned (← IO.FS.readFile s!"{layoutAt}/layout.cscl") "layout.cscl" `shape_stmt do
      try shape' s catch e => logError m!"file:layout.cscl / line:{l} / {e.toMessageData}"
    let now ← getEnv
    let all : Book := entries.getState now
    return (all, (records.getState now).extract before)
  finally setEnv env

/-- `library`: the one that supplies a domain. What is seen of the sources: in which file each sentence stands, and which domains it spans. These are the files whose words it uses, but its
own; of two of which one rests on the other, the one that rests on it. The sentences come with the domains, and what is of each. -/
structure Placed where
  book : Book
  rules : Array Record
  model : PartialModel
  claims : Array (Name × String × Array String × Nat)
  domains : Array (String × Array String × Nat)
  libraries : Array (String × Array String × Nat)
  /-- The morphisms that are declared, each with the file it is declared in and the two it goes between. -/
  relations : Array (Name × String × Array Name × Nat)

def Placed.is (l : Placed) (t : Target) (i : Nat) : Bool :=
  let b := l.book.bare
  b.sight.counts l.model (b.deep t) i [] == some true

def laidOut (files : Array Source) (book : Book) (rules : Array Record) (space : Name) (library : String → Option String) (inner settling : String → Bool) : CommandElabM Placed := do
  let env ← getEnv
  let ws := words.getState env
  let word (s : String) : CommandElabM Name := do
    match book.find? (·.name == space ++ .mkSimple s) with
    | some e => pure e.name | none => throwError "[FAIL] file:layout.cscl / code:no_word / wanted:{s}"
  let (record, file, domain) := (← word "record", ← word "file", ← word "domain")
  let (spans, setIn) := (← word "spans", ← word "set_in")
  let (supplies, restsOn, bundles) := (← word "supplies", ← word "rests_on", ← word "bundles")
  let describes ← word "describes"
  let (bears, settles) := (← word "bears", ← word "settles")
  let (calledAfter, opens, closes) := (← word "named_by", ← word "opens_with", ← word "closes_with")
  let (sort, relation) := (← word "sort", ← word "relation")
  let (declares, relates, joins) := (← word "declares", ← word "relates", ← word "joins")
  let uses := files.map fun f => (f.name, (f.declares ++ f.claims).flatMap (filesOf env ws files) |>.filter (· != f.name))
  let rests (g h : String) := uses.any fun (n, us) => n == g && us.contains h
  let mut d : PartialModel := {}
  let mut domains : Array (String × Nat) := #[]
  for f in files do
    let (d', i) := d.add (.thing domain)
    d := d'; domains := domains.push (f.name, i)
  let (d', tongue) := d.add (.thing (← word "language"))
  d := d'
  for (n, i) in domains do if inner n then d := d.line describes i tongue
  for (n, i) in domains do if settling n then
    let (d', j) := d.add (.thing (← word "configuration"))
    d := d'.line settles j i
  let supplied := domains.filterMap fun (n, i) => (library n).map (·, i)
  let mut libraries := #[]
  for l in (supplied.map (·.1)).toList.eraseDups do
    let (d', j) := d.add (.thing (← word "library"))
    d := d'
    for (m, i) in supplied do if m == l then
      d := d.line supplies j i
      for (n, k) in domains do if k == i && l.endsWith s!"/{n}" then d := d.line calledAfter i j
    libraries := libraries.push (l, domains.filterMap (fun (n, _) => if library n == some l then some n else none), j)
    -- The libraries the language comes with are called by the word for it.
    if l.startsWith "standard/" then d := d.line bundles tongue j
  -- What the name of a domain is made of: the names of two others.
  for (n, i) in supplied.filterMap (fun (_, i) => domains.find? (·.2 == i)) do
    for (a, j) in domains do for (b, k) in domains do if n == s!"{a}_{b}" then d := (d.line opens i j).line closes i k
  let mut under := #[]
  for (n, i) in domains do
    let on := domains.filter fun (m, _) => m != n && rests n m
    for (_, k) in on do d := d.line restsOn i k
    under := under.push (n, on.map (·.1), i)
  -- What each source declares: its objects, and its morphisms with the two objects they go between. The word for numbers is an object too.
  let known : Book := entries.getState env
  let mut objects : Array (Name × Nat) := #[]
  for (n, i) in domains do
    let mine := (files.filter (·.name == n)).flatMap (·.declares) ++ (known.filter fun e => e.number && e.name.getPrefix.componentsRev.head? == some (.mkSimple n)).map (·.name)
    for o in mine do if (known.find? (·.name == o)).any (·.ends.isNone) then
      let (d', j) := d.add (.thing sort)
      d := d'.line declares i j
      objects := objects.push (o, j)
  let mut relations := #[]
  for f in files do for (n, i) in domains do if n == f.name then for r in f.declares do
    if let some (x, y) := (known.find? (·.name == r)).bind (·.ends) then
      let ends := #[x, y].map fun e => (known.above e).getLast?.getD e
      let (d', j) := d.add (.thing relation)
      d := d'.line relates i j
      for (o, k) in objects do if ends.contains o then d := d.line joins j k
      relations := relations.push (r, n, ends, j)
  let mut claims := #[]
  for f in files do
    let (d', i) := d.add (.thing file)
    d := d'
    for c in f.claims do
      -- A word that is declared between two domains spans both, and so does what is said with it.
      let own := filesOf env ws files c
      let used := (own ++ if own.contains f.name then (uses.filter (·.1 == f.name)).flatMap (·.2) else #[]).filter (· != f.name) |>.toList.eraseDups.toArray
      let far := used.filter fun g => !used.any (rests · g)
      let (d', j) := d.add (.thing record)
      d := d'.line setIn j i
      for (n, k) in domains do if n == f.name then d := d.line bears k j
      for (n, k) in domains do if far.contains n then d := d.line spans j k
      claims := claims.push (c, f.name, far, j)
  return { book, rules, model := d, claims, domains := under, libraries, relations }

/-- The names written in a source, each as it stands there. -/
def wordsIn (text : String) : List String :=
  ((text.map fun c => if nameChar c || c == '.' then c else ' ').splitOn " ").filter fun w => !w.isEmpty && !w.front.isDigit

end Cscl
