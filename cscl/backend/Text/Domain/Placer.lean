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

/-- The words and the sentences of a domain that describes the language itself, of which `at'` is the directory. They are read apart, so that they are
no words of the sources. -/
def normsAt (at' : System.FilePath) : CommandElabM (Book × Array Record) := do
  let file := s!"{at'.fileName.getD ""}.cscl"
  let env ← getEnv
  let b : Book := entries.getState env
  let before := (records.getState env).size
  -- Of the language only its grammar is taken: a source may have the same words.
  let grammar : Array (String × String × Array String) := (pieces.getState env).filter fun (k, _) => !["noun", "verb"].contains k
  let forms : Array Entry := (entries.getState env).all.filter fun e => !["many", "single", "bare"].contains e.name.getPrefix.toString
  setEnv (lexicon.setState (entries.setState (pieces.setState env grammar) forms) #[])
  try
    dictionary s!"{at'}/{if b.nounFirst then "en" else "ja"}.lexicon"
    let stmts ← readSigned (← IO.FS.readFile s!"{at'}/{file}") file `shape_stmt
    for (s, l) in stmts do
      try shape' s (stmts.map (·.1)) catch e => logError m!"file:{file} / line:{l} / {e.toMessageData}"
    let now ← getEnv
    let all : Book := entries.getState now
    return (all, (records.getState now).extract before)
  finally setEnv env

/-- What `layout.cscl` says: what an interpretation is and where it stands. -/
def layout : CommandElabM (Book × Array Record) := normsAt layoutAt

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
  /-- Of what a configuration rests on: each domain that is interpreted in more than one way, none of which it admits, with the ways. -/
  unchosen : Array (String × Array String)
  /-- The morphisms of one's own domains that a word is defined by and no law speaks of: such a word tells nothing apart. -/
  idle : Array Name

def Placed.is (l : Placed) (t : Target) (i : Nat) : Bool :=
  let b := l.book
  b.sight.counts l.model (b.deep t) i [] == some true

def laidOut (files : Array Source) (book : Book) (rules : Array Record) (space : Name) (library : String → Option String) (classified : String → Array String) (inner settling : String → Bool)
    (ways : Array (String × Array String)) : CommandElabM Placed := do
  let env ← getEnv
  let ws := words.getState env
  let word (s : String) : CommandElabM Name := do
    match book.entry? (space ++ .mkSimple s) with
    | some e => pure e.name | none => throwError "[FAIL] file:layout.cscl / code:no_word / wanted:{s}"
  let (record, file, domain) := (← word "record", ← word "file", ← word "domain")
  let (spans, setIn) := (← word "spans", ← word "set_in")
  let (supplies, restsOn, bundles) := (← word "supplies", ← word "rests_on", ← word "bundles")
  let (describes, explicates) := (← word "describes", ← word "explicates")
  let (bears, settles) := (← word "bears", ← word "settles")
  let (calledAfter, opens, closes) := (← word "named_by", ← word "opens_with", ← word "closes_with")
  let (sort, relation) := (← word "sort", ← word "relation")
  let (declares, relates, joins) := (← word "declares", ← word "relates", ← word "joins")
  -- A configuration may declare and claim nothing: what it rests on is seen from the words it defines.
  let told (f : Source) := f.declares ++ f.claims ++ if settling f.name then ws.filter (·.getPrefix == space ++ .mkSimple f.name) else #[]
  let uses := files.map fun f => (f.name, (told f).flatMap (filesOf env ws files) |>.filter (· != f.name))
  let rests (g h : String) := uses.any fun (n, us) => n == g && us.contains h
  let mut d : PartialModel := {}
  let mut domains : Array (String × Nat) := #[]
  for f in files do
    let (d', i) := d.add (.thing domain)
    d := d'; domains := domains.push (f.name, i)
  let (d', tongue) := d.add (.thing (← word "language"))
  let (d', dictionary) := d'.add (.thing (← word "dictionary"))
  d := d'
  -- A library is explicated by the dictionary if a word that one of its domains declares is tied there to more than that there is such a thing, or plays a part.
  let explicated := domains.filter fun (n, _) => (entries.getState env : Book).all.any fun e => e.name.getPrefix == space ++ .mkSimple n && (e.number || e.successor || e.order || (roles.getState env).any (space ++ ·.2 == e.name))
  for (n, i) in domains do if inner n then d := d.line describes i tongue
  -- What tells the place of the domains tells its own.
  let locates ← word "locates"
  for (n, i) in domains do if inner n && n == (← word "layout").getString! then for (_, k) in domains do d := d.line locates i k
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
    if explicated.any fun (n, _) => library n == some l then d := d.line explicates dictionary j
    -- The libraries the language comes with are called by the word for it.
    if s!"{← wayTo "library"}/{l}".startsWith s!"{← wayTo "standard"}/" then d := d.line bundles tongue j
  -- What the name of a domain is made of: the names of two others.
  for (n, i) in supplied.filterMap (fun (_, i) => domains.find? (·.2 == i)) do
    for (a, j) in domains do for (b, k) in domains do if n == s!"{a}_{b}" then d := (d.line opens i j).line closes i k
  -- What a domain is a species of is told where it interprets the other: there a word of its own name is defined by a genus of that one.
  let (speciesOf, nestsIn) := (← word "species_of", ← word "nests_in")
  let all : Book := entries.getState env
  for (n, i) in domains do for (a, j) in domains do
    if domains.any (·.1 == s!"{a}_{n}") then
      let own := all.entry? (space ++ .mkSimple s!"{a}_{n}" ++ .mkSimple n)
      if own.any fun e => (all.above e.name).any fun g => g != e.name && g.getPrefix == space ++ .mkSimple a then d := d.line speciesOf i j
      -- In which a library stands is seen where that is read by which it would be a species.
      for (l, _, k) in libraries do for (m, _, h) in libraries do
        if library n == some l && l == s!"{m}/{n}" && library a == some m && k != h then d := d.line nestsIn k h
  let mut under := #[]
  for (n, i) in domains do
    let on := domains.filter fun (m, _) => m != n && rests n m
    for (_, k) in on do d := d.line restsOn i k
    under := under.push (n, on.map (·.1), i)
  -- What each source declares: its objects, and its morphisms with the two objects they go between. The word for numbers is an object too.
  let known : Book := entries.getState env
  let mut objects : Array (Name × Nat) := #[]
  for (n, i) in domains do
    let mine := (files.filter (·.name == n)).flatMap (·.declares) ++ (known.all.filter fun e => e.number && e.name.getPrefix.componentsRev.head? == some (.mkSimple n)).map (·.name)
    for o in mine do if (known.entry? o).any (·.ends.isNone) then
      let (d', j) := d.add (.thing sort)
      d := d'.line declares i j
      objects := objects.push (o, j)
  let mut relations := #[]
  for f in files do for (n, i) in domains do if n == f.name then for r in f.declares do
    if let some (x, y) := (known.entry? r).bind (·.ends) then
      let ends := #[x, y].map fun e => (known.above e).getLast?.getD e
      let (d', j) := d.add (.thing relation)
      d := d'.line relates i j
      for (o, k) in objects do if ends.contains o then d := d.line joins j k
      relations := relations.push (r, n, ends, j)
  let employs ← word "employs"
  let reserved := domains.filterMap fun (n, _) =>
    let own := known.all.filter fun e => e.name.getPrefix == space ++ .mkSimple n
    if !own.isEmpty && own.all fun e => e.number || e.successor || e.order then some n else none
  -- That it is defined as a species, and where: also where that is not read here.
  let classifiedBy ← word "classified_by"
  for (n, i) in domains do for _ in classified n do
    let (d', j) := d.add (.thing file)
    d := d'.line classifiedBy i j
  -- What a domain is about is the object of its own name. The one that only gives names to what the dictionary has reserved is about that.
  let standsFor ← word "stands_for"
  for (n, i) in domains do for (o, j) in objects do
    if o == space ++ .mkSimple n ++ .mkSimple n || (reserved.contains n && o.getPrefix == space ++ .mkSimple n) then d := d.line standsFor i j
  let mut claims := #[]
  let mut employed : Array Name := #[]
  for f in files do
    let (d', i) := d.add (.thing file)
    d := d'
    for c in f.claims do
      -- A word that is declared between two domains spans both, and so does what is said with it. Where a domain has objects of its own, its
      -- morphisms start or end there: what is said with them spans what it speaks of, not all that the domain rests on.
      let own := filesOf env ws files c
      let between := own.contains f.name && !f.declares.any fun r => (known.entry? r).any (·.ends.isNone)
      -- What only gives names to what the dictionary has reserved is no other domain: how a word stands to the language is told there.
      let used := (own ++ if between then (uses.filter (·.1 == f.name)).flatMap (·.2) else #[]).filter (fun n => n != f.name && !reserved.contains n) |>.toList.eraseDups.toArray
      let far := used.filter fun g => !used.any (rests · g)
      let (d', j) := d.add (.thing record)
      d := d'.line setIn j i
      for (n, k) in domains do if n == f.name then d := d.line bears k j
      for (n, k) in domains do if far.contains n then d := d.line spans j k
      claims := claims.push (c, f.name, far, j)
      let reached := reach env ws c
      employed := employed ++ (relations.filter fun (r, _, _) => reached.contains r).map (·.1)
      for (r, n, _, k) in relations do if n == f.name && reached.contains r then d := d.line employs j k
  -- The ways in which a domain is interpreted that says nothing of files: what rests on the bytes already needs none to be in one. One's own
  -- interpretation is a way too, and it is known by what it spans.
  let (candidate, construes, admits) := (← word "candidate", ← word "construes", ← word "admits")
  let mut unchosen := #[]
  for (n, i) in domains do if (library n).isSome && !rests n "file" then
    let own := (claims.filter fun (_, f, far, _) => (library f).isNone && !settling f && far.size ≥ 2 && rests f n).map (·.2.1)
    let all := ((ways.filter (·.1 == n)).flatMap (·.2) ++ own).toList.eraseDups
    for w in all do
      let (d', j) := d.add (.thing candidate)
      d := d'.line construes j i
      for (c, k) in domains do if settling c && rests c w then d := d.line admits k j
    if all.length ≥ 2 && domains.any fun (c, _) => settling c && rests c n && !all.any (rests c) then unchosen := unchosen.push (n, all.toArray)
  let defined := (files.filter fun f => (library f.name).isNone).flatMap fun f => (ws.filter (·.getPrefix == space ++ .mkSimple f.name)).filter fun w => !f.declares.contains w && !f.claims.contains w
  let idle := (relations.filter fun (r, n, _) => (library n).isNone && !employed.contains r && defined.any fun w => (reach env ws w).contains r).map (·.1)
  return { book, rules, model := d, claims, domains := under, libraries, relations, unchosen, idle }

/-- What stands under a genus in the layout, each with its way down from there: the names of what it is a species of, and its own. Only the last are
given, of which nothing else is a species, with all the differences on the way. -/
def Book.speciesOf (b : Book) (root : Name) : List (String × List Dif) :=
  let named (n : Name) : String := n.getString!
  let rec down (fuel : Nat) (g : Name) (way : String) (ds : List Dif) : List (String × List Dif) := match fuel with
    | 0 => []
    | fuel + 1 =>
      let below := b.all.toList.filterMap fun e => e.form.bind fun (g', ds') => if g' == g then some (e.name, ds') else none
      if below.isEmpty then [(way, ds)] else
      below.flatMap fun (n, ds') => down fuel n (if way.isEmpty then named n else s!"{way}/{named n}") (ds ++ ds')
  down b.all.size root "" []

/-- What the species of one genus are told apart by, each given by its differences: the axes, each a morphism with its side and what is at the other end,
whatever number of it is wanted; and, if there is but one, for each count of it which of the species allow it. Past the last bound all counts are alike. -/
def division (species : List (List Dif)) : List Dif × List (Nat × List Nat) :=
  let axisOf : Dif → Dif | .mk _ r u t => .mk .some r u t
  let bounds : Dif → Nat × Option Nat | .mk q _ _ _ => q.bounds
  let axes := species.flatten.foldl (fun l e => let a := axisOf e; if l.any (Dif.beq a) then l else l ++ [a]) []
  if axes.length != 1 then (axes, []) else
  let last := species.flatten.foldl (fun n e => max n (max (bounds e).1 ((bounds e).2.getD 0))) 0
  (axes, (List.range (last + 2)).map fun n => (n, (List.range species.length).filter fun i =>
    (species.getD i []).all fun e => (bounds e).1 ≤ n && (bounds e).2.all (n ≤ ·)))

/-- The genera at and below `root`, each with the species that are defined by it alone. -/
def Book.divisionsOf (b : Book) (root : Name) : List (Name × List (List Dif)) :=
  let rec down (fuel : Nat) (g : Name) : List (Name × List (List Dif)) := match fuel with
    | 0 => []
    | fuel + 1 =>
      let below := b.all.toList.filterMap fun e => e.form.bind fun (g', ds) => if g' == g then some (e.name, ds) else none
      if below.isEmpty then [] else (g, below.map (·.2)) :: below.flatMap fun (n, _) => down fuel n
  down b.all.size root

/-- Where the cases of the checks stand is held against the same norms. `cases`: the files, each by its way from where they all are. The directories
are told by the layout: each species of suite has one, whose way is that of its definition, and what its cases do is what sets it apart there. What is
asked is put to the domain that the directory has the name of; `domains`: those that the standard library supplies. An exact expectation has the
way of the input it is of. How each genus on the way is divided is held against the norms too. -/
def casesPlaced (cases domains : Array String) : CommandElabM Unit := do
  let space ← getCurrNamespace
  let (book, rules) ← layout
  let word (s : String) : CommandElabM Name := do
    match book.entry? (space ++ .mkSimple s) with
    | some e => pure e.name | none => throwError "[FAIL] file:layout.cscl / code:no_word / wanted:{s}"
  let mut d : PartialModel := {}
  let (d', tongue) := d.add (.thing (← word "language"))
  let (d', library) := d'.add (.thing (← word "library"))
  d := d'.line (← word "bundles") tongue library
  let mut supplied : Array (String × Nat) := #[]
  for n in domains do
    let (d', i) := d.add (.thing (← word "domain"))
    d := d'.line (← word "supplies") library i
    supplied := supplied.push (n, i)
  let mut suites : Array (String × Nat) := #[]
  let mut genera : Array (String × Nat) := #[]
  for (way, ds) in book.speciesOf (← word "suite") do
    let (d', k) := d.add (.thing (← word "genus"))
    d := d'
    genera := genera.push (way, k)
    unless cases.any (·.startsWith s!"{way}/") do continue
    let (d', j) := d.add (.thing (← word "suite"))
    d := d'.line (← word "displays") j k
    for .mk q r u t in ds do if 0 < q.bounds.1 then
      let kind := (book.flat t).1
      let (d', o) := if kind == (← word "language") then (d, tongue) else d.add (.thing kind)
      d := if u then d'.line r o j else d'.line r j o
    suites := suites.push (way, j)
  let mut divided : Array (String × Nat) := #[]
  for (g, species) in book.divisionsOf (← word "suite") do
    let (axes, counts) := division species
    let (d', v) := d.add (.thing (← word "division"))
    d := d'; divided := divided.push (s!"division:{g.getString!}", v)
    for _ in axes do
      let (d', a) := d.add (.thing (← word "axis"))
      d := d'.line (← word "follows") v a
    let mut kinds : Array Nat := #[]
    for _ in species do
      let (d', k) := d.add (.thing (← word "kind"))
      d := d'; kinds := kinds.push k
    for (n, allowing) in counts do
      let (d', c) := d.add (.thing (← word "count"))
      d := d'; divided := divided.push (s!"division:{g.getString!} / count:{n}", c)
      for i in allowing do d := d.line (← word "allows") kinds[i]! c
  let mut placed : Array (String × Nat) := #[]
  -- The ways of three species that more is told of, wherever their definitions put them.
  let wayOf (s : String) : CommandElabM String := do
    let n := (← word s).getString!
    match suites.find? fun (w, _) => w.endsWith s!"/{n}" with | some (w, _) => pure s!"{w}/" | none => throwError "[FAIL] genus:{s} / code:no_directory"
  let (asked, exact, given) := (← wayOf "question", ← wayOf "exact", s!"{(← word "input").getString!}/")
  for c in cases do
    let (d', i) := d.add (.thing (← word "case"))
    d := d'
    placed := placed.push (c, i)
    let near := "/".intercalate (c.splitOn "/").dropLast
    if near.isEmpty then continue
    let own := suites.find? fun (s, _) => c.startsWith s!"{s}/" || near == s
    let j ← match own with
      | some (_, j) => pure j
      | none =>
        let (d', j) := d.add (.thing (← word "suite"))
        d := d'; suites := suites.push (near, j)
        pure j
    d := d.line (← word "belongs_to") i j
    if c.startsWith asked then
      let of := (((c.drop asked.length).toString).splitOn "/").headD ""
      if let some (_, k) := supplied.find? (·.1 == of) then d := d.line (← word "targets") i k
  for (e, i) in placed do if e.startsWith exact then
    let way := (((e.drop exact.length).toString.splitOn ".").headD "")
    for (c, j) in placed do
      if c.startsWith s!"{given}{way}." || c.startsWith s!"{given}{way}/" then d := d.line (← word "expects") i j
  let placement : Placed := { book, rules, model := d, claims := #[], domains := #[], libraries := #[], relations := #[], unchosen := #[], idle := #[] }
  let mut broken := false
  for (what, i) in (placed.map fun (c, i) => (s!"case:{c}", i)) ++ (suites.map fun (s, j) => (s!"suite:{s}", j)) ++ (genera.map fun (s, k) => (s!"genus:{s}", k)) ++ divided do for r in rules do
    if r.what.all && placement.is r.what.subject i && placement.is r.what.says i == r.what.denied then
      broken := true
      logError m!"[FAIL] {what} / code:norm_not_met / norm:{r.name.said}"
  unless broken do logInfo m!"[OK] cases:{cases.size} / suites:[{", ".intercalate (suites.map (·.1)).toList}]"

/-- Where the domains that describe the language stand is held against the same norms. A species of such a domain that has domains below it is a shelf:
it accepts what falls under its definition, and carries what stands in its directory. `domains`: each by its way from the root, after a sign for whether
its laws are held against facts, with the layout itself among them. -/
def shelvesHeld (domains : Array (Bool × String)) : CommandElabM Unit := do
  let space ← getCurrNamespace
  let (book, rules) ← layout
  let word (s : String) : CommandElabM Name := do
    match book.entry? (space ++ .mkSimple s) with
    | some e => pure e.name | none => throwError "[FAIL] file:layout.cscl / code:no_word / wanted:{s}"
  let ways ← layoutWays
  let backend ← wayTo "backend"
  let mut d : PartialModel := {}
  let (d', tongue) := d.add (.thing (← word "language"))
  d := d'
  let mut placed : Array (String × Nat) := #[]
  for (seen, way) in domains do
    let (d', i) := d.add (.thing (← word "domain"))
    d := d'.line (← word "describes") i tongue
    if seen then
      let (d', j) := d.add (.thing (← word "fact"))
      d := d'.line (← word "confronts") i j
    placed := placed.push (way, i)
  let held (d : PartialModel) (t : Target) (i : Nat) : Bool := book.sight.counts d (book.deep t) i [] == some true
  let mut shelves := #[]
  for (n, way) in ways do if way.startsWith s!"{backend}/" && !placed.any (·.1 == way) then
    let (d', k) := d.add (.thing (← word "shelf"))
    let mut d' := d'
    for (w, i) in placed do
      if held d (.word (← word n)) i then d' := d'.line (← word "accepts") k i
      if w.startsWith s!"{way}/" then d' := d'.line (← word "carries") k i
    d := d'
    shelves := shelves.push (n, k)
  let asked := rules.filter fun r => r.what.all && (book.flat r.what.subject).1 == space ++ `shelf
  let mut broken := false
  for r in asked do
    let not' := shelves.filter fun (_, k) => held d r.what.subject k && held d r.what.says k == r.what.denied
    unless not'.isEmpty do
      broken := true
      logError m!"[FAIL] norm:{r.name.getString!} / of:{shelves.size} / not_so:{not'.size} / such_as:[{", ".intercalate (not'.map (·.1)).toList}]"
  unless broken do logInfo m!"[OK] norm:{", ".intercalate (asked.map (·.name.getString!)).toList} / of:{shelves.size} / holding:{placed.size}"

/-- The names written in a source, each as it stands there. -/
def wordsIn (text : String) : List String :=
  ((text.map fun c => if nameChar c || c == '.' then c else ' ').splitOn " ").filter fun w => !w.isEmpty && !w.front.isDigit

/-- The interpretations that stand in the libraries, by the domain each is called by before its own: `os_linux` is one of `os`. One that another
of them rests on is a step on the way there, and none to be chosen. -/
def waysOf (places : Array System.FilePath) (domains : Array String) : IO (Array (String × Array String)) :=
  domains.mapM fun n => do
    let there ← places.filterMapM fun p => do
      let name := s!"{n}_{p.fileName.getD ""}"
      if !(← (p / name).isDir) then return none
      let sources := (← (p / name).readDir).filter (·.path.extension == some "cscl")
      let on := (← sources.mapM fun f => return (wordsIn (← IO.FS.readFile f.path)).map fun w => (w.splitOn ".").headD "").toList.flatten.eraseDups
      return some (name, on)
    return (n, (there.filter fun (w, _) => !there.any fun (v, on) => v != w && on.contains w).map (·.1))

/-- Holds what was seen against the norms in a directory. Each line of what was seen names a thing and its word, `thing name word`, or tells how two
stand, `line morphism one other`; or that it is not looked at whether any stand so, `unseen morphism`. Where a norm says that something must be so, what is not is only told of: it is still to be reached. Where it says
that it is so, that is a failure. -/
def factsHeld (norms : System.FilePath) (lines : Array String) : CommandElabM Unit := do
  let space ← getCurrNamespace
  let (book, rules) ← normsAt norms
  let word (s : String) : CommandElabM Name := do
    match book.entry? (space ++ .mkSimple s) with
    | some e => pure e.name | none => throwError "[FAIL] file:{norms} / code:no_word / wanted:{s}"
  let mut d : PartialModel := {}
  let mut placed : Std.HashMap String Nat := {}
  let mut things : Array (String × Nat) := #[]
  let mut unseen : List Name := []
  for l in lines do match l.splitOn " " with
    | ["unseen", m] => unseen := (← word m) :: unseen
    | ["thing", n, w] =>
      if placed.contains n then throwError "[FAIL] code:already_named / of:{n}"
      let (d', i) := d.add (.thing (← word w))
      d := d'; placed := placed.insert n i; things := things.push (n, i)
    | ["line", m, a, b] =>
      let (some i, some j) := (placed[a]?, placed[b]?) | throwError "[FAIL] code:not_told / of:[{a}, {b}]"
      d := d.line (← word m) i j
    | _ => throwError "[FAIL] code:no_fact / of:{l}"
  let is (t : Target) (i : Nat) : Bool := book.sight.counts d (book.deep t) i [] == some true
  for r in rules do
    let of := things.filter fun (_, i) => is r.what.subject i
    let broken := (of.filter fun (_, i) => is r.what.says i == r.what.denied).map (·.1)
    -- That some are so is missed by all of them, or by none.
    let broken := if r.what.all || broken.size == of.size then broken else #[]
    let text := s!"norm:{r.name.getString!} / of:{of.size} / not_so:{broken.size}"
    -- Of nothing it cannot be seen that what must be so is so, nor of what is not looked at.
    let reads := book.morphismsOf (book.deep r.what.subject) ++ book.morphismsOf (book.deep r.what.says)
    if (of.isEmpty || reads.any unseen.contains) && r.what.norm then
      let text := s!"norm:{r.name.getString!} / of:{of.size} / not_so:0"
      logInfo m!"[OPEN] {text} / code:nothing_seen"
      continue
    let which := s!" / such_as:[{", ".intercalate (broken.extract 0 60).toList}]"
    if broken.isEmpty then logInfo m!"[OK] {text}" else if r.what.norm then logInfo m!"[OPEN] {text}{which}" else logError m!"[FAIL] {text}{which}"

end Cscl
