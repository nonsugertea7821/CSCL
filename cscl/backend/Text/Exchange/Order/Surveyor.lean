import Text.Exchange.Order.Loader

/-! Looks at what stands in the repository and lays down what is seen as facts, which are held against the norms of the domains of the backend. Each
norm that an aim comes to is held so: the facts are found here, and what is to be so is told by the norm alone. -/

set_option autoImplicit false

open Lean

namespace Cscl

/-- The domains of norms that something is held against by the tool: what a law says that stands elsewhere is only written down. -/
def enforced : List String := ["canon", "layout", "renaming", "agenda", "dependence", "composition", "implementation", "rehearsal",
  "partition", "architecture", "terminology", "canon_terminology", "verification", "optimization", "delivery", "application", "feature"]

/-- Holds where the domains that describe the language stand against the layout. Which of them have their laws held against facts is told by the tool that
does it, and not by where they stand. -/
def shelvings (root : System.FilePath := "..") : IO (Array String) := do
  let backend ← wayTo "backend"
  let mut found := #[]
  if ← (root / backend).isDir then for f in ← (root / backend).walkDir do if f.extension == some "cscl" then
    let dir := "/".intercalate (((f.parent.getD ".").components).drop (root.components.length))
    unless found.contains dir do found := found.push dir
  let (seen, beside) := (found.qsort (· < ·)).partition fun d => enforced.contains ((d.splitOn "/").getLastD "")
  let quoted (l : Array String) : String := ", ".intercalate (l.map String.quote).toList
  let text := asking s!"{dictionaries "en"}#shelves {quoted seen} beside {quoted beside}"
  let read ← ["layout.cscl", "en.lexicon"].mapM fun (f : String) => IO.FS.readFile (layoutAt / f)
  return (← memoized (joinedInputs (text :: read)) none (runCharged text)).filter fun l => !l.startsWith "[OK] record:"

/-- The examples, each on a line after its law, and on the same line of the other file whether the law is so in it. -/
def examplesAt : System.FilePath := "cases" / "input" / "unit" / "examples.txt"
def verdictsAt : System.FilePath := "cases" / "expectation" / "exact" / "unit" / "examples.txt"

def keptExamples : IO (Array String) := do
  let (given, wanted) := (← IO.FS.lines examplesAt, ← IO.FS.lines verdictsAt)
  return (Array.range (max given.size wanted.size)).map fun i =>
    let (law, things) := match (given[i]?.getD "").splitOn " " with | l :: rest => (l, rest) | [] => ("", [])
    let (of, way) := match (wanted[i]?.getD "").splitOn " " with | [l, w] => (l, w) | _ => ("", "")
    " ".intercalate (law :: (if law == of then way else "told_of_another") :: things)

/-- Holds the examples that were written down against the laws that the tool holds something against. `others`: laws that stand elsewhere, by their domain. -/
def examples (others : List (String × System.FilePath) := []) : IO (Array String) := do
  let kept ← keptExamples
  let tasks ← enforced.mapM fun d => IO.asTask do
    let own := kept.filterMap fun l => (l.dropPrefix? s!"{d}.").map (·.toString)
    against "examples" d own ((others.find? (·.1 == d)).map (·.2))
  return ((← tasks.mapM fun t => do IO.ofExcept (← IO.wait t)).zip enforced).toArray.flatMap fun (said, d) => said.map fun l => l.replace " example:" s!" example:{d}."

/-- The examples as facts: which law each is of, whether the tool takes it as it was written down, and which conditions are not so in it. They are made
from the laws alone, and no technique looks for a path without an end. -/
def illustrated (said : Array String) : Array String := Id.run do
  let mut told := #["thing technique:examples technique"]
  for (l, n) in said.zipIdx do
    let after (w : String) := ((l.splitOn w)[1]?.map fun r => (r.splitOn " ").headD "").filter (!·.isEmpty)
    if let some law := after " / illustrates:" then
      told := told ++ #[s!"thing example:{n} case", s!"line illustrates example:{n} law:{law}"]
      if !failed l then told := told.push s!"line accepts tool example:{n}"
    if let some law := after " / violates:" then
      told := told ++ #[s!"thing example:{n} case", s!"line violates example:{n} law:{law}"]
      if !failed l then told := told.push s!"line rejects tool example:{n}"
    if let some row := (l.splitOn " / lacks:[")[1]? then for k in ((row.dropEnd 1).toString.splitOn ", ") do if !k.isEmpty then
      told := told ++ #[s!"thing condition:{n}:{k} condition", s!"line lacks example:{n} condition:{n}:{k}"]
  return told

/-- Writes down the examples of the laws that have none. Those of a law that is another than it was stay as they are, until a person takes them away. -/
def exemplify : IO (Array String) := do
  let said ← examples
  let new := said.filterMap fun l => match l.splitOn " / code:not_written_down / made:\"" with
    | [a, b] => some ((((a.splitOn " example:").getLastD "").splitOn ".").headD "" ++ "." ++ (b.dropEnd 1).toString) | _ => none
  let kept ← keptExamples
  let all := (kept ++ new).toList.map (·.splitOn " ")
  let lay (f : System.FilePath) (l : List (List String)) : IO Unit := IO.FS.writeFile f ("\n".intercalate (l.map (" ".intercalate ·)) ++ "\n")
  lay examplesAt (all.map fun l => l.take 1 ++ l.drop 2)
  lay verdictsAt (all.map (·.take 2))
  return (said.filter fun l => failed l && !(l.splitOn "code:not_written_down").length > 1).push s!"[OK] command:examples / added:{new.size} / kept:{kept.size}"

/-- What a record names by a morphism. -/
def namedBy (w : String) : List String → List String
  | a :: "(" :: b :: rest => if a == w then b :: namedBy w rest else namedBy w ("(" :: b :: rest)
  | _ :: rest => namedBy w rest
  | [] => []

def bareName (n : String) : String := (n.drop 1).toString

/-- The records of the memory, the names of those that were replaced, and the aims that were not. -/
def standingAims (logs : Option (List System.FilePath)) : IO (List (String × List String) × List String × List (String × List String)) := do
  let mut records : List (String × List String) := []
  for f in ← logs.elim (memoryFiles "log.cscl") pure do
    for l in toldIn "" (← IO.FS.readFile f) do if l.says.contains ".because" then records := (l.name, l.says) :: records
  let gone := records.flatMap fun (_, says) => namedBy ".replacing" says
  let open' := records.reverse.filter fun (n, says) => says.head? == some ".aim" && !gone.contains n
  return (records, gone, open')

/-- Holds the aims of the memory against the norms for aims. An aim is defined as the law that has its name; the record that meets it is told by the
memory. One that was replaced is none any more. `lines`: what the norms were told of. A law witnessed by no fact is only written down; what the layout says
is held against each domain that is read, and what each answer took against its ceiling, and neither is told of there. -/
def aims (logs : Option (List System.FilePath) := none) (lines : Option (Array String) := none) : IO (Array String) := do
  let lines ← lines.elim (IO.FS.lines ("cases" / "expectation" / "exact" / "integration.txt")) pure
  let seen : Std.HashSet String := .ofArray (lines.filterMap fun l => do
    let l ← ((l.dropPrefix? "[OK] norm:").orElse fun _ => l.dropPrefix? "[OPEN] norm:").map (·.toString)
    if (l.splitOn " / of:0 ").length > 1 || (l.splitOn "code:nothing_seen").length > 1 then none else return (l.splitOn " / ").headD "")
  -- What was seen of some and is so of all of them.
  let borne : Std.HashSet String := .ofArray (lines.filterMap fun l => do
    let l ← (l.dropPrefix? "[OK] norm:").map (·.toString)
    if (l.splitOn " / of:0 ").length > 1 then none else return (l.splitOn " / ").headD "")
  -- One that speaks of the whole repository is not fulfilled by what was seen of a part of it.
  let partly : Std.HashSet String := .ofList (lines.toList.flatMap fun l => match l.splitOn "norm:coverage_told / " with
    | [_, of] => match of.splitOn "such_as:[" with
      | [_, l] => ((l.splitOn "]").headD "").splitOn ", " |>.map fun n => (n.splitOn ":").getLastD ""
      | _ => []
    | _ => [])
  let mut told := #["thing tool command", "thing language language", "unseen loosens"]
  let mut demanded : List String := []
  let mut laws : List String := []
  for d in enforced do
    told := told ++ #[s!"thing domain:{d} domain", s!"line enforces tool domain:{d}"]
    for l in (parseSources (← filesBelow (layoutAt.parent.getD "." / d) ["cscl"])).1 do if l.what == .claimed then
      let n := (l.name.splitOn ".").getLastD ""
      if laws.contains n then return #[s!"[FAIL] law:{n} / code:already_named"]
      laws := n :: laws
      if l.says.contains "must" then demanded := n :: demanded
      told := told ++ #[s!"thing law:{n} law", s!"line governs law:{n} domain:{d}"]
      if d == "layout" || n == "cost_told" || d == "agenda" || seen.contains n then told := told ++ #[s!"thing fact:{n} fact", s!"line witnesses fact:{n} law:{n}"]
  let (records, gone, open') ← standingAims logs
  -- A law is a detail of an aim if its name begins with that of the aim; it is still demanded as long as it is told as what has to be.
  for n in demanded do
    told := told.push s!"line demands language law:{n}"
    if borne.contains n && !partly.contains n then told := told ++ #[s!"thing holding:{n} fact", s!"line satisfies holding:{n} law:{n}"]
  for n in laws do unless open'.any (bareName ·.1 == n) do for a in laws do
    if a.endsWith "_told" && a != n && n.startsWith (a.dropEnd "told".length).toString then told := told.push s!"line refines law:{n} law:{a}"
  for (n, _) in open' do
    told := told.push s!"thing {bareName n} aim"
    if laws.contains (bareName n) then told := told.push s!"line defined_as {bareName n} law:{bareName n}"
  for (r, says) in records do for n in namedBy ".meeting" says do if open'.any (·.1 == n) then
    told := told ++ #[s!"thing report:{bareName r}:{bareName n} report", s!"line meets report:{bareName r}:{bareName n} {bareName n}"]
  -- The language is mature by one criterion: what the records that stand say of it, and those that stand no more do not.
  let lines := records.filter fun (n, says) => !gone.contains n && says.contains ".criterion" && says.contains ".stipulates" && says.contains "must"
  unless lines.isEmpty do
    told := told ++ #["thing criterion criterion", "line graduates_by language criterion"]
    for (n, _) in lines do told := told ++ #[s!"thing stipulated:{bareName n} report", s!"line stipulates criterion stipulated:{bareName n}"]
  against "facts" "agenda" (told ++ illustrated (← examples))

/-- What of the domains of a library is seen from their names, their places and the words they use. A domain presumes a processor if it is `cpu` or
`assembly`, or draws on one that does, over however many steps; that of a kernel has the name of the directory it stands in, in `os` or below. -/
def dependences (library : System.FilePath) : IO (Array String) := do
  let shelves' ← librariesIn library
  let mut told := #["thing processor processor"]
  let mut all : Array (String × List Line) := #[]
  for l in shelves' do
    let name := l.fileName.getD ""
    told := told.push s!"thing directory:{name} directory"
    for d in ← suppliedBy l do
      let n := d.fileName.getD ""
      if all.any (·.1 == n) then return #[s!"[FAIL] domain:{n} / code:already_named"]
      all := all.push (n, (parseSources ((← filesBelow d).filter (·.1.extension == some "cscl"))).1)
      told := told.push s!"thing {n} domain"
      if n == name then
        told := told.push s!"line displays directory:{name} {n}"
        if l.components.contains "os" then told := told ++ #[s!"thing kernel:{n} kernel", s!"line portrays {n} kernel:{n}"]
  for l in shelves' do for o in shelves' do if l.parent == some o then
    told := told.push s!"line stands_within directory:{l.fileName.getD ""} directory:{o.fileName.getD ""}"
  let of (w : String) : String := (w.splitOn ".").headD ""
  let others (n : String) (l : Line) : List String := (l.words.map of).eraseDups.filter fun o => o != n && all.any (·.1 == o)
  let drawn : Std.HashMap String (List String) := .ofList (all.toList.map fun (n, ls) => (n, (ls.flatMap (others n)).eraseDups))
  let headless (n : String) : Bool := !all.any fun (o, _) => n.startsWith s!"{o}_"
  let mut presuming := ["cpu", "assembly"]
  for _ in all do for (n, _) in all do
    if !presuming.contains n && (drawn.getD n []).any presuming.contains then presuming := n :: presuming
  for (n, ls) in all do
    -- What a law speaks of by a word that is defined in the same domain, it speaks of as well.
    let mut meant : Std.HashMap String (List String) := {}
    for l in ls do if l.what != .claimed then
      meant := meant.insert l.name ((l.words ++ l.words.flatMap fun w => meant.getD w []).eraseDups)
    for o in drawn.getD n [] do told := told.push s!"line draws_on {n} {o}"
    for (o, _) in all do if n.startsWith s!"{o}_" then told := told.push s!"line headed_by {n} {o}"
    if presuming.contains n then told := told.push s!"line presumes {n} processor"
    if ls.any fun l => l.what != .claimed && l.name == s!"{n}.byte" then told := told ++ #[s!"thing byte:{n} byte", s!"line encloses {n} byte:{n}"]
    for l in ls do if l.what == .claimed then
      told := told ++ #[s!"thing law:{l.name} law", s!"line governs law:{l.name} {n}"]
      let on := (((l.words ++ l.words.flatMap fun w => meant.getD w []).map of).eraseDups).filter fun o => all.any (·.1 == o)
      if on.any fun o => presuming.contains o && (o != n || headless n) then told := told.push s!"line shifts processor law:{l.name}"
      for o in on do if told.contains s!"thing kernel:{o} kernel" then
        told := told.push s!"line sways kernel:{o} law:{l.name}"
  against "facts" "dependence" told

/-! ## What is seen of what is aimed at

Most of these norms are not met. What is laid down is what is there: of what they ask besides, a line is laid down only where it is found. -/

/-- The words a line has right behind a morphism, `f(_, x)` or `f(_, 3)`. -/
def behind (f : String) : List String → List String
  | a :: "(" :: "_" :: "," :: x :: rest => if a == f then x :: behind f rest else behind f ("(" :: "_" :: "," :: x :: rest)
  | _ :: rest => behind f rest
  | [] => []

/-- The morphisms that are declared, each with the two things it goes between. -/
def declaredEnds (lines : List Line) : List (String × String × String) :=
  lines.filterMap fun x => match x.says with
    | ["morphism", "(", a, ",", b, ")"] => some (x.name, a, b)
    | _ => none

/-- Is there a number that a morphism leads to, as in `f(_, 3)`? -/
def numbered : List String → Bool
  | "," :: x :: ")" :: rest => (!x.isEmpty && x.all Char.isDigit) || numbered (")" :: rest)
  | _ :: rest => numbered rest
  | [] => false

/-- Which morphisms a statement has meet at one thing, `f(_, x { g(y, _) })`: those of `among`, each with the thing it leads to, by twos. -/
def meetings (among : List (String × String)) (says : List String) : List (String × String) := Id.run do
  let mut found := []
  -- Of every brace that is open: the morphism that leads to what it is of.
  let mut open' : List (Option String) := []
  let mut last : Option String := none
  let mut inside := false
  for w in says do
    if w == "[" then inside := true
    else if w == "]" then inside := false
    else if inside then continue
    else if w == "{" then open' := last :: open'; last := none
    else if w == "}" then open' := open'.drop 1; last := none
    else if (among.lookup w).isSome then
      if let some (some f) := open'.head? then found := (f, w) :: found
      last := some w
    -- What a morphism leads to stands between it and the brace.
    else if let some f := last then if nameChar w.front && w != "_" && among.lookup f != some w then last := none
  return found

/-- The morphisms that tell of places by their numbers: those that lead to a thing of another domain and that laws let meet there, when morphisms of
more than one of these domains are among them. -/
def placing (own : List String) (lines : List Line) : List String := Id.run do
  let of (w : String) := (w.splitOn ".").headD ""
  let among := (declaredEnds lines).filterMap fun (f, _, b) => if own.contains (of f) && !own.contains (of b) then some (f, b) else none
  let pairs := lines.flatMap fun x => meetings among x.says
  let mut groups : List (List String) := []
  for (f, g) in pairs do
    let (with', apart) := groups.partition fun l => l.contains f || l.contains g
    groups := ((f :: g :: with'.flatten).eraseDups) :: apart
  return (groups.filter fun l => own.all fun d => l.any (of · == d)).flatten

/-- How what the libraries tell of machines, of the systems on them and of bits is divided among domains. -/
def architectures (library : System.FilePath) : IO (Array String) := do
  let shelves' ← librariesIn library
  let mut told := #["thing processor processor"]
  let mut all : Array (String × String × List Line) := #[]
  let mut within : List (String × String) := []
  for l in shelves' do
    let name := l.fileName.getD ""
    told := told ++ #[s!"thing library:{name} library", s!"thing directory:{name} directory", s!"line houses directory:{name} library:{name}"]
    for o in shelves' do if l.parent == some o then within := (name, o.fileName.getD "") :: within
    for d in ← suppliedBy l do
      all := all.push (d.fileName.getD "", name, (parseSources ((← filesBelow d).filter (·.1.extension == some "cscl"))).1)
  let names := all.map (·.1)
  let headed (n : String) := names.any fun o => n.startsWith s!"{o}_"
  -- One interpretation of the one and the other, whichever is named first.
  let between (a b : String) := names.contains s!"{a}_{b}" || names.contains s!"{b}_{a}"
  for (n, _, _) in all do told := told.push s!"thing {n} domain"
  told := told.push "thing abstraction abstraction"
  let machines := ["cpu", "assembly"].filter names.contains
  let mut registers : List String := []
  let lines := all.toList.flatMap (·.2.2)
  let named := if machines.length < 2 then [] else placing machines lines
  -- What a machine is told to do is what an interpretation of two domains of it says to do something in the other.
  let across := (declaredEnds lines).filter fun (f, a, b) => let of (w : String) := (w.splitOn ".").headD ""
    machines.contains (of a) && machines.contains (of b) && of a != of b && !machines.contains (of f)
  let told' := lines.filterMap fun x => if x.what != .claimed then none else match x.says with
    | n :: "[" :: "all" :: "]" :: ":" :: g :: "{" :: f :: "(" :: _ => if n != g && across.any (fun (m, a, _) => m == f && a == g) then some n else none
    | _ => none
  let outward := (declaredEnds lines).filter fun (f, a, b) => across.any (·.2.1 == a) && !named.contains f && (b.splitOn ".").headD "" != (a.splitOn ".").headD ""
  for (n, l, ls) in all do
    if !headed n then told := told.push s!"line defines library:{l} {n}"
    if n == l then told := told.push s!"line titled_from directory:{l} {n}"
    if within.any (·.2 == l) && !headed n then told := told.push s!"line conceptualizes {n} abstraction"
    for (o, _, _) in all do if n.startsWith s!"{o}_" then told := told.push s!"line headed_by {n} {o}"
    if machines.contains n then told := told ++ #[s!"line presumes {n} processor", s!"line inhabits processor {n}"]
    if within.contains (n, "os") then
      told := told.push s!"thing kernel:{n} kernel"
      if between n "file" || between n "bits" then told := told ++ #[s!"thing byte:{n} byte", s!"line relays kernel:{n} byte:{n}"]
    told := told ++ #[s!"thing source:{n} source", s!"line stands_in source:{n} {n}"]
    for x in ls do
      let others := (x.words.map fun w => (w.splitOn ".").headD "").eraseDups.filter fun o => o != n && names.contains o
      unless others.isEmpty do told := told ++ #[s!"thing interpretation:{x.name} interpretation", s!"line found_in interpretation:{x.name} source:{n}"]
      for f in named do for v in behind f x.says do
        if !v.isEmpty && v.all Char.isDigit && !registers.contains v then registers := v :: registers
  for r in registers do told := told.push s!"thing register:{r} register"
  -- A register that is told by its bits is told by what the domain of the bits has.
  for (n, _, ls) in all do for x in ls do
    if x.what == .claimed && x.words.any fun w => named.contains w then
      if let some r := registers.head? then told := told ++ #[s!"thing law:{x.name} law", s!"line governs law:{x.name} {n}", s!"line guards law:{x.name} register:{r}"]
    if n == "bits" && x.what == .defined && x.says.head? == some s!"{n}.{n}" then
      told := told.push s!"thing {x.name} bit_string"
      if between "bits" "number" then told := told ++ #[s!"thing integer:{x.name} integer", s!"line signifies {x.name} integer:{x.name}"]
      if between "bits" "file" then told := told ++ #[s!"thing of:{x.name} byte", s!"line split_into {x.name} of:{x.name}"]
    -- One that no interpretation speaks of yet is a command as well, when it is defined by the bytes it has.
    let spelled := match x.says with | g :: "{" :: f :: "(" :: _ => numbered x.says && outward.any (fun (m, a, _) => m == f && a == g) | _ => false
    if told'.contains x.name || (x.what == .defined && spelled) then
      told := told.push s!"thing {x.name} command"
  -- In which order the bytes of a value stand is told where a machine meets them.
  if between "file" "cpu" then told := told ++ #["thing order law", "thing ordering interpretation", "line connects order ordering", "line shifts processor order"]
  for (l, o) in within do told := told.push s!"line stands_within directory:{l} directory:{o}"
  against "facts" "architecture" told

/-- Laws in groups of which no two speak of a relation both: each group with its relations. -/
def linkedLaws (laws : Array (String × List String)) : List (List String × List String) :=
  laws.foldl (init := []) fun groups (n, on) =>
    let (with', apart) := groups.partition fun (_, rs) => rs.any on.contains
    (n :: with'.flatMap (·.1), (on ++ with'.flatMap (·.2)).eraseDups) :: apart

/-- Where a domain could be divided further. Laws of which none speaks of a relation another speaks of say nothing of one another: to set them apart loses
nothing. Which domains cannot be divided so is seen as well; that something is lost by dividing them otherwise is not looked for here. -/
def partitions (library : System.FilePath) : IO (Array String) := do
  let (lines, bad) ← writtenLaws library
  unless bad.isEmpty do return bad
  let mut of : Array (String × Array (String × List String)) := #[]
  for l in lines do
    let .ok (.arr #[.str n, _, _, _, .arr ms]) := Lean.Json.parse l | return #[s!"[FAIL] code:no_law / of:{l}"]
    let name := n.splitOn "."
    let d := name.dropLast.getLastD ""
    let law := (s!"{d}.{name.getLastD ""}", ms.toList.filterMap fun | .arr #[.str m, _, .str x, _, _] => if x.isEmpty then none else some m | _ => none)
    of := match of.findIdx? (·.1 == d) with
      | some i => of.modify i fun (d, ls) => (d, ls.push law)
      | none => of.push (d, #[law])
  let mut told := #[]
  for (d, laws) in of do
    let whole := laws[0]!.1
    told := told ++ #[s!"thing {d} domain", s!"thing law:{whole} law", s!"line governs law:{whole} {d}"]
    let groups := linkedLaws laws
    if groups.length < 2 then continue
    told := told ++ #[s!"thing partition:{d} partition", s!"line divides partition:{d} {d}"]
    for (ls, _) in groups do
      let one := ls.getLastD ""
      told := told ++ #[s!"thing part:{one} domain", s!"line leaves partition:{d} part:{one}", s!"thing own:{one} law", s!"line governs own:{one} part:{one}"]
  against "facts" "partition" told

/-- What stands between quotes in a part of the backend, outside its comments. A quote that is a character of its own, or is escaped, is none. -/
def literalsIn (text : String) : List String := Id.run do
  let mut found : List String := []
  let mut quoted : Option (List Char) := none
  let mut rest := text.toList
  repeat
    match quoted, rest with
    | _, [] => break
    | none, '\'' :: '"' :: '\'' :: more => rest := more
    -- Within a part that is put in between quotes, one that is escaped stands outside of them by this count.
    | none, '\\' :: _ :: more => rest := more
    | none, '-' :: '-' :: more => rest := more.dropWhile (· != '\n')
    | none, '/' :: '-' :: more =>
      let mut left := more
      while !left.isEmpty && !['-', '/'].isPrefixOf left do left := left.drop 1
      rest := left.drop 2
    | none, '"' :: more => quoted := some []; rest := more
    | none, _ :: more => rest := more
    | some cs, '\\' :: _ :: more => quoted := some (' ' :: cs); rest := more
    | some cs, '"' :: more => found := .ofList cs.reverse :: found; quoted := none; rest := more
    | some cs, c :: more => quoted := some (c :: cs); rest := more
  return found

/-- Of the relations of these lines, those of which a law can refuse that they hold between two things: it asks something of what stands in them, or tells how many there may be at most. One of which a law tells no more than that there is
such a thing is refused nowhere, however it is used. What is told of the genus is told of the species. -/
def refusable (lines : List Line) : List String × List String := Id.run do
  let genera := lines.filterMap fun x => match x.says with
    | g :: "(" :: _ :: "," :: _ => if x.says.contains ":" then none else some (x.name, g)
    | _ => none
  let genus : Std.HashMap String String := .ofList genera
  let forms : Std.HashMap String (List String) := .ofList <| lines.filterMap fun x => if x.what == .defined && !genus.contains x.name then some (x.name, x.says) else none
  let mut seen : Std.HashSet String := {}
  let rec within : Nat → Bool → List String → Std.HashSet String → Std.HashSet String
    | 0, _, _, seen => seen
    | fuel + 1, asked, says, seen => Id.run do
      let mut seen := seen
      let mut open' := [asked]
      let mut rest := says
      repeat
        let w :: more := rest | break
        rest := more
        let now := open'.headD asked
        if w == "(" then open' := now :: open'
        else if w == ")" then open' := open'.drop 1
        else if genus.contains w then
          let count := if more.head? == some "[" then (more.drop 1).takeWhile (· != "]") else []
          let after := if more.head? == some "[" then ((more.dropWhile (· != "]")).drop 1) else more
          let most := !count.isEmpty && !(count.length == 3 && count.getLast? == some ".")
          if now || most then seen := seen.insert w
          if after.head? == some "(" then
            open' := (now || most) :: open'
            rest := after.drop 1
        else if let some form := forms[w]? then seen := within fuel now form seen
      return seen
  for x in lines do if x.what == .claimed && !x.says.contains "must" then
    let (about, says) := x.says.span (· != ":")
    seen := within 8 false says (within 8 true about seen)
  let rec told : Nat → String → Bool
    | 0, _ => false
    | fuel + 1, r => seen.contains r || (genus[r]?).any fun g => genus.contains g && told fuel g
  return (genera.map (·.1), (genera.map (·.1)).filter (told 8))

/-- The words that have a meaning before any source is read, the directories that show a genus, and the examples. -/
def terminologies (library : System.FilePath) (lines : Array String) : IO (Array String) := do
  let names := (← (← librariesIn library).flatMapM suppliedBy).map (·.fileName.getD "")
  let mut told := #["thing dictionary terminology.dictionary"]
  let ties := (← IO.FS.readFile ("dict" / "lean.cscl")).splitOn "\n"
  let tied := ties.filterMap fun l => match l.splitOn " " with | ["tie", w, "to", _] => some w | _ => none
  unless tied.all reservedWords.contains && reservedWords.all tied.contains do
    return #[s!"[FAIL] file:dict/lean.cscl / code:reserved_elsewhere / tied:{tied} / reserved:{reservedWords}"]
  for l in ties do match l.splitOn " " with
    | ["tie", w, "to", c] =>
      told := told ++ #[s!"thing word:{w} canon.word", s!"line reserved_by word:{w} dictionary", s!"thing concept:{c} canon.concept", s!"line canon.names word:{w} concept:{c}"]
      if names.contains w then told := told ++ #[s!"thing domain:{w} canon.domain", s!"line labelled_with word:{w} domain:{w}"]
    | _ => pure ()
  -- The words the compiler singles out: those that are tied, and those of the library that stand by name in its parts. The part that puts the tests together changes the library by name, and is none of it.
  told := told.push "thing compiler terminology.compiler"
  let mut singled : List String := tied
  let mut alone : List String := []
  let declared := (← (← librariesIn library).flatMapM suppliedBy).flatMapM fun d => return (parseSources ((← filesBelow d).filter (·.1.extension == some "cscl"))).1.toArray.map (·.name)
  let declared : Std.HashSet String := .ofArray (← declared)
  let bare : Std.HashSet String := .ofList (declared.toList.map fun n => (n.splitOn ".").getLastD n)
  for (f, text) in ← filesBelow "backend" ["lean"] do unless f.fileName == some "Rehearser.lean" do
    for quoted in literalsIn text do
      for w in (quoted.split fun c => !(nameChar c || c == '.')).toList.map (·.toString) do if declared.contains w then singled := w :: singled
      -- A word can stand there without its domain: it is one where something is said with it, `f(_`, `x(a {` with a brace that is escaped.
      if (quoted.splitOn "(_").length > 1 then for mark in ["(_", "  "] do for before in (quoted.splitOn mark).dropLast do
        let w := String.ofList (before.toList.reverse.takeWhile nameChar).reverse
        unless before.endsWith s!".{w}" do if bare.contains w then alone := w :: alone
  -- A word that is set down beside the compiler and not within a statement has its meaning from what the compiler does with it: to have moved it there does not tell it.
  for (_, text) in ← filesBelow templateAt ["txt"] do for l in text.splitOn "\n" do unless (l.splitOn "(").length > 1 do
    let words := (l.split fun c => !(nameChar c || c == '.')).toList.map (·.toString)
    singled := words.filter declared.contains ++ singled
    if let _ :: set@(_ :: _) := l.splitOn " = " then
      alone := (((" = ".intercalate set).splitOn " ").filter bare.contains) ++ alone
  singled := alone.filter (fun w => !singled.any fun n => n.endsWith s!".{w}") ++ singled
  -- The words of one's own domains are words as well, each of its domain. One is singled out where it is asked for by its name, or where facts are laid
  -- down in it: these are held against the domain that is told after them. Where none is told it is the one domain that has all the words asked for there.
  let owned := (parseSources (← filesBelow (".." / "domain") ["cscl"])).1.map (·.name)
  let ownNames : Std.HashSet String := .ofList owned
  let ofDomain (d w : String) := if w.contains '.' then w else s!"{d}.{w}"
  let ownDomains := (owned.map fun n => (n.splitOn ".").headD "").eraseDups
  for (f, text) in ← filesBelow "backend" ["lean"] do unless f.fileName == some "Rehearser.lean" do
    let after (mark : String) := ((text.splitOn (mark ++ " \"")).drop 1).map fun r => (r.takeWhile nameChar).toString
    for w in after "wayTo" do singled := s!"{layoutAt.fileName.getD ""}.{w}" :: singled
    let asked := (after "word" ++ after "wayOf").eraseDups
    unless asked.isEmpty do match ownDomains.filter fun d => asked.all fun w => ownNames.contains s!"{d}.{w}" with
      | [d] => singled := asked.map (s!"{d}.{·}") ++ singled
      | ds => return #[s!"[FAIL] file:{f} / code:no_one_domain / has:{asked} / found:{ds}"]
    let mut laid : List String := []
    let parts := text.splitOn "against \""
    for (part, i) in parts.zipIdx do
      for l in literalsIn (if i == 0 then part else "\"" ++ part) do
        match l.splitOn " " with
        | "thing" :: rest@(_ :: _ :: _) => laid := rest.getLastD "" :: laid
        | "line" :: w :: _ :: _ | ["unseen", w] => laid := w :: laid
        | _ => pure ()
      if let some next := parts[i + 1]? then if let _ :: " " :: d :: _ := next.splitOn "\"" then
        for w in laid.eraseDups do
          unless ownNames.contains (ofDomain d w) do return #[s!"[FAIL] file:{f} / code:no_word / of:{d} / wanted:{w}"]
        singled := d :: laid.eraseDups.map (ofDomain d) ++ singled
        laid := []
    unless laid.isEmpty do return #[s!"[FAIL] file:{f} / code:held_against_nothing / words:{laid}"]
  let playing := ties.filterMap fun l => match l.splitOn " " with | ["role", _, "by", w] => some w | _ => none
  for w in (playing ++ singled).eraseDups do
    unless tied.contains w do told := told.push s!"thing word:{w} canon.word"
    told := told.push s!"line privileges compiler word:{w}"
    if tied.contains w || playing.contains w then told := told.push s!"line explicates dictionary word:{w}"
  for l in ties do if let ["kind", k, "of", ws] := (l.splitOn " ").take 3 ++ [" ".intercalate ((l.splitOn " ").drop 3)] then
    unless told.contains s!"thing kind:{k} terminology.kind" do told := told.push s!"thing kind:{k} terminology.kind"
    for w in ws.splitOn ", " do told := told.push s!"line assigned_to word:{w} kind:{k}"
  told := told.push "thing standard terminology.standard"
  for d in ← (← librariesFrom (library / "standard")).flatMapM suppliedBy do
    let n := d.fileName.getD ""
    unless tied.contains n do told := told.push s!"thing domain:{n} canon.domain"
    told := told.push s!"line bundles standard domain:{n}"
  let words ← against "facts" "canon_terminology" told
  -- The dictionaries that give a word its meaning to the compiler, and not only how it is written in a language: those that tie one.
  told := #["thing compiler compiler", "thing standard standard"]
  for (f, text) in ← filesBelow "dict" ["cscl"] do if (text.splitOn "\n").any (·.startsWith "tie ") then
    let n := f.fileName.getD ""
    told := told.push s!"thing dictionary:{n} dictionary"
    if (← filesBelow "backend" ["lean"]).any fun (_, text) => (text.splitOn n).length > 1 then told := told.push s!"line consults compiler dictionary:{n}"
  for l in ties do if let "kind" :: k :: "of" :: _ := l.splitOn " " then told := told ++ #[s!"thing kind:{k} kind", s!"line sorts dictionary:lean.cscl kind:{k}"]
  -- What the dictionary gives a meaning to by itself needs no law for it.
  let sources ← (← (← librariesIn library).flatMapM suppliedBy).flatMapM fun d => return (parseSources ((← filesBelow d).filter (·.1.extension == some "cscl"))).1.toArray
  let (relations, refused) := refusable (sources.toList.filter fun x => !(x.says.head?.any fun w => w != "object" && w != "morphism" && tied.contains w))
  for r in relations do told := told.push s!"thing relation:{r} relation"
  for r in refused do told := told ++ #[s!"thing refusal:{r} law", s!"line refuses refusal:{r} relation:{r}"]
  for (n, way) in ← layoutWays do if !way.isEmpty && ((← (System.FilePath.mk ".." / way).isDir) || (← ("cases" / way : System.FilePath).isDir)) then
    told := told ++ #[s!"thing genus:{n} genus", s!"thing directory:{n} directory", s!"line displays directory:{n} genus:{n}"]
  let programs := ("cases" / "input" / "integration" / "program" : System.FilePath)
  for d in (← programs.readDir).qsort (·.fileName < ·.fileName) do if ← d.path.isDir then
    told := told ++ #[s!"thing example:{d.fileName} example", s!"thing shelter:{d.fileName} directory", s!"line shelters shelter:{d.fileName} example:{d.fileName}"]
  -- Those that are put together by a tool stand in no directory of the cases.
  for part in ((← IO.FS.readFile ("backend" / "Text" / "Exchange" / "Order" / "Rehearser.lean")).splitOn "doublingTest place \"").drop 1 do
    let it := (part.splitOn "\"").headD ""
    told := told.push s!"thing example:{it} example"
  -- The objects a domain has are told apart by what holds of them, where it was read: what can be carried onto another is one that resembles it.
  for l in ← librariesIn library do for d in ← suppliedBy l do
    let n := d.fileName.getD ""
    unless lines.any fun x => (x.splitOn s!" library:{l.fileName.getD ""} / domain:{n} / ").length > 1 do continue
    for x in (parseSources ((← filesBelow d).filter (·.1.extension == some "cscl"))).1 do if x.says == ["object"] then
      told := told.push s!"thing notion:{x.name} notion"
      if l.toString.startsWith (library / "standard").toString then told := told.push s!"line gathers standard notion:{x.name}"
  for l in lines do if let _ :: rest :: _ := l.splitOn "code:automorphism / moves:[" then
    for m in ((rest.splitOn "]").headD "").splitOn ", " do if let [x, y] := m.splitOn "->" then
      if told.contains s!"thing notion:{x} notion" && told.contains s!"thing notion:{y} notion" then told := told.push s!"line resembles notion:{x} notion:{y}"
  return words ++ (← against "facts" "terminology" told)

/-- The morphisms of a library that are declared beside what must be so and told of nowhere else: they are there for the proof alone.
Where one morphism of the source is told of elsewhere, the source is not for the proof alone, and none of its morphisms is such. -/
def aidsOf (library : System.FilePath) : IO (List String) := do
  let mut all : Array (System.FilePath × List String × String) := #[]
  for l in ← librariesIn library do for d in ← suppliedBy l do for (f, _) in ← filesBelow d do if f.extension == some "cscl" then
    let text ← IO.FS.readFile f
    all := all.push (f, wordsIn text, text)
  let mut aids := []
  for (f, _, text) in all do if (text.splitOn "= must(").length > 1 then
    let declared := (text.splitOn "\n").flatMap fun l => match l.splitOn "= morphism(" with
      | [names, _] => (names.splitOn ",").map (·.trimAscii.toString)
      | _ => []
    let within := (f.parent.bind (·.fileName)).getD ""
    let alone (n : String) := all.all fun (g, words, _) => g == f || !(words.contains s!"{within}.{n}" || (g.parent == f.parent && words.contains n))
    if declared.all alone then aids := declared.map (s!"{within}.{·}") ++ aids
  return aids

/-- Of a library, the morphisms that are told to lead to an input and those told to lead to a result: by a law of an interpretation, that of what each leads to there is a variable which the same event
takes, or yields; and, with each law, those of which it tells of its subject where they go: to what is told by the subject itself, or to a number. -/
def rolesIn (library : System.FilePath) : IO (List String × List String × List (String × String)) := do
  let mut played : List (String × String) := []
  let mut told := []
  -- By which relations it is told is said by the dictionary.
  let roles := (← IO.FS.readFile ("dict" / "lean.cscl")).splitOn "\n" |>.filterMap fun l => match l.splitOn " " with
    | ["role", r, "by", w] => some (w, r)
    | _ => none
  let mut lines : List Line := []
  for l in ← librariesIn library do for d in ← suppliedBy l do
    lines := lines ++ (parseSources ((← filesBelow d).filter (·.1.extension == some "cscl"))).1
  let species := lines.filterMap fun x => x.says.head?.bind fun g => (roles.lookup g).map (x.name, ·)
  for x in lines do
    let (about, says) := x.says.span (· != ":")
    if let [a, "{", r, "(", "_", ",", v, ")", "}", "[", "all", "]"] := about then
      if let ":" :: a' :: "{" :: g :: "(" :: "_" :: "," :: _ :: "{" :: _ :: rest := says then
        if a == a' && rest == ["(", "_", ",", v, "{", r, "(", s!"_{a}", ",", "_", ")", "}", ")", "}", ")", "}"] then
          if let some role := species.lookup g then played := (role, r) :: played
    if x.what == .claimed && !x.says.contains "must" then
      -- Of what stands after the colon, how deep each part is, which morphism is open at the first depth, and what stands within it.
      let mut depth := 0
      let mut last := ""
      let mut opened := ""
      for w in (x.says.dropWhile (· != ":")).drop 1 do
        if w == "{" || w == "(" then
          if depth == 1 && w == "(" then opened := last
          depth := depth + 1
        else if w == "}" || w == ")" then
          depth := depth - 1
          if depth == 1 then opened := ""
        else if opened != "" && ((w.startsWith "_" && w != "_") || w.all Char.isDigit) then told := (x.name, opened) :: told
        if depth == 1 && w.contains '.' then last := w
  let of (role : String) := (played.reverse.filter (·.1 == role)).map (·.2)
  return (of "input", of "result", told.reverse.eraseDups)

/-- The sentences that are spoken of in a statement, each what stands in the parentheses of `saying`, and the statement without them. -/
def spokenIn (saying : String) (says : List String) : List String × List (List String) := Id.run do
  let mut (own, told) := (([] : List String), ([] : List (List String)))
  let mut within : List String := []
  let mut depth := 0
  let mut last := ""
  for w in says do
    if depth == 0 then
      own := w :: own
      if w == "(" && last == saying then depth := 1
    else
      depth := if w == "(" then depth + 1 else if w == ")" then depth - 1 else depth
      if depth == 0 then
        told := within.reverse :: told
        within := []
        own := w :: own
      else within := w :: within
    last := w
  return (own.reverse, told.reverse)

/-- The words of the whole repository as facts for the canon, and, for each norm of it, the files that were looked at for it. What is told of records is
held against the canon where the memory is reconciled: the files of it are those of the norms that speak of what stands there. The forms are those of
one language. -/
def canonical : IO (Array String × List (String × List System.FilePath)) := do
  let lastPart (n : String) := (n.splitOn ".").getLastD n
  let mut files : List System.FilePath := []
  let mut lines : Array (String × Line) := #[]
  let mut forms : Array (String × String) := #[]
  for root in ["library", "domain", "memory"] do
    for (f, text) in ← filesBelow (".." / root) do
      let dir := (f.parent.bind (·.fileName)).getD ""
      -- The records of all proposals are read as one domain, which goes on from the canon.
      let own := if root == "memory" then root else dir
      let isLexicon := f.extension == some "lexicon" || (f.fileName.getD "").startsWith "words."
      if !isLexicon then
        files := f :: files
        lines := lines ++ (toldIn own text).toArray.map (own, ·)
      else if ["en.lexicon", "words.en.cscl"].contains (f.fileName.getD "") then
        files := f :: files
        for l in text.splitOn "\n" do match l.splitOn "\"" with
          | before :: quoted :: after => if let [kind, n] := (before.splitOn " ").filter (!·.isEmpty) then
              let rest := if kind == "verb" then " ".intercalate after else ""
              forms := forms.push (s!"{own}.{n}", s!"{kind}:{quoted}{rest}".replace " " "_")
          | _ => pure ()
  let formed : Std.HashSet String := .ofArray (forms.map (·.1))
  -- What is said and has no form of its own in the language is called by its name.
  for (_, l) in lines do unless l.what == .declared || formed.contains l.name do forms := forms.push (l.name, s!"name:{lastPart l.name}")
  let known : Std.HashSet String := .ofArray (lines.map (·.2.name) ++ forms.map (·.1))
  let canon := canonAt.fileName.getD ""
  -- What a word speaks of it is enough to take as one: a sentence of its own, which its words are counted for.
  let uses : Std.HashMap String (List String) := lines.foldl (init := {}) fun m (own, l) =>
    let (plain, spoken) := spokenIn s!"{own}.saying" l.says
    let on (says : List String) := ({ l with says } : Line).words.filterMap (fun w => if known.contains w then some w else
      let of := s!"{canon}.{lastPart w}"
      if own == "memory" && known.contains of then some of else none) |>.eraseDups |>.filter (· != l.name)
    let m := spoken.zipIdx.foldl (init := m) fun m (x, i) => m.insert s!"{l.name}:{i}" (on x)
    m.insert l.name ((m.getD l.name [] ++ on plain).eraseDups ++ (List.range spoken.length).map fun i => s!"{l.name}:{i}")
  let sentences := (uses.toList.map (·.1)).filter (!known.contains ·)
  forms := forms ++ (sentences.map fun n => (n, s!"sentence:{n}")).toArray
  let known := known.insertMany sentences
  let mut told := #["unseen names"]
  for w in known.toArray.qsort (· < ·) do told := told.push s!"thing word:{w} word"
  for f in (forms.toList.map (·.2)).eraseDups do told := told.push s!"thing form:{f} form"
  for (w, f) in forms do told := told.push s!"line having word:{w} form:{f}"
  for w in known.toArray.qsort (· < ·) do
    let on := uses.getD w []
    for v in on do told := told.push s!"line uses word:{w} word:{v}"
    let mut reached : Std.HashSet String := {}
    let mut open' := on
    repeat
      let v :: rest := open' | break
      open' := rest
      unless reached.contains v do
        reached := reached.insert v
        open' := uses.getD v [] ++ open'
    for v in reached.toArray.qsort (· < ·) do if v != w && !v.contains ':' then told := told.push s!"line reaches word:{w} word:{v}"
  -- Which norm speaks of what: a word that is defined speaks of what it is a species of.
  let own := (lines.toList.filter (·.1 == canon)).map (·.2)
  let rec base : Nat → String → String
    | 0, w => w
    | fuel + 1, w => match own.find? fun l => l.name == w && l.what == .defined with | some l => base fuel (l.says.headD w) | none => w
  let seen := (told.toList.filterMap fun l => match l.splitOn " " with | [_, _, w] => some w | _ => none).eraseDups.map (s!"{canon}.{·}")
  let unseen := told.toList.filterMap fun l => match l.splitOn " " with | [_, w] => some s!"{canon}.{w}" | _ => none
  let logs ← memoryFiles "log.cscl"
  -- A record tells why it is there. What else is laid down there is a kind of thing, and none of them is held against the canon.
  let recorded := ((lines.toList.filter (·.1 == "memory")).filterMap fun (_, l) =>
    if l.says.contains "memory.because" then some (base 8 s!"{canon}.{lastPart (l.says.headD "")}") else none).eraseDups
  let read := own.filterMap fun l => if l.what != .claimed || l.says.head? != some "must" then none else
    let about := base 8 ((l.says.find? (·.startsWith s!"{canon}.")).getD "")
    some (lastPart l.name, if l.words.any unseen.contains then [] else if seen.contains about then files else if recorded.contains about then logs else [])
  return (← against "facts" "canon" told, read)

/-- Each norm of the canon with the files of the repository that are not looked at for it. -/
def bypassed (read : List (String × List System.FilePath)) : IO (Array String) := do
  let there ← IO.Process.output { cmd := "git", args := #["ls-files", "--cached", "--others", "--exclude-standard"], cwd := ".." }
  if there.exitCode != 0 then return #["[FAIL] of:repository / code:no_list"]
  let all ← (there.stdout.splitOn "\n").filterM fun (f : String) => return !f.isEmpty && (← (System.FilePath.mk ".." / f).pathExists)
  let mut told := (all.map fun f => s!"thing file:{f} file").toArray
  for (n, files) in read do
    told := told.push s!"thing norm:{n} norm"
    let files : Std.HashSet String := .ofList (files.map (·.toString))
    for f in all do unless files.contains (System.FilePath.mk ".." / f).toString do told := told.push s!"line bypasses norm:{n} file:{f}"
  return told

/-- The one that checks proofs, what is claimed to be one only, and what is confined by a ceiling. -/
def verifications (library : System.FilePath) (lines bypassing : Array String) : IO (Array String) := do
  if let some l := bypassing.find? failed then return #[l]
  let mut told := #["thing kernel tool", "thing proof proof", "line inspects kernel proof"] ++ bypassing
  let mut relations : List String := []
  let mut settling : Array System.FilePath := #[]
  let aids ← aidsOf library
  for l in ← librariesIn library do for d in ← suppliedBy l do
    if (← (← filesBelow d).filterM fun f => return f.1.extension == some "cscl" && ((← IO.FS.readFile f.1).splitOn "= must(").length > 1).size != 0 then settling := settling.push d
    for x in (parseSources ((← filesBelow d).filter (·.1.extension == some "cscl"))).1 do if x.what == .claimed then
      let rec once : List String → List String
        | r :: "[" :: rest =>
          let inner := "".intercalate (rest.takeWhile (· != "]"))
          if r.contains '.' && ["1", "..1"].contains inner then r :: once rest else once rest
        | _ :: rest => once rest
        | [] => []
      for r in once x.says do unless relations.contains r || aids.contains r do relations := r :: relations
  let (inputs, results, determined) ← rolesIn library
  relations := (inputs ++ results).eraseDups.filter (!relations.contains ·) ++ relations
  for r in relations.reverse do told := told ++ #[s!"thing {r} relation", s!"thing uniqueness:{r} uniqueness", s!"line pledges {r} uniqueness:{r}"]
  -- An input is no result: that it is declared so is what excepts it, as long as no law tells where it goes. Whether it is one is not seen here.
  for r in (inputs ++ results).eraseDups do told := told.push s!"thing event:{r} event"
  for r in inputs.eraseDups do told := told.push s!"line receives event:{r} {r}"
  for r in results.eraseDups do told := told.push s!"line produces event:{r} {r}"
  for r in inputs.eraseDups do if relations.contains r then told := told ++ #[s!"thing input:{r} law", s!"line excepts input:{r} {r}"]
  let determined := determined.filter fun (_, r) => relations.contains r
  for l in (determined.map (·.1)).eraseDups do told := told.push s!"thing law:{l} law"
  for (l, r) in determined do told := told.push s!"line determines law:{l} {r}"
  -- What a domain of a library says must be so is to follow from its laws: each such proof is one that what it is of is told to be one only.
  let settled := (← (← settling.mapM fun d => IO.asTask (load d "en" "settle")).mapM fun t => do IO.ofExcept (← IO.wait t)).flatten.filter fun l => (l.splitOn "] norm:").length > 1
  -- One that others rest on is a step on the way: it is not told by it that there is one only, unless it says of itself that what a morphism leads to agrees.
  let steps := settled.toList.flatMap fun l => (((l.splitOn " / lemmas:[")[1]?.map fun r => ((r.splitOn "]").headD "").splitOn ", ").getD [])
  for l in settled do if l.startsWith "[OK] norm:" then
    let norm := ((l.drop 10).toString.splitOn " / ").headD ""
    if steps.contains norm && (l.splitOn " / by:agreement").length == 1 then continue
    for r in ((((l.splitOn " / of:[")[1]?.getD "").splitOn "]").headD "").splitOn ", " do if relations.contains r then
      told := told ++ #[s!"thing proof:{norm}:{r} proof", s!"line inspects kernel proof:{norm}:{r}", s!"line secures proof:{norm}:{r} uniqueness:{r}", s!"line decides proof:{norm}:{r} {r}"]
  for ((of, _, each), i) in (← ceilings).zipIdx do
    told := told ++ #[s!"thing ceiling:{of}:{i} ceiling", s!"thing quantity:{of}:{i} quantity", s!"line confines ceiling:{of}:{i} quantity:{of}:{i}"]
    if 0 < each then told := told ++ #[s!"thing size:{of}:{i} size", s!"line varies_with quantity:{of}:{i} size:{of}:{i}"]
  -- How much more a program takes that is twice as large is worked out for these, from three sizes of it.
  told := told.push "thing doubling technique"
  for l in ← IO.FS.lines ("cases" / "expectation" / "bound" / "growth.txt") do if let of :: _ :: _ := l.splitOn " " then
    told := told ++ #[s!"thing growth:{of} quantity", s!"thing size:{of} size", s!"line varies_with growth:{of} size:{of}", s!"line estimates doubling growth:{of}"]
  -- Which laws each looks at once more, and in how many ways it could go, is not told by what comes out.
  told := told ++ #["unseen revisits", "unseen pursues"]
  -- What was looked at in one go to write a file: where that is more than a part of it can be, a part was not told by what the others come to.
  for (l, k) in lines.zipIdx do if let some row := (l.splitOn " / bytes_at_once:[")[1]? then
    for (n, i) in (((row.splitOn "]").headD "").splitOn ", ").zipIdx do
      told := told ++ #[s!"thing evaluation:{k}:{i} evaluation", s!"thing conclusion:{k}:{i} conclusion", s!"line relied_by conclusion:{k}:{i} evaluation:{k}:{i}"]
      if ((l.splitOn " / divided_from:")[1]?.bind (·.toNat?)).any (· ≤ n.toNat?.getD 0) then told := told ++ #[s!"thing form:{k}:{i} form", s!"line expands evaluation:{k}:{i} form:{k}:{i}"]
  return settled ++ (← against "facts" "verification" told)

/-- What changes programs by itself. -/
def optimizations : IO (Array String) := do
  let mut told := #[]
  if ← ("backend" / "Text" / "Exchange" / "Order" / "Mutator.lean" : System.FilePath).pathExists then
    told := #["thing mutator tool", "thing backend program", "line mutates mutator backend"]
  against "facts" "optimization" told

/-- What is explained to people. -/
def deliveries (root : System.FilePath := "..") : IO (Array String) := do
  let mut told := #[]
  for f in (← root.readDir).qsort (·.fileName < ·.fileName) do if f.path.extension == some "md" then told := told.push s!"thing {f.fileName} explanation"
  against "facts" "delivery" told

/-- The programs there are, what explains them, and the tools they are made with. -/
def applications (root : System.FilePath := "..") : IO (Array String) := do
  let mut told := #["thing home repository", "thing language language", "line houses_language home language"]
  for d in (← ("cases" / "input" / "integration" / "program" : System.FilePath).readDir).qsort (·.fileName < ·.fileName) do if ← d.path.isDir then
    told := told ++ #[s!"thing program:{d.fileName} program", s!"line resides_in program:{d.fileName} home"]
  for f in (← root.readDir).qsort (·.fileName < ·.fileName) do if f.path.extension == some "md" then told := told.push s!"thing {f.fileName} explanation"
  for t in ["backend", "tool"] do told := told.push s!"thing tool:{t} tool"
  against "facts" "application" told

/-- The plan: which aim each feature comes to, told by its name, and after which it is taken up. That a person agreed to one is told by no fact.
`without`: one that is left out of it. -/
def features (without : Option String := none) : IO (Array String) := do
  let (records, _, open') ← standingAims none
  let aims := open'.map fun (n, _) => bareName n
  let met := records.flatMap fun (_, says) => (namedBy ".meeting" says).map bareName
  let mut told := #["unseen approves"]
  for n in aims do
    told := told.push s!"thing aim:{n} aim"
    if met.contains n then told := told ++ #[s!"thing report:{n} report", s!"line meets report:{n} aim:{n}"]
  let planned := (toldIn "" (← IO.FS.readFile (layoutAt.parent.getD "." / "feature" / "feature.cscl"))).filter fun l => l.what == .defined && l.says.head? == some ".feature" && l.name.endsWith "_feature"
  let planned := planned.filter fun l => without != some l.name
  for l in planned do told := told.push s!"thing {l.name} feature"
  for l in planned do
    let n := ((bareName l.name).dropEnd "_feature".length).toString
    for a in [s!"{n}_told", n] do if aims.contains a then told := told.push s!"line plans {l.name} aim:{a}"
    let rec before : List String → List String
      | ".ensues" :: "(" :: "_" :: "," :: b :: rest => b :: before rest
      | _ :: rest => before rest
      | [] => []
    for b in before l.says do if planned.any (·.name == b) then told := told.push s!"line ensues {l.name} {b}"
  against "facts" "feature" told

/-- All of these. `lines`: what was seen when the domains were read. -/
def surveys (library : System.FilePath) (lines : Option (Array String) := none) : IO (Array String) := do
  let lines ← lines.elim (IO.FS.lines ("cases" / "expectation" / "exact" / "integration.txt")) pure
  let (canon, read) ← canonical
  return canon ++ (← architectures library) ++ (← partitions library) ++ (← terminologies library lines) ++ (← verifications library lines (← bypassed read)) ++ (← optimizations) ++ (← deliveries) ++ (← applications) ++ (← features)

/-! ## What stands in the sources -/

/-- How a statement is put together, seen from its parts: how deep its braces are nested, each sentence that is spoken of by itself, and along which
morphisms it goes twice or more in a row, one right within the other and in the same direction. -/
def putTogether (says : List String) : Nat × List String := Id.run do
  -- What is open: a parenthesis with the morphism before it and the way it is gone, or a brace; with how deep it was before.
  let mut opened : List (Option (String × Bool) × Nat) := []
  let mut depth := 0
  let mut deepest := 0
  let mut last := ""
  let mut row : List String := []
  let mut rest := says
  while !rest.isEmpty do
    let w := rest.headD ""
    rest := rest.drop 1
    if w == "(" then
      let way := rest.headD "" == "_"
      if let some (some (r, v), _) := opened.find? (·.1.isSome) then if !r.isEmpty && r == last && v == way && !row.contains r then row := r :: row
      opened := (some (last, way), depth) :: opened
      if last.endsWith ".saying" then depth := 0; opened := (none, 0) :: opened.drop 1
    else if w == "{" then
      opened := (none, depth) :: opened
      depth := depth + 1
      deepest := max deepest depth
    else if w == ")" || w == "}" then
      depth := (opened.head?.map (·.2)).getD 0
      opened := opened.drop 1
    -- Only what stands right before a parenthesis is what it belongs to.
    last := if w.contains '.' && w.length > 1 && !w.front.isDigit then w else ""
  return (deepest, row)

/-- The signs of the language that stand in a law, by the names they have in the dictionaries. -/
def signsIn (says : List String) : List String := Id.run do
  let mut found := if says.contains "{" then ["differentia"] else []
  if says.contains "must" then found := "must" :: found
  let mut rest := says
  while !rest.isEmpty do
    match rest with
    | "[" :: more =>
      let inner := "".intercalate (more.takeWhile (· != "]"))
      found := (if inner == "all" then ["all"] else if inner == "0" then ["not"] else if inner.startsWith ".." then ["most"]
        else if inner.endsWith ".." then ["least"] else ["least", "most"]) ++ found
      rest := more
    | "(" :: w :: "," :: v :: more =>
      if w.startsWith "_" then found := "along" :: found
      if v.startsWith "_" then found := "against" :: found
      if [w, v].any fun x => !x.isEmpty && x.all Char.isDigit then found := "number" :: found
      rest := v :: more
    | _ :: more => rest := more
    | [] => pure ()
  return found.eraseDups

/-- The morphism that one is told to be a species of, where a line tells no more than that: `follows = sequence.precedes(field, field)`. -/
def Line.genusTaken (l : Line) : Option String := match l.says with
  | g :: "(" :: _ => if g.contains '.' && !l.says.contains "{" && !l.says.contains ":" then some g else none
  | _ => none

/-- Does it take in a word of another domain, or one that a dictionary gives, and say no more? -/
def Line.isTaken (ties : List String) (l : Line) : Bool :=
  l.genusTaken.isSome || l.says.length == 1 && l.says.any fun w => ties.contains ((w.splitOn ".").getLastD "")

/-- What is seen of the sources: how each statement is put together, and in which order they stand. -/
def compositions (root : System.FilePath) : IO (Array String) := do
  let mut files : Array (System.FilePath × String) := #[]
  for d in ["library", "domain", "configuration", "memory"] do
    if ← (root / d).pathExists then files := files ++ ((← filesBelow (root / d)).filter fun (f, _) => f.extension == some "cscl" && !(f.fileName.getD "").startsWith "words.")
  let dictionaries := (← filesBelow "dict").filterMap fun (f, text) =>
    let ties := (text.splitOn "\n").filterMap fun l => match l.splitOn " " with | k :: w :: "to" :: _ => if k == "tie" || k == "mean" then some w else none | _ => none
    if ties.isEmpty then none else some (f.fileName.getD "", ties)
  let given := dictionaries.toList.flatMap (·.2)
  let mut told := dictionaries.map fun (n, _) => s!"thing dictionary:{n} dictionary"
  let mut relations : List String := []
  for k in List.range 12 do told := told.push s!"thing level:{k + 1} level"
  for (f, text) in files do
    let (dir, file) := ((f.parent.bind (·.fileName)).getD "", f.toString.replace " " "_")
    told := told.push s!"thing {file} source"
    let mut own : Option String := none
    for (l, k) in (toldIn dir text).zipIdx do
      let at' := s!"{file}:{k + 1}"
      let (deep, row) := putTogether l.says
      told := told ++ #[s!"thing {at'} line", s!"line stands_in {at'} {file}", s!"thing word:{at'} word"]
      if l.what == .declared || l.isTaken given then
        told := told.push s!"line imports {at'} word:{at'}"
        if let some o := own then told := told.push s!"line follows {at'} {o}"
        if let some r := l.genusTaken then
          unless relations.contains l.name do relations := l.name :: relations; told := told.push s!"thing relation:{l.name} relation"
          unless relations.contains r do relations := r :: relations; told := told.push s!"thing relation:{r} relation"
          told := told.push s!"line narrows relation:{l.name} relation:{r}"
      else own := some at'
      for n in List.range deep do told := told.push s!"line nests word:{at'} level:{n + 1}"
      for r in row do
        unless relations.contains r do relations := r :: relations; told := told.push s!"thing relation:{r} relation"
        told := told.push s!"line repeats word:{at'} relation:{r}"
      if l.what == .claimed then
        told := told.push s!"thing law:{at'} law"
        for (n, ties) in dictionaries do
          if (signsIn l.says).all fun s => (ties.filter (· == s)).length == 1 then told := told.push s!"line interprets dictionary:{n} law:{at'}"
  against "facts" "composition" told

/-! ## What the language is made of -/

/-- What is seen of the backend itself: which part is done in which file, whether one looks at a clock, and whether what is told of the language rests on
an example. -/
def implementations (backend : System.FilePath := "backend") (sources : List System.FilePath := [".." / "library", ".." / "domain"]) : IO (Array String) := do
  let mut told := #["thing clock clock"]
  let clocks := ["mono" ++ "MsNow", "mono" ++ "NanosNow", "Std." ++ "Time", "Instant" ++ "::now", "System" ++ "Time"]
  let files := (← filesBelow backend ["lean"]) ++ (← filesBelow ("tool" / "src") ["rs"])
  for (f, text) in files do
    told := told.push s!"thing {f} module"
    if clocks.any fun w => (text.splitOn w).length > 1 then told := told.push s!"line reads {f} clock"
  for l in toldIn "lean" (← IO.FS.readFile (".." / (← wayTo "description") / "lean" / "parts.cscl")) do if l.what == .defined && l.says.head? == some "lean.part" && l.says.contains "lean.gives" then
    let n := (l.name.splitOn ".").getLastD ""
    told := told.push s!"thing part:{n} part"
    for (f, _) in files do if f.fileName == some s!"{n.capitalize}.lean" && !f.components.contains "Test" then told := told.push s!"line done_by part:{n} {f}"
  let examples := ((← filesBelow ("cases" / "input" / "integration")).filter (·.1.extension == some "cscl")).toList.flatMap fun (f, _) =>
    [f.fileStem.getD "", (f.parent.bind (·.fileName)).getD ""]
  let examples := examples.eraseDups.filter fun e => !["interpretation", "program", ""].contains e
  for e in examples do told := told.push s!"thing example:{e} example"
  for d in sources do for (f, text) in ← filesBelow d do if f.extension == some "cscl" then
    told := told.push s!"thing {f} language"
    let used := ((toldIn "" text).flatMap (·.words)).map fun w => (w.splitOn ".").headD ""
    for e in examples do if used.contains e then told := told.push s!"line bolsters example:{e} {f}"
  against "facts" "implementation" told

/-! ## What came out -/

/-- What stands in a line after a key, and the names in it where it is a row. -/
def fieldOf (l key : String) : Option String := ((l.splitOn s!"{key}:")[1]?).map fun r => (r.splitOn " / ").headD ""
def rowOf (l key : String) : List String :=
  (((fieldOf l key).getD "").replace "[" "" |>.replace "]" "").splitOn ", " |>.filter (!·.isEmpty)

/-- What is seen in what came out of the cases, each group from one of them: the programs that were written with what stands beside them, the runs, and
what the backend refused. -/
def rehearsals (groups : Array (Array String)) : IO (Array String) := do
  let mut told := #["thing compiler compiler", "thing kernel kernel"]
  let mut count := 0
  let has (l w : String) : Bool := (l.splitOn w).length > 1
  for group in groups do
    let loose := group.any (has · "code:may_be_loose")
    let mut program := ""
    let mut supposed : List String := []
    let mut subjects : List (String × String) := []
    let mut read : List String := []
    for l in group do
      count := count + 1
      let it := toString count
      if l.startsWith "[OK] word:" && has l " / bytes:" then
        program := s!"program:{it}"
        supposed := rowOf l "assumptions"
        told := told ++ #[s!"thing {program} program", s!"thing byte:{it} byte", s!"line consists_of {program} byte:{it}"]
        for v in if loose then ["1", "2"] else ["1"] do told := told ++ #[s!"thing value:{it}:{v} value", s!"line worth byte:{it} value:{it}:{v}"]
      else if has l " / certified_laws:" && has l "word:" && !program.isEmpty then
        told := told ++ #[s!"thing proof:{it} proof", s!"line substantiates proof:{it} {program}"]
        unless has l "uncertified:" do told := told.push s!"line ratifies kernel proof:{it}"
        let (all, equated) := ((fieldOf l "certified_laws").bind (·.toNat?) |>.getD 0, (fieldOf l "equated").bind (·.toNat?) |>.getD 0)
        for k in List.range all do
          told := told ++ #[s!"thing law:{it}:{k} law", s!"line distinguishes proof:{it} law:{it}:{k}"]
          if k < equated then told := told.push s!"line equates proof:{it} law:{it}:{k}"
      else if has l "program:" && has l " / allocations_within:" then told := told.push s!"line publishes compiler {program}"
      else if l.startsWith "[INFO] manifest_of:" then
        let manifest := s!"manifest:{program}"
        if has l " / subject:" then
          told := told ++ #[s!"thing {manifest} manifest", s!"line covers {manifest} {program}"]
          subjects := (rowOf l "subject").map (·, program) ++ subjects
        else if has l " / dictionaries:" then
          if (rowOf l "dictionaries").contains "cscl/dict/lean.cscl" then told := told ++ #[s!"thing dictionary:{it} dictionary", s!"line declares {manifest} dictionary:{it}"]
        else if has l " / told_of_runs:" then
          for r in rowOf l "told_of_runs" do told := told ++ #[s!"thing told:{it}:{r} run", s!"line attests {manifest} told:{it}:{r}"]
        else if has l " / assumptions:" then
          read := rowOf l "interpretations_of"
          let there := rowOf l "assumptions"
          for a in supposed do
            told := told.push s!"thing assumption:{it}:{a} assumption"
            if there.contains a then told := told.push s!"line lists {manifest} assumption:{it}:{a}"
      else if l.startsWith "[INFO] untested:" then
        let there := rowOf l "untested_in"
        for i in read do
          told := told.push s!"thing interpretation:{it}:{i} interpretation"
          if there.contains i then told := told.push s!"line reveals compiler interpretation:{it}:{i}"
      else if l.startsWith "[INFO] attestation_of:" then
        told := told.push s!"thing run:{it} run"
        for s in rowOf l "subject" do if let some p := subjects.lookup s then told := told.push s!"line observes run:{it} {p}"
        for e in rowOf l "on" do told := told ++ #[s!"thing environment:{it}:{e} environment", s!"line occurs_in run:{it} environment:{it}:{e}"]
        for e in rowOf l "against" do told := told ++ #[s!"thing expectation:{it}:{e} expectation", s!"line judged_by run:{it} expectation:{it}:{e}"]
      else if has l "code:does_not_follow" || has l "code:no_case" then
        told := told.push s!"thing refusal:{it} refusal"
        if has l "certified_laws:" || has l "proved_by:" then told := told ++ #[s!"thing certificate:{it} certificate", s!"line vouches certificate:{it} refusal:{it}"]
      else if has l "] fault:" && has l " / refused_at:" then
        told := told ++ #[s!"thing proof:{it} proof", s!"thing law:{it} law", s!"line contradicts proof:{it} law:{it}"]
        unless l.startsWith "[OK]" do told := told.push s!"line ratifies kernel proof:{it}"
      else if has l "] command:" && has l " / as_told:" then
        told := told.push s!"thing command:{it} command"
        unless fieldOf l "cases" == fieldOf l "as_told" do told := told ++ #[s!"thing departed:{it} run", s!"line departs_from command:{it} departed:{it}"]
      else if has l "code:clashes" then
        let of := rowOf l "between"
        for d in of do told := told ++ #[s!"thing decision:{it}:{d} decision", s!"line settles compiler decision:{it}:{d}"]
        for d in of do for e in of do if d != e then told := told.push s!"line clashes decision:{it}:{d} decision:{it}:{e}"
      else if has l " / unsettled:" then
        for d in rowOf l "unsettled" do told := told ++ #[s!"thing decision:{it}:{d} decision", s!"line clashes decision:{it}:{d} decision:{it}:{d}"]
  against "facts" "rehearsal" told

/-- Whether what each answer took is confined, seen from what was laid down of it. How many there are is no matter of the backend: only what is not so is told. -/
def costs (files : Array System.FilePath) : IO (Array String) := do
  let ceilings ← ceilings
  let mut told := ceilings.zipIdx.map fun (_, i) => s!"thing ceiling:{i} ceiling"
  let mut seen : Std.HashSet String := {}
  for f in files do for l in ← IO.FS.lines f do
    let (of, found, size) := ((fieldOf l "of:domain").elim ((fieldOf l "of").getD "") (s!"domain:{·}"), (fieldOf l "allocations").bind (·.toNat?), ((fieldOf l "words").bind (·.toNat?)).getD 0)
    let there := ceilings.zipIdx.filter (·.1.1 == of)
    let there := if there.isEmpty && of.startsWith "domain:" then ceilings.zipIdx.filter (·.1.1 == "domain:other") else there
    let within := there.filter fun ((_, base, each), _) => found.any (· ≤ base + each * size)
    let key := s!"{of}:{within.map (·.2)}"
    if seen.contains key then continue
    seen := seen.insert key
    let it := key.replace " " ""
    told := told.push s!"thing evaluation:{it} evaluation"
    for (_, i) in within do told := told.push s!"line confines ceiling:{i} evaluation:{it}"
  return (← against "facts" "rehearsal" told).filter failed

end Cscl
