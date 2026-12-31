import Text.Exchange.Order.Runner

/-! Makes mutants of one definition of the backend: the same source with one computation skipped, or done on less. What Lean refuses is left out. Whether
one still answers the same, and what it takes, is not known here: it is only offered. Each comes from the source itself: there is no store of better
functions, and nothing is put in its place. -/

set_option autoImplicit false

open Lean Elab Parser

namespace Cscl

/-- What is put in the place of a stretch of the source. -/
structure SourceEdit where
  start : String.Pos.Raw
  stop : String.Pos.Raw
  new : String

structure Mutant where
  employs : String
  told : String
  edits : List SourceEdit

def sliceOf (source : String) (start stop : String.Pos.Raw) : String := String.Pos.Raw.extract source start stop

/-- The edits do not overlap: the last is made first, so that the places of the others stay. -/
def edited (source : String) (edits : List SourceEdit) : String :=
  (edits.toArray.qsort (fun x y => y.start < x.start)).foldl (init := source) fun s e =>
    sliceOf s 0 e.start ++ e.new ++ sliceOf s e.stop s.rawEndPos

partial def nodesOf (s : Syntax) : List Syntax := s :: s.getArgs.toList.flatMap nodesOf

/-- `xs.m fun p => body`: where `.m` stands, the pattern and the body. -/
structure Walk where
  method : String
  dot : String.Pos.Raw
  whole : Syntax
  pattern : Syntax
  body : Syntax

def walksIn (source : String) (s : Syntax) : List Walk := (nodesOf s).filterMap fun n => do
  guard (n.isOfKind ``Lean.Parser.Term.app)
  let (some start, some stop) := (n[0].getPos?, n[0].getTailPos?) | none
  let f := sliceOf source start stop
  let method := (f.splitOn ".").getLast!
  guard (method.length + 1 < f.length)
  let given ← n[1].getArgs.findSome? fun a => (nodesOf a).find? (·.isOfKind ``Lean.Parser.Term.fun)
  let basic := given[1]
  guard (basic.isOfKind ``Lean.Parser.Term.basicFun && basic[0].getArgs.size == 1)
  return { method, dot := ⟨stop.byteIdx - method.utf8ByteSize - 1⟩, whole := n, pattern := basic[0][0], body := basic[3] }

def textOf (source : String) (s : Syntax) : Option String := do return sliceOf source (← s.getPos?) (← s.getTailPos?)

/-- What a definition asks of a few things that have names, as `d.isDone k i false`: it may be a reason to leave something out elsewhere as well. -/
def asksIn (source : String) (s : Syntax) : List (String × List String) := (nodesOf s).filterMap fun n => do
  guard (n.isOfKind ``Lean.Parser.Term.app && n[0].isIdent)
  let args := n[1].getArgs
  guard (args.size ≤ 4 && args.all fun a => a.isIdent || a.getArgs.isEmpty || a.isNatLit?.isSome)
  let t ← textOf source n
  guard (!t.contains '\n')
  return (t, (args.toList.filter (·.isIdent)).filterMap (textOf source))

/-- What a mutant uses may ask for a number that stands for a place in a list: then the nearest list that is walked around it is numbered by that name. -/
def numberings (source : String) (outer : List Walk) (names : List String) : List (String × List SourceEdit) :=
  ("", []) :: names.eraseDups.flatMap fun k => (outer.getLast?.toList).filterMap fun v => do
    guard (v.method != "foldl" && v.method != "foldr")
    let (p, q) := (← v.pattern.getPos?, ← v.pattern.getTailPos?)
    guard (textOf source v.pattern != some k)
    return (s!" / numbers:{k}", [⟨v.dot, v.dot, ".zipIdx"⟩, ⟨p, p, "("⟩, ⟨q, q, s!", {k})"⟩])

/-- Skipping: what is filtered is filtered before by what is asked elsewhere in the same file, or is taken from a list that is told there and may be
shorter. Whether nothing is missed so is seen by what comes out. -/
def skippings (source : String) (asks : List (String × List String)) (s : Syntax) : List Mutant :=
  let walks := walksIn source s
  (walks.filter (·.method == "filter")).flatMap fun w => Id.run do
    let (some x, some b, some b') := (textOf source w.pattern, w.body.getPos?, w.body.getTailPos?) | return []
    let some from' := w.whole.getPos? | return []
    let mine := (textOf source w.body).getD ""
    let around := walks.filter fun v => match v.body.getPos?, v.body.getTailPos? with
      | some p, some q => p ≤ w.dot && b' ≤ q && v.dot < w.dot
      | _, _ => false
    asks.flatMap fun (t, given) =>
      let numbered := numberings source around (given.filter (· != x))
      if given.contains x then
        if 1 < (mine.splitOn t).length then [] else ["!", ""].flatMap fun sign => numbered.map fun (told, more) =>
          { employs := "skipping", told := s!"unless {if sign == "" then "not " else ""}{t}{told}", edits := [⟨b, b, s!"{sign}{t} && ("⟩, ⟨b', b', ")"⟩] ++ more }
      -- One that is told of nothing but the number says nothing of the list.
      else ["", ".toList", ".toArray"].flatMap fun as => (numbered.filter fun (told, _) => !given.all fun g => told == s!" / numbers:{g}").map fun (told, more) =>
        { employs := "skipping", told := s!"what is not in {t}{told}", edits := ⟨from', w.dot, s!"({t}){as}"⟩ :: more }

/-- Skipping as well: what is there more than once is sorted once. -/
def sortings (source : String) (s : Syntax) : List Mutant := (nodesOf s).filterMap fun n => do
  guard (n.isOfKind ``Lean.Parser.Term.app)
  let (start, stop) := (← n[0].getPos?, ← n[0].getTailPos?)
  let f := sliceOf source start stop
  guard (f.endsWith ".qsort")
  let all := (f.dropEnd ".qsort".length).toString
  return { employs := "skipping", told := s!"what is there again, before {all} is sorted", edits := [⟨start, stop, s!"(Std.HashSet.ofArray ({all})).toArray.qsort"⟩] }

/-- What Lean knows before each command of a file, and the command. -/
partial def statesOf (ctx : InputContext) (header : ModuleParserState) (start : Command.State) : IO (List (Command.State × Syntax)) := do
  let mut (at', now) := (header, start)
  let mut out := #[]
  repeat
    let scope := now.scopes.head!
    let (cmd, next, _) := parseCommand ctx { env := now.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls } at' {}
    if isTerminalCommand cmd then break
    out := out.push (now, cmd)
    let s ← IO.FS.withIsolatedStreams (do
      let r ← EIO.toIO' ((Command.elabCommandTopLevel cmd).run { fileName := ctx.fileName, fileMap := ctx.fileMap, snap? := none, cancelTk? := none } |>.run now)
      return r)
    now := match s.2 with | .ok (_, s) => s | .error _ => now
    at' := next
  return out.toList

/-- Does Lean take the definition as it is told now, after all that comes before it? -/
def taken (before : Command.State) (text name : String) : IO Bool := do
  let ctx := mkInputContext text name
  let s ← IO.processCommands ctx {} { before with messages := {} }
  return !s.commandState.messages.hasErrors

/-- The mutants of the definition `name` in a file of the backend, and its source with each. -/
def mutantsOf (file : System.FilePath) (name : String) : IO (Array (Mutant × String)) := do
  allowed
  initSearchPath (← findSysroot) [(← IO.appDir) / ".." / "lib" / "lean"]
  let source ← IO.FS.readFile file
  let ctx := mkInputContext source file.toString
  let (header, start, messages) ← parseHeader ctx
  let (env, _) ← processHeader header {} messages ctx (mainModule := `mutant)
  let all ← statesOf ctx start (Command.mkState env {} {})
  let asks := (all.flatMap fun (_, c) => asksIn source c).eraseDups
  let some (before, c) := all.find? fun (_, c) => (nodesOf c).any fun n => n.isOfKind ``Lean.Parser.Command.declId && n[0].getId.toString == name
    | throw <| .userError s!"[FAIL] definition:{name} / code:not_there / file:{file}"
  let (some p, some q) := (c.getPos?, c.getTailPos?) | return #[]
  let within (l : List SourceEdit) : List SourceEdit := l.map fun e => { e with start := ⟨e.start.byteIdx - p.byteIdx⟩, stop := ⟨e.stop.byteIdx - p.byteIdx⟩ }
  let mut out := #[]
  for m in skippings source asks c ++ sortings source c do
    if ← taken before (edited (sliceOf source p q) (within m.edits)) name then out := out.push (m, edited source m.edits)
  return out

/-- Tells them; `out`: a directory in which the source with each is laid down, under its number. -/
def mutate (file : System.FilePath) (name : String) (out : Option System.FilePath) : IO (Array String) := do
  let all ← mutantsOf file name
  if let some d := out then
    IO.FS.createDirAll d
    for ((_, text), i) in all.zipIdx do IO.FS.writeFile (d / s!"{i + 1}.lean") text
  return all.zipIdx.map fun ((m, _), i) => s!"[INFO] mutant:{i + 1} / of:{name} / employs:{m.employs} / skips:{m.told}"

end Cscl
