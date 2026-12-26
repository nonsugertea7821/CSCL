import File
import Category

/-! A notation told by its marks, not by its words, so that it cannot be taken for a natural language.
Each mark has one part to play:
`=` gives a name; `{ }` holds differentiae, all of which hold; `( )` holds what a word is applied to, `_` there is the thing
itself; `[ ]` holds how many; `:` says that what is on its left is what is on its right.
There are no reserved words: `must`, `not`, `all` and the others are tied to words of Lean by the dictionary.
Asking is no part of it: it is a transition, from a question to an answer with its proof. `ask` below holds its place until
the notation of transitions is there. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

declare_syntax_cat shape_con (behavior := both)
declare_syntax_cat shape_dif (behavior := both)
declare_syntax_cat shape_end (behavior := both)
declare_syntax_cat shape_said (behavior := both)
declare_syntax_cat shape_stmt (behavior := both)

syntax shapeRange := "§open_count" (num)? ("§up_to" (num)?)? "§close_count"
syntax shapeAll := atomic("§open_count" ident "§close_count")
syntax ident ("§open_differentia" sepBy1(shape_dif, "§and") "§close_differentia")? : shape_con
/-- How much of the left side is meant has to be written: `[all]` or `[1..]`. -/
syntax (name := shapePlain) shape_con (shapeAll <|> shapeRange)? "§is" shape_con : shape_said
syntax (name := shapeNot) shape_con (shapeAll <|> shapeRange)? "§is" ident "§open_ends" shape_con "§close_ends" : shape_said
syntax (name := shapeMust) ident "§open_ends" shape_said "§close_ends" : shape_said
/-- What a morphism is applied to: the thing itself, a number, a concept, or a sentence, which is spoken of and not claimed. -/
syntax (name := endSelf) "§itself" : shape_end
/-- The nearest thing of that kind spoken of outside. -/
syntax (name := endOuter) "§itself" ident : shape_end
syntax (name := endNum) num : shape_end
syntax (name := endCon) shape_con : shape_end
syntax (name := endSaid) shape_said : shape_end
/-- `f(b)` is short for `f(_, b)`; in `f(b, _)` the thing stands at the other end. -/
syntax (name := shapeDif) ident (shapeRange)? "§open_ends" sepBy1(shape_end, "§and") "§close_ends" : shape_dif

/-- Names for a word that is tied to Lean: `a, b = object`. One name for a word of the source is a definition. -/
syntax (name := shapeNames) (priority := high) sepBy1(ident, "§and") "§names" ident : shape_stmt
/-- What is outside Lean is a category of its own: here some of its morphisms are named, with their ends. -/
syntax (name := shapeMorphism) (priority := high) sepBy1(ident, "§and") "§names" ident "§open_ends" ident "§and" ident "§close_ends" : shape_stmt
syntax (name := shapeClaim) ident "§names" shape_said : shape_stmt
syntax (name := shapeDef) ident "§names" shape_con : shape_stmt

def shapeTokens : Parser.TokenTable :=
  ((signRoles.filter (· != "remark")).map ("§" ++ ·)).foldl (fun t s => t.insert s s) {}

/-- Read what is written with the marks of the dictionary. -/
def readSigned (text path : String) (cat : Name) : CommandElabM (Array (Syntax × Nat)) := do
  let s ← signed text
  try readText s path cat shapeTokens catch e => throwError (← unsigned (← e.toMessageData.toString))

/-- The word that is tied to `lean`. -/
def wordFor (lean : Name) : CommandElabM Name := return (((ties.getState (← getEnv)).find? (·.2 == lean)).map (·.1)).getD lean

/-- The word has to be the one tied to `lean`. -/
def need (i : Syntax) (lean : Name) : CommandElabM Unit := do
  unless (← tied i) == some lean do
    throwErrorAt i m!"[FAIL] code:unknown_word / name:{i.getId} / expected:{← wordFor lean}"

/-- How many: the bounds that are written. -/
def range (stx : Syntax) : CommandElabM (List Quant) := do
  let r := if stx.getNumArgs == 0 then none else some (if stx.getKind == ``shapeRange then stx else stx.getArg 0)
  let some r := r | return [.some]
  let n (s : Syntax) : Option Nat := if s.getNumArgs == 0 then none else (s.getArg 0).isNatLit?
  let lo := n (r.getArg 1)
  let dots := (r.getArg 2).getNumArgs > 0
  let hi := if dots then n ((r.getArg 2).getArg 1) else lo
  for k in lo.toList ++ hi.toList do
    if k > countLimit then throwErrorAt r "[FAIL] code:count_out_of_bounds / count:{k} / limit:{countLimit}"
  let least := match lo with | some n => if n == 0 then [] else [Quant.least n] | none => []
  let most := match hi with | some 0 => [Quant.no] | some n => [Quant.most n] | none => []
  match lo, hi with
  | none, none => throwErrorAt r "[FAIL] code:range_empty"
  | some a, some b =>
    if b < a then throwErrorAt r "[FAIL] code:range_empty"
    else if a == b && a != 0 then return [.just a] else return least ++ most
  | _, _ => if least.isEmpty && most.isEmpty then throwErrorAt r "[FAIL] code:range_says_nothing" else return least ++ most

/-- The objects and morphisms declared. -/
initialize declared : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }

/-- A word and the genera above it. -/
partial def above (b : Book) (n : Name) : List Name := n :: match b.form? n with
  | some (g, _) => above b g
  | none => []

def genus? : Target → Option Name
  | .word n => some n
  | .con g _ => some g
  | _ => none

def root (t : Target) : CommandElabM Name := do
  let some g := genus? t | throwError "[FAIL] code:not_a_concept"
  return (above (entries.getState (← getEnv)) g).getLast!

/-- Sentences spoken of, each with the word that does. -/
initialize spoken : SimplePersistentEnvExtension (Name × Statement) (Array (Name × Statement)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }

/-- Is `w` the word for sentences, or below it? -/
def saysSomething (w : Name) : CommandElabM Bool := do
  let env ← getEnv
  return (above (entries.getState env) w).any fun n => ((env.find? n).bind (·.value?)).any fun v => v.getUsedConstants.contains ``Sentence && (v.isConst || v.eta.isConst)

/-- Is `n` of the genus the link has at this end? -/
def fitsEnd (stx : Syntax) (link want n : Name) : CommandElabM Unit := do
  unless (above (entries.getState (← getEnv)) n).contains want do
    throwErrorAt stx "[FAIL] code:wrong_kind / at:{link.said} / expected:{want.said} / found:{n.said}"

mutual
/-- `out`: what the braces around this one speak of, the nearest first. -/
partial def shapeCon (stx : Syntax) (out : List Name := []) : CommandElabM Target := do
  let g ← known ⟨stx.getArg 0⟩
  if (stx.getArg 1).getNumArgs == 0 then return .word g
  let ds ← ((stx.getArg 1).getArg 1).getSepArgs.toList.mapM (shapeDif' g out)
  return .con g ds.flatten
partial def shapeDif' (g : Name) (out : List Name) (stx : Syntax) : CommandElabM (List Dif) := do
  let r ← known ⟨stx.getArg 0⟩
  let qs ← range (stx.getArg 1)
  let args := (stx.getArg 3).getSepArgs
  let self (a : Syntax) := a.getKind == ``endSelf
  let (turned, t) ← match args.toList with
    | [a] => if self a then throwErrorAt stx "[FAIL] code:end_missing / at:{r.said}" else pure (false, some a)
    | [a, b] => match self a, self b with
      | true, true => pure (false, none)
      | true, false => pure (false, some b)
      | false, true => pure (true, some a)
      | false, false => throwErrorAt stx "[FAIL] code:itself_missing / at:{r.said}"
    | _ => throwErrorAt stx "[FAIL] code:too_many_ends / at:{r.said}"
  let ends := ((entries.getState (← getEnv)).find? (·.name == r)).bind (·.ends)
  let ends := if turned then ends.map fun (a, b) => (b, a) else ends
  if let some (a, _) := ends then fitsEnd stx r a g
  let some t := t | do
    if let some (_, b) := ends then fitsEnd stx r b g
    return qs.map fun q => .mk q r false .itself
  if t.getKind == ``endSaid then
    let s ← shapeSaid (t.getArg 0)
    let some (_, b) := ends | throwErrorAt stx "[FAIL] code:wrong_kind / at:{r.said}"
    unless ← saysSomething b do throwErrorAt stx m!"[FAIL] code:wrong_kind / at:{r.said} / expected:{b.said} / found:{← wordFor ``Sentence}"
    return qs.map fun q => .mk q r turned (.said s.norm s.all s.denied s.subject s.says)
  if t.getKind == ``endOuter then
    let want ← known ⟨t.getArg 1⟩
    let book : Book := entries.getState (← getEnv)
    let some k := out.findIdx? fun g => (book.above g).contains want | throwErrorAt t "[FAIL] code:none_outside / of:{want.said}"
    -- Which of two was meant cannot be told from what is written.
    let fit := out.filter fun g => (book.above g).contains want
    if 1 < fit.length then throwErrorAt t "[FAIL] code:more_than_one_meant / of:{want.said} / can_be:[{", ".intercalate (fit.map (·.said))}]"
    if let some (_, b) := ends then fitsEnd stx r b out[k]!
    if Book.isOrder (entries.getState (← getEnv)) r then throwErrorAt stx "[FAIL] code:compared_with_open_number / at:{r.said}"
    unless qs == [.some] || qs == [.no] do throwErrorAt stx "[FAIL] code:range_of_one / at:{r.said}"
    return qs.map fun q => .mk q r turned (.outer (k + 1) want)
  let t ← match (t.getArg 0).isNatLit? with | some n => pure (.lit n) | none => shapeCon (t.getArg 0) (g :: out)
  -- Before or after which number has to be written: of one that is not known it could not always be seen.
  if Book.isOrder (entries.getState (← getEnv)) r then unless t matches .lit _ do
    throwErrorAt stx "[FAIL] code:compared_with_open_number / at:{r.said}"
  if let some (_, b) := ends then
    if let some h := genus? t then fitsEnd stx r b h
    if let .lit _ := t then
      let book : Book := entries.getState (← getEnv)
      unless book.numeric (.word b) do throwErrorAt stx m!"[FAIL] code:wrong_kind / at:{r.said} / expected:{b.said} / found:{← wordFor ``Number}"
      unless qs == [.some] || qs == [.no] do throwErrorAt stx "[FAIL] code:range_of_one / at:{r.said}"
  return qs.map fun q => .mk q r turned t
partial def shapeSaid (stx : Syntax) : CommandElabM Statement := do
  if stx.getKind == ``shapeMust then
    need (stx.getArg 0) ``ToHold
    let s ← shapeSaid (stx.getArg 2)
    if s.norm then throwErrorAt stx "[FAIL] code:must_twice"
    return { s with norm := true }
  let each ← wordFor ``Every
  let (open', close, upTo) := (← sign "open_count", ← sign "close_count", ← sign "up_to")
  let either := s!"{open'}{each}{close}, {open'}1{upTo}{close}"
  if (stx.getArg 1).getNumArgs == 0 then throwErrorAt stx m!"[FAIL] code:range_missing / expected:[{either}]"
  let all := ((stx.getArg 1).getArg 0).getKind == ``shapeAll
  if all then need (((stx.getArg 1).getArg 0).getArg 1) ``Every
  else unless (← range (stx.getArg 1)) == [.some] do throwErrorAt stx m!"[FAIL] code:range_here / expected:[{either}]"
  let denied := stx.getKind == ``shapeNot
  if denied then need (stx.getArg 3) ``Not
  let (a, b) := (← shapeCon (stx.getArg 0), ← shapeCon (stx.getArg (if denied then 5 else 3)))
  -- Things of different kinds are never one another: such a claim is a slip.
  let (x, y) := (← root a, ← root b)
  if x != y then throwErrorAt stx "[FAIL] code:different_kinds / left:{x.said} / right:{y.said}"
  return { norm := false, all, denied, subject := a, says := b }
end

/-! ## Records that disagree

Looked for by laying the differentiae side by side and not by a proof: each new record is held against all others, so one look
has to be cheap. What only a proof would find is missed here; for claims the proof is looked for. -/


/-- One asks for more of them than the other allows. -/
def Book.clash (b : Book) (ds es : List Dif) : Bool :=
  let over : Dif → Dif → Bool := fun (.mk q f u t) (.mk q' f' u' t') =>
    f == f' && u == u' && (q'.bounds.2.any (· < q.bounds.1)) && b.under t t'
  ds.any fun d => es.any fun e => over d e || over e d

/-- Can the two not hold together, if there is what they speak of? -/
def Book.disagree (b : Book) (s t : Statement) : Bool :=
  let against (s t : Statement) : Bool :=
    t.all && b.under s.subject t.subject &&
      let (g, ds) := b.flat s.subject
      let ds := if s.denied then ds else ds ++ (b.flat s.says).2
      if t.denied then b.under (.con g ds) t.says
      else (s.denied && b.under (.con g (ds ++ (b.flat t.says).2)) s.says) || b.clash ds (b.flat t.says).2
  s.norm == t.norm && (against s t || against t s)

def compare (i : Ident) (ds : List Dif) : CommandElabM Unit := do
  let name ← fresh i
  let b : Book := entries.getState (← getEnv)
  for d in ds do
    unless d.speaks do continue
    let .mk _ _ _ (.said norm all denied subject says) := d | continue
    let s : Statement := { norm, all, denied, subject, says }
    let against := (spoken.getState (← getEnv)).filter fun (_, t) => b.disagree s t
    unless against.isEmpty do logWarning m!"[WARN] word:{i.getId} / code:disagrees / with:{names (against.map fun (n, t) => ⟨n, t⟩)}"
    modifyEnv (spoken.addEntry · (name, s))

/-! ## Two words for one concept

By its definition a word is narrower than its genus. If what is laid down says that all of the genus is of the word, the two
are one concept with two names. This is not what an isomorphism is: a morphism that pairs the things of two objects one to one
leaves them two objects, and what it says can be true and worth saying. -/

/-- One of these words, and a word above it that is the same by what is laid down. -/
def sameAsAbove (ns : Array Name) : CommandElabM (Option (Name × Name × Array Record)) := do
  let env ← getEnv
  let b : Book := entries.getState env
  let facts := (records.getState env).filter fun r => !r.what.norm && r.what.all && !r.what.denied
  if facts.isEmpty then return none
  -- What is the same for every word is looked up once.
  let sight := b.bare.sight
  let rules : Thunk (List (Target × List Dif)) := .mk fun _ => Book.rules facts b
  let heads : Std.HashMap Name Name := b.foldl (fun m e => match e.form with | some (g, _) => m.insertIfNew e.name g | none => m) {}
  -- Cases of all that is laid down that were drawn already, the largest first: in one of them there may be a thing that is the one and not the other.
  let before ← drawnBefore.get
  let known := facts.foldl (init := (#[] : Array Drawing)) fun l r => match before[toString r.name]? with
    | some (d, seen) => if l.any (fun e => e.spots.size == d.spots.size) || !(unseen facts seen).isEmpty then l else l.push d
    | none => l
  let known := (known.qsort (·.spots.size > ·.spots.size)).extract 0 4
  for n in ns do
    let mut up := heads[n]?
    while up.isSome do
      let some m := up | break
      up := heads[m]?
      -- A case that was drawn before settles it, if what is laid down since holds in it too.
      let key := s!"{m} / {n}"
      if let some (d, seen) := (← drawnBefore.get)[key]? then
        let new := unseen facts seen
        if sight.allHold d new == some true then
          unless new.isEmpty do drawnBefore.modify (·.insert key (d, seen ++ new))
          continue
      let apart (d : Drawing) := (List.range d.spots.size).any fun i => sight.counts d (.word m) i [] == some true && sight.counts d (.word n) i [] == some false
      if let some d := (known.find? apart).orElse fun _ => b.caseApart (.word m) (.word n) (sight.allHold · facts.toList) rules.get then
        drawnBefore.modify (·.insert key (d, facts.toList)); continue
      let s : Statement := { norm := false, all := true, denied := false, subject := .word m, says := .word n }
      -- What has a case against it is not proved, so a long look for one would change nothing.
      if (b.without facts none s 1).isSome then continue
      let near ← bearing facts s
      unless near.isEmpty do
        if let some g ← grounds near (← s.term) then return some (n, m, g)
  return none

/-- Is what waited laid down without a fault? If not, or if it cannot be told from one look at all of it, each has to be looked at by itself. -/
def settled : CommandElabM Bool := do
  let some l := (← waiting.get) | return true
  waiting.set none
  if (← get).messages.hasErrors then return false
  let b : Book := entries.getState (← getEnv)
  let facts := (records.getState (← getEnv)).filter (!·.what.norm)
  unless l.isEmpty do unless ← agree facts do return false
  if (← sameAsAbove ((b.filter (·.form.isSome)).map (·.name))).isSome then return false
  let looks := l.map fun (i, r, same) => (i, r, same, Task.spawn fun _ =>
    b.drawnAgainst same r.what || same.size ≤ 40 && (b.without same none r.what).isSome)
  for (i, r, same, new) in looks do unless new.get do spare i same r
  return true

/-! ## Automorphisms

What is declared outside is a category given by its objects, its morphisms with their ends, and the claims about them.
If it can be carried onto itself with some names moved, nothing but the names tells the moved ones apart. A defined word is
short for what it is defined by, so giving more definitions tells nothing apart. -/

/-- One thing laid down: the names in it, and what it looks like when they are colours. -/
structure Laid where
  names : NameSet
  look : Colour → UInt64

partial def namesIn (b : Book) (t : Target) (s : NameSet) : NameSet :=
  let difs (ds : List Dif) (s : NameSet) := ds.foldl (fun s (.mk _ r _ t) => namesIn b t (s.insert r)) s
  match t with
  | .word n => match b.form? n with
    | some (g, ds) => namesIn b (.word g) (difs ds s)
    | none => s.insert n
  | .con g ds => namesIn b (.word g) (difs ds s)
  | .said _ _ _ x y => namesIn b x (namesIn b y s)
  | _ => s

/-- What is laid down: the ends of each morphism, and each claim. -/
def laidDown (b : Book) (ends : Array (Name × Name × Name)) (rs : Array Record) : Array Laid :=
  (ends.map fun (f, x, y) => {
    names := namesIn b (.word x) (namesIn b (.word y) (NameSet.empty.insert f))
    look := fun c => together [6, c.getD f 1, seenCon b c (.word x), seenCon b c (.word y)] }) ++
  rs.map fun r => {
    names := namesIn b r.what.subject (namesIn b r.what.says {})
    look := fun c => together [7, hash r.what.norm, hash r.what.all, hash r.what.denied, seenCon b c r.what.subject, seenCon b c r.what.says] }

def classes (ns : Array Name) (c : Colour) : Nat := (ns.foldl (fun (s : Std.HashSet UInt64) n => s.insert (c.getD n 1)) {}).size

/-- Colour each name by where it stands in what is laid down, until nothing more is told apart. -/
partial def settle (laid : Array Laid) (ns : Array Name) (c : Colour) : Colour :=
  let c' : Colour := ns.foldl (fun m n =>
    let own := c.getD n 1
    let marked := c.insert n (mixHash 11 own)
    let here := (laid.filter (·.names.contains n)).map (·.look marked)
    m.insert n (together (own :: (here.qsort (· < ·)).toList))) {}
  if classes ns c' > classes ns c then settle laid ns c' else c

/-- An automorphism that takes the colours `c` to the colours `d`, if there is one: each name with the one it is carried to. -/
partial def carries (laid : Array Laid) (ns : Array Name) (c d : Colour) : Option (Array (Name × Name)) :=
  let (c, d) := (settle laid ns c, settle laid ns d)
  let all (c : Colour) := (ns.map (c.getD · 1)).qsort (· < ·)
  let seen (c : Colour) := (laid.map (·.look c)).qsort (· < ·)
  if all c != all d || seen c != seen d then none else
  match ns.find? fun n => (ns.filter fun m => c.getD m 1 == c.getD n 1).size > 1 with
  | none => some (ns.filterMap fun n => (ns.find? fun m => d.getD m 1 == c.getD n 1).map (n, ·))
  | some n => (ns.filter fun m => d.getD m 1 == c.getD n 1).findSome? fun m =>
      carries laid ns (c.insert n (mixHash 13 (c.getD n 1))) (d.insert m (mixHash 13 (c.getD n 1)))

/-- An automorphism that moves some name: each name with the one it is carried to. -/
def automorphism : CommandElabM (Option (Array (Name × Name))) := do
  let env ← getEnv
  let ns := declared.getState env
  let ends := (entries.getState env).filterMap fun e => if ns.contains e.name then e.ends.map (e.name, ·) else none
  let b : Book := entries.getState env
  let laid := laidDown b ends (records.getState env)
  let c : Colour := ns.foldl (fun m n => m.insert n (if ends.any (·.1 == n) then 21 else 20)) {}
  let c := settle laid ns c
  for n in ns do
    for m in ns do
      if n != m && c.getD n 1 == c.getD m 1 then
        if let some p := carries laid ns (c.insert n 17) (c.insert m 17) then return some (p.filter fun (a, b) => a != b)
  return none

/-! ## Norms on what is written here

A word that speaks a certain sentence is a record: the text that stands here is the thing itself. The records are finitely
many, and what they do not say of themselves they lack. So they are a model, the least one in which all that is written holds,
and a norm is held against it by looking, without a search for a proof. Of things elsewhere, a push or a person, a norm says
nothing here: they are not at hand, and a breach has to be describable. -/

/-- From a thing by a morphism, `turned` or not, to `n` things of a sort. -/
structure Edge where
  hom : Name
  turned : Bool
  goal : Target
  count : Nat

structure Model where
  book : Book
  texts : Array Name

def Model.isText (m : Model) : Target → Bool
  | .word n => m.texts.contains n
  | _ => false

def sameSaid (b : Book) (s t : Target) : Bool :=
  let c : Colour := b.foldl (fun c e => c.insert e.name (hash e.name)) {}
  let look (t : Target) := seenDif b c (.mk .some `at false t)
  look s == look t

mutual
/-- Does the thing, as far as it is written, fall under the concept? -/
partial def Model.meets (m : Model) (x c : Target) (out : List Target := []) : Bool :=
  if m.isText c then Target.beq x c else
  let (g, ds) := m.book.flat c
  match x with
  | .said .. => ds.isEmpty
  | _ => (m.book.flat x).1 == g && ds.all (m.meetsDif x · out)
partial def Model.meetsDif (m : Model) (x : Target) (d : Dif) (out : List Target := []) : Bool := match d with
  | .mk q f u t =>
    let hits (e : Edge) : Bool := match t, e.goal with
      | .itself, y => Target.beq y .itself || Target.beq y x
      | .outer k _, y => ((x :: out)[k]?).any (Target.beq y)
      | _, .outer .. => false
      | .lit a, .lit b => a == b
      | .said .., .said .. => sameSaid m.book t e.goal
      | .lit _, _ | .said .., _ => false
      | _, .lit _ => m.book.numeric t && (m.book.flat t).2.isEmpty
      | _, .itself => m.meets x t (x :: out)
      | _, y => m.meets y t (x :: out)
    let n := ((m.edges x).filter fun e => e.hom == f && e.turned == u && hits e).foldl (· + ·.count) 0
    match q with
    | .no => n == 0
    | .least k => k ≤ n
    | .most k => n ≤ k
    | .just k => n == k
/-- What is written of the thing, and of a record also what the others write of it. What is said twice, once more closely,
counts once. -/
partial def Model.edges (m : Model) (x : Target) : List Edge :=
  let own := (m.book.flat x).2.filterMap fun (.mk q f u t) => match q with
    | .least n | .just n => some { hom := f, turned := u, goal := t, count := n }
    | _ => none
  let back := if m.isText x then m.texts.toList.flatMap fun w => (m.book.flat (.word w)).2.filterMap fun (.mk q f u t) => match q with
      | .least _ | .just _ => if Target.beq t x then some { hom := f, turned := !u, goal := .word w, count := 1 } else none
      | _ => none
    else []
  let closer (e d : Edge) : Bool := e.hom == d.hom && e.turned == d.turned && d.count ≤ e.count && match d.goal, e.goal with
    | .word _, .word _ | .word _, .con .. | .con .., .word _ | .con .., .con .. | .word _, .said .. | .con .., .said .. =>
      if m.isText d.goal then Target.beq d.goal e.goal else m.meets e.goal d.goal
    | a, b => Target.beq a b || (match a, b with | .said .., .said .. => sameSaid m.book a b | _, _ => false)
  let all := (own ++ back).zipIdx
  all.filterMap fun (d, i) => if all.any fun (e, j) => i != j && closer e d && (!closer d e || j < i) then none else some d
end

def written : CommandElabM Model := do
  let b : Book := entries.getState (← getEnv)
  return { book := b, texts := (b.filter (·.record.isSome)).map (·.name) }

/-- The records and norms that do not go together, each with a code. -/
def breaches : CommandElabM (Array (Name × String × Name)) := do
  let env ← getEnv
  let m ← written
  let b := m.book
  let mut out := #[]
  for r in records.getState env do
    unless r.what.norm && r.what.all do continue
    let (top, _) := b.flat r.what.subject
    for w in m.texts do
      let x := Target.word w
      unless m.meets x r.what.subject do continue
      if r.what.denied then
        if m.meets x r.what.says then out := out.push (w, "norm_broken", r.name)
        continue
      for d in (b.flat r.what.says).2 do
        let .mk q f u t := d
        if !m.meetsDif x d then
          out := out.push (w, (match q with | .no | .most _ => "norm_broken" | _ => "norm_not_met"), r.name)
        -- A record that has to be pointed at has to be one that is there.
        else if q != .no && (b.flat t).1 == top && !(m.edges x).any (fun e => e.hom == f && e.turned == u && m.isText e.goal) then
          out := out.push (w, "points_at_none", r.name)
  return out

def shape' (stx : Syntax) : CommandElabM Unit := do
  let k := stx.getKind
  let ids := if k == ``shapeNames || k == ``shapeMorphism then (stx.getArg 0).getSepArgs else #[stx.getArg 0]
  for i in ids do unless i.getId.isAtomic do throwErrorAt i "[FAIL] word:{i.getId} / code:other_domain_named"
  for i in ids do if (← tied i).isSome then throwErrorAt i "[FAIL] word:{i.getId} / code:word_of_lean"
  for i in ids do
    if (← getEnv).contains (← fresh ⟨i⟩) then throwErrorAt i "[FAIL] word:{i.getId} / code:already_named"
  let i : Ident := ⟨ids[0]!⟩
  let define (t : Target) : CommandElabM Unit := do
    let (g, ds) ← match t with
      | .con g ds => pure (g, ds)
      | .word g => pure (g, [])
      | _ => throwUnsupportedSyntax
    let name ← fresh i
    let before ← getEnv
    make { name, form := some (g, ds) } (← `(@[word] def $i := fun x => $(← conTerm g ds (← `(x)) 1)))
    if (words.getState (← getEnv)).contains name then
      if let some (_, m, g) ← (do if (← waiting.get).isSome then return none else sameAsAbove #[name]) then
        setEnv before
        throwError "[FAIL] word:{i.getId} / code:same_by_claim / as:{m.said} / from:{names g}"
      compare i ds
  let declare (i : Ident) (e : Entry) (cmd : Syntax) : CommandElabM Unit := do
    -- It cannot be written out with other words, so it needs a text of its own.
    if (inLexicon (← getEnv) e.name).isNone then throwErrorAt i "[FAIL] word:{i.getId} / code:no_text"
    make e cmd
    if (words.getState (← getEnv)).contains e.name then modifyEnv (declared.addEntry · e.name)
  let next : CommandElabM Term := return ⟨Syntax.mkNumLit (toString ((words.getState (← getEnv)).size + 1))⟩
  if k == ``shapeClaim then
    let what ← shapeSaid (stx.getArg 2)
    let before ← getEnv
    let some text ← enter i what | return
    if !what.norm && what.all && !what.denied && (← waiting.get).isNone then
      let defined := ((entries.getState (← getEnv)).filter (·.form.isSome)).map (·.name)
      if let some (n, m, g) ← sameAsAbove defined then
        setEnv before
        throwError "[FAIL] record:{i.getId} / code:same_by_claim / words:[{m.said}, {n.said}] / from:{names g}"
    logInfo m!"[OK] record:{i.getId} / {text}"
  else if k == ``shapeDef then define (← shapeCon (stx.getArg 2))
  else if k == ``shapeNames then
    match ← tied (stx.getArg 2) with
    | some ``object => for i in ids do
        let i : Ident := ⟨i⟩
        declare i { name := ← fresh i } (← `(@[word] def $i : Element → Prop := object $(← next)))
    | some ``Sentence =>
      for i in ids do let i : Ident := ⟨i⟩; make { name := ← fresh i } (← `(@[word] def $i : Element → Prop := Sentence))
    | some ``Number =>
      for i in ids do let i : Ident := ⟨i⟩; make { name := ← fresh i, number := true } (← `(@[word] def $i : Element → Prop := Number))
    | some l => throwErrorAt stx "[FAIL] word:{i.getId} / code:not_a_genus / of:{l}"
    | none =>
      if ids.size > 1 then need (stx.getArg 2) ``object
      define (.word (← known ⟨stx.getArg 2⟩))
  else if k == ``shapeMorphism then
    let ends := (← known ⟨stx.getArg 4⟩, ← known ⟨stx.getArg 6⟩)
    let tie ← tied (stx.getArg 2)
    if tie == some ``Successor || tie == some ``Below then
      let b : Book := entries.getState (← getEnv)
      unless ids.size == 1 && b.isWord (.word ends.1) && b.numeric (.word ends.1) && ends.1 == ends.2 do throwErrorAt stx "[FAIL] word:{i.getId} / code:wrong_kind / expected:number"
      let next := tie == some ``Successor
      make { name := ← fresh i, ends := some ends, successor := next, order := !next } (← `(@[word] def $i : Element → Element → Prop :=
        fun x y => ($(mkCIdent ends.1) x ∧ $(mkCIdent ends.2) y) ∧ $(mkCIdent (if next then ``Successor else ``Below)) x y))
      return
    need (stx.getArg 2) ``morphism
    for i in ids do
      let i : Ident := ⟨i⟩
      let name ← fresh i
      declare i { name, ends := some ends } (← `(@[word] def $i : Element → Element → Prop :=
        fun x y => ($(mkCIdent ends.1) x ∧ $(mkCIdent ends.2) y) ∧ morphism $(← next) x y))
  else throwUnsupportedSyntax

/-- Each word made since `old`: how it reads, from both ends for a morphism, and the least case of it, by the lines there are. -/
def showWords (old : Environment) : CommandElabM Unit := do
  let b : Book := entries.getState (← getEnv)
  let facts := ((records.getState (← getEnv)).filter (!·.what.norm)).map (·.what)
  let told : Except String String → String := fun | .ok s => s | .error m => m
  for e in b do
    if (entries.getState old).any (·.name == e.name) then continue
    if let some (x, y) := e.ends then
      let one (g t : Name) (u : Bool) := told (b.tell g [.mk .some e.name u (.word t)])
      logInfo m!"[SHOW] word:{e.name.said} / reads:[{one x y false}, {one y x true}]"
    else if let some (g, ds) := e.form then
      let some' (w : World) := return [Holds.or (← (w.things (.word e.name)).mapM (w.fits (.word e.name)))]
      let such := match World.find b facts some' (b.morphismsOf (.word e.name)) [.word e.name] with
        | some (_, ls) => s!" / such_as:[{", ".intercalate ls}]"
        | none => " / such_as:none_found"
      logInfo m!"[SHOW] word:{e.name.said} / reads:{told (b.tell g ds)}{such}"

/-- What the words that a statement makes say, without its names: to hold a comment against. -/
def readBack (s : Option Syntax) : CommandElabM String := do
  let some s := s | return ""
  let b : Book := entries.getState (← getEnv)
  let i := if (s.getArg 0).isIdent then s.getArg 0 else (s.getArg 0).getArg 0
  let has (n : Name) := n.getString! == i.getId.toString
  let told : Except String String → String := fun | .ok t => s!" / reads:{t}" | .error _ => ""
  if let some r := (records.getState (← getEnv)).find? (has ·.name) then return s!" / of:{i.getId}{told (b.say r.what)}"
  let some e := b.find? (has ·.name) | return s!" / of:{i.getId}"
  return s!" / of:{i.getId}{match e.form with | some (g, ds) => told (b.tell g ds) | none => ""}"

/-- The words of the notation for what a text says. -/
partial def sourceOf (sign : String → String) (b : Book) (t : Target) (here : Name := .anonymous) : String := match t with
  | .word n => (called n)
  | .itself => sign "itself"
  | .outer _ n => sign "itself" ++ (called n)
  | .lit n => toString n
  | .con g ds => if ds.isEmpty then (called g) else
      s!"{called g} {sign "open_differentia"} {(sign "and" ++ " ").intercalate (ds.map dif)} {sign "close_differentia"}"
  | .said n a d s t =>
    let all := sign "open_count" ++ (if a then "all" else "1" ++ sign "up_to") ++ sign "close_count"
    let t := sourceOf sign b t here
    let r := s!"{sourceOf sign b s here}{all} {sign "is"} {if d then "not" ++ sign "open_ends" ++ t ++ sign "close_ends" else t}"
    if n then "must" ++ sign "open_ends" ++ r ++ sign "close_ends" else r
where
  called (n : Name) : String := if n.getPrefix == here then n.getString! else n.said
  dif : Dif → String
  | .mk q r u t =>
    let up := sign "up_to"
    let count := match q with
      | .no => some "0" | .least 1 => none | .least n => some (toString n ++ up) | .most n => some (up ++ toString n) | .just n => some (toString n)
    let t := sourceOf sign b t here
    let two := if u then [t, sign "itself"] else [sign "itself", t]
    (called r) ++ ((count.map fun c => sign "open_count" ++ c ++ sign "close_count").getD "") ++ sign "open_ends" ++ (sign "and" ++ " ").intercalate two ++ sign "close_ends"

/-- A word supposed to be there: its entries, what it would be called, and the line of the dictionary for it. `after`: the words after it
that it takes along. `open'`: nothing is said of what the verb goes to. -/
structure Supposed where
  name : Name
  entries : List Entry
  line : String
  verb : Bool := false
  after : Nat := 0
  open' : Bool := false
  /-- It is a kind of this; what sets it apart is not said. -/
  kind : Option Name := none

/-- What an unknown word can be, by the endings and prepositions of the dictionary. -/
def suppose (w : String) (rest ws : List String) : CommandElabM (List Supposed) := do
  let ps := pieces.getState (← getEnv)
  let b : Book := entries.getState (← getEnv)
  let rest := if rest.head? == some (b.mark? "only") then rest.drop 1 else rest
  -- "A locked account": of what kind the thing is.
  let nouns := b.toList.filterMap fun e => match e.text with | some (.noun t) => if (t.splitOn b.gap).length == 1 then some (e.name, t) else none | _ => none
  let has (l : List String) := nouns.filter fun (_, t) => l.contains t || l.contains (b.many t)
  let genera := if (has (rest.take 1)).isEmpty then has ws else has (rest.take 1)
  let kinds : List Supposed := genera.map fun (g, t) =>
    let whole := b.join [w, t]
    let rule (r c : String) : Entry := { name := (Name.mkSimple r).str whole, text := some (.rule c) }
    { name := w.toName, kind := some g, line := "noun " ++ w ++ " \"" ++ w ++ "\" of " ++ g.getString!
      entries := [{ name := w.toName, text := some (.noun whole), form := some (g, []) }, rule "many" (b.join [w, b.many t]), rule "single" w] }
  let ends := ps.toList.filterMap fun (k, n, ts) => if k == "ending" && ts.size == 7 && ts[3]!.isEmpty then some (n, ts[0]!, ts[1]!, ts[2]!) else none
  let before := rest.head?.bind fun p => (ps.find? fun (k, _, ts) => k == "preposition" && ts.back? == some p).map fun (_, n, _) => (n, p)
  let entry (n : Name) (t : Text) : Entry := { name := n, text := some t }
  let many (a c : String) : Entry := entry ((Name.mkSimple "many").str a) (.rule c)
  return kinds ++ ends.flatMap fun (e, one, more, no) =>
    -- The word can be there as it is said of one, or as it is said of more.
    let stems := ([one, more].filterMap fun x => if w.endsWith x && x.length < w.length then some (w.dropEnd x.length).toString else none).eraseDups
    -- For a verb the ending is taken off if there is one, by whatever entry has it.
    let fitting := fun (sel : (String × String × String × String) → String) => (ends.find? fun x => !x.2.2.2.isEmpty && !(sel x).isEmpty && w.endsWith (sel x)).map (·.1)
    let first := (fitting (·.2.1)).or (ends.find? (!·.2.2.2.isEmpty) |>.map (·.1))
    let stems := if no.isEmpty then stems else if first != some e then [] else if !one.isEmpty && w.endsWith one then [(w.dropEnd one.length).toString] else [w]
    stems.flatMap fun s => if no.isEmpty then
        [{ name := (s ++ one).toName, entries := [entry (s ++ one).toName (.noun (s ++ one)), many (s ++ one) (s ++ more)], line := "noun " ++ s ++ one ++ " \"" ++ s ++ "\" with " ++ e }]
      else (none :: (before.map some).toList).flatMap fun p =>
        let after := (p.map (·.2)).getD ""
        let yes := b.join [s ++ one, after]
        let name := (yes.replace " " "_").toName
        let v : Supposed := {
          name, verb := true, after := if p.isSome then 1 else 0, line := "verb " ++ name.toString ++ " \"" ++ s ++ "\" " ++ e ++ (p.map fun (n, _) => " before " ++ n).getD "",
          entries := [entry name (.relation yes (b.join [no, s, after]) none), many yes (b.join [s ++ more, after])] }
        [v, { v with open' := true }]

/-- From what to what the supposed morphism goes, as the reading has it. -/
partial def endsIn (b : Book) (r : Name) (t : Target) (out : List Name) : List (String × String) := match t with
  | .con g ds => ds.flatMap fun (.mk _ h u x) =>
    let g' := (b.flat (.word g)).1
    let here := if h != r then [] else
      let y := match x with
        | .word n | .con n _ => (b.flat (.word n)).1.getString!
        | .itself => g'.getString! | .outer k _ => ((g' :: out)[k]?.map (·.said)).getD "?" | .lit _ => "integer" | .said .. => "sentence"
      [if u then (y, g'.getString!) else (g'.getString!, y)]
    here ++ endsIn b r x (g' :: out)
  | .said _ _ _ s x => endsIn b r s out ++ endsIn b r x out
  | _ => []

/-- Up to so many unknown words are tried together. -/
def supposeLimit : Nat := 3

/-- What would have to be added for the text to be read: each unknown word is taken for a noun, then for a verb, and what can then be read
is kept. Those are kept that leave the least unsaid. -/
def wouldRead (ws unknown : List String) : CommandElabM (List String) := do
  if unknown.isEmpty || supposeLimit < unknown.length then return []
  let b : Book := entries.getState (← getEnv)
  let looks := signs.getState (← getEnv)
  let here ← getCurrNamespace
  let source := fun b t => sourceOf (fun r => ((looks.find? (·.1 == r)).map (·.2)).getD r) b t here
  let all ← unknown.mapM fun w => suppose w ((ws.dropWhile (· != w)).drop 1) ws
  let sets := all.foldr (fun (a : List Supposed) l => a.flatMap fun x => l.map (x :: ·)) [[]]
  let gap := `something
  let mut found : List (Nat × String) := []
  for s in sets do
    let book : Book := b ++ (s.flatMap (·.entries)).toArray ++ (if s.any (·.open') then #[{ name := gap, text := some (.noun "something") }] else #[])
    -- What a verb goes to, where it is not said, is put in.
    let ws' := (List.range ws.length).flatMap fun i =>
      let w := ws[i]!
      let ends (x : Supposed) (j : Nat) := x.open' && (unknown.zip s).any fun (u, y) => y.name == x.name && ws[j]? == some u
      let filled := s.any fun x => x.after ≤ i && ends x (i - x.after)
      w :: if filled then [b.mark "one", "something"] else []
    let ts := (book.hear (" ".intercalate ws') (free := true)).map fun x => Target.said x.norm x.all x.denied x.subject x.says
    let ts := ts.foldl (fun (l : List Target) t => if l.any (source book · == source book t) then l else l ++ [t]) []
    for t in ts do
      let eq := ((looks.find? (·.1 == "names")).map (·.2)).getD "="
      let made := s.map fun x => if let some g := x.kind then s!"{x.name} {eq} {g.said} \{ ? }" else if !x.verb then s!"{x.name} {eq} object" else
        let e := ((endsIn book x.name t []).head?).getD ("?", "?")
        s!"{x.name} {eq} morphism({e.1}, {e.2})"
      -- What is there already between the same two: the new one has to differ from each.
      let like := (s.filter (·.verb)).flatMap fun x => match (endsIn book x.name t []).head? with
        | some e => b.toList.filterMap fun y => match y.ends with
          | some (g, h) => if (g.getString!, h.getString!) == e then some y.name.getString! else none
          | none => none
        | none => []
      let missing := (s.filter (·.open')).length
      found := found ++ [(missing, s!"\{add:[{", ".intercalate made}] / dictionary:[{", ".intercalate (s.map (·.line))}] / differs_from:[{", ".intercalate like.eraseDups}] / source:\"{source book t}\"}")]
  let least := (found.map (·.1)).foldl min 9
  return ((found.filter (·.1 == least)).map (·.2)).eraseDups

/-- The noun of a word, as the dictionary has it. -/
def _root_.Cscl.Book.nameOf (b : Book) (n : Name) : String := match (b.find? (·.name == n)).bind (·.text) with
  | some (.noun t) => t
  | _ => n.getString!

/-- What becomes of a text that was written freely: one sentence of the notation; or the several it can be; or, where it is none, the
words that are not known and what could be read of it. -/
def hearFreely (s : String) : CommandElabM Unit := do
  let b : Book := entries.getState (← getEnv)
  let looks := signs.getState (← getEnv)
  let here ← getCurrNamespace
  let source := fun t => sourceOf (fun r => ((looks.find? (·.1 == r)).map (·.2)).getD r) b t here
  let text (st : Statement) := match b.say st with | .ok t => t | .error m => m
  let whole (st : Statement) := source (.said st.norm st.all st.denied st.subject st.says)
  -- What is laid down of every thing of a kind can leave only one of the readings.
  let laid := (records.getState (← getEnv)).filter fun r => r.what.all && !r.what.denied && !r.what.norm && b.isWord r.what.subject
  let one (r : Name) (u : Bool) := laid.any fun l => (b.flat l.what.says).2.any fun (.mk q r' u' t) => r == r' && u == u' && b.isWord t && q.bounds.2 == some 1
  let possible {α : Type} (f : α → Target) (l : List α) : List α := match l.filter fun x => !(f x).twoNumbers one with | [] => l | l => l
  -- "A failing change is a change that ...": a new word, and what sets it apart.
  if let m1 :: w :: n :: m2 :: m3 :: rest := ((b.normal s true).splitOn b.gap).filter (!·.isEmpty) then
    if b.nounFirst && m1 == b.mark "one" && m3 == m1 && m2 == b.mark "is" then
      if let some k := b.find? fun e => match e.text with | some (.noun t) => t == n | _ => false then
        let read : List Target := (b.readCon (b.gap.intercalate rest).toList [] { free := true }).filterMap fun ((g, ds), r) =>
          let t := b.place [] (.con g ds)
          if r.isEmpty && !ds.isEmpty && (b.above g).contains k.name && t.loose.isEmpty && b.sound t then some t else none
        let read := possible id (onceTold id read)
        if let [(n, l)] := (read.flatMap (b.vague ·)).take 1 then
          logInfo m!"[OPEN] text:\"{s}\" / code:more_than_one_meant / by:\"{b.join [b.mark "that", (b.nameOf n)]}\" / can_be:[{", ".intercalate (l.map b.nameOf)}]"
          return
        let read := (read.map (source ·)).eraseDups
        if let [x] := read then
          let eq := ((looks.find? (·.1 == "names")).map (·.2)).getD "="
          logInfo m!"[OK] text:\"{s}\" / define:\"{w} {eq} {x}\" / dictionary:\"noun {w} '{w}' of {k.name.said}\""
          return
  let told (st : Statement) : Target := .said st.norm st.all st.denied st.subject st.says
  let found := (possible told (onceTold told (b.hear s (free := true)))).foldl (fun (l : List Statement) x => if l.any (whole · == whole x) then l else l ++ [x]) []
  match found with
  | [x] =>
    if let (n, l) :: _ := b.vague (.said x.norm x.all x.denied x.subject x.says) then
      logInfo m!"[OPEN] text:\"{s}\" / code:more_than_one_meant / by:\"{b.join [b.mark "that", (b.nameOf n)]}\" / can_be:[{", ".intercalate (l.map b.nameOf)}]"
      return
    logInfo m!"[OK] text:\"{s}\" / source:\"{whole x}\" / reads:\"{text x}\""
  | x :: xs => logInfo m!"[OPEN] text:\"{s}\" / code:read_in_{xs.length + 1}_ways / choose:[{", ".intercalate ((x :: xs).map fun x => "\"" ++ text x ++ "\"")}] / sources:[{", ".intercalate ((x :: xs).map fun x => "\"" ++ whole x ++ "\"")}]"
  | [] =>
    -- Read, but some morphism is said of what it does not go from or to: of those readings, the one that is least wrong.
    let off := ((b.hearSaid (b.normal s true).toList { free := true }).map b.misfits).filter (!·.isEmpty)
    if let x :: xs := off then
      let l := xs.foldl (fun m x => if x.length < m.length then x else m) x
      let last (n : Name) := n.said
      logInfo m!"[OPEN] text:\"{s}\" / code:ends_differ / of:[{", ".intercalate (l.map fun (r, (x, y), (g, h)) => s!"{last r}: is morphism({last x}, {last y}), said of ({last g}, {last h})")}]"
      return
    let ws := ((b.normal s true).splitOn " ").filter (!·.isEmpty)
    let known := b.toList.flatMap fun e => match e.text with
      | some (.rule _) | none => []
      | some t => (t.all ++ t.all.map b.many).flatMap (·.splitOn " ")
    let small := (pieces.getState (← getEnv)).toList.filterMap fun (k, _, ts) => if k == "preposition" then ts.back? else none
    let unknown := (ws.filter fun w => !known.contains w && !w.isNat && !small.contains w).eraseDups
    -- What can be read, from the left, each time as much as there is.
    let mut rest := ws
    let mut parts : List String := []
    repeat
      if rest.isEmpty then break
      let cs := (" ".intercalate rest).toList
      let all := ((b.readCon cs [] { free := true }).filterMap fun ((g, ds), r) => if ds.isEmpty then none else some (source (b.place [] (.con g ds)), r.length)) ++
        (b.readDifs cs { free := true }).map fun (ds, r) => ((source (b.place [] (.con `_ ds))), r.length)
      match all.foldl (fun (m : Option (String × Nat)) x => if m.any (·.2 ≤ x.2) then m else some x) none with
      | some (t, n) => parts := parts ++ [t]; rest := ((String.ofList (cs.drop (cs.length - n))).splitOn " ").filter (!·.isEmpty)
      | none => rest := rest.drop 1
    let would ← wouldRead ws unknown
    logInfo m!"[OPEN] text:\"{s}\" / code:not_read / unknown:[{", ".intercalate unknown}] / understood:[{", ".intercalate parts}] / would_read_with:[{", ".intercalate would}]"

/-- What was seen, as one thing in which all of it is so: of "some a is b", one thing that is both. -/
def Book.seen (b : Book) (s : Statement) : Target :=
  if s.all || s.denied then s.subject else let (g, ds) := b.flat s.subject; .con g (ds ++ (b.flat s.says).2)

/-- Is there a case of what was seen in which all that is claimed holds? -/
def Book.fits (b : Book) (facts : Array Record) (s : Statement) : Bool :=
  let drawn (suppose : List (Target × List Dif)) := [false, true].any fun fresh => b.drawnWith facts (b.seen s) (fun d => b.holdsIn d s) fresh suppose
  drawn [] || (b.cases facts).any fun c => drawn [c]

/-- A file that was read: the words declared in it, and the sentences that are claimed in it. -/
structure Source where
  name : String
  declares : Array Name
  claims : Array Name

/-- The files of which a word uses what was declared there. -/
def filesOf (env : Environment) (ws : Array Name) (files : Array Source) (n : Name) : Array String :=
  let used := (reach env ws n).insert n
  files.filterMap fun f => if f.declares.any used.contains then some f.name else none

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
    dictionary (if b.nounFirst then "layout.en.cscl" else "layout.ja.cscl")
    for (s, l) in ← readSigned (← IO.FS.readFile "layout.cscl") "layout.cscl" `shape_stmt do
      try shape' s catch e => logError m!"file:layout.cscl / line:{l} / {e.toMessageData}"
    let now ← getEnv
    let all : Book := entries.getState now
    return (all, (records.getState now).extract before)
  finally setEnv env

/-- What is seen of the sources: in which file each sentence stands, and which domains it spans. These are the files whose words it uses, but its
own; of two of which one rests on the other, the one that rests on it. The sentences come with the domains, and what is of each. -/
structure Placed where
  book : Book
  rules : Array Record
  drawing : Drawing
  claims : Array (Name × String × Array String × Nat)

def Placed.is (l : Placed) (t : Target) (i : Nat) : Bool :=
  let b := l.book.bare
  b.sight.counts l.drawing (b.deep t) i [] == some true

def laidOut (files : Array Source) (book : Book) (rules : Array Record) (space : Name) : CommandElabM Placed := do
  let env ← getEnv
  let ws := words.getState env
  let word (s : String) : CommandElabM Name := do
    match book.find? (·.name == space ++ .mkSimple s) with
    | some e => pure e.name | none => throwError "[FAIL] file:layout.cscl / code:no_word / wanted:{s}"
  let (record, file, domain) := (← word "record", ← word "file", ← word "domain")
  let (spans, setIn) := (← word "spans", ← word "set_in")
  let uses := files.map fun f => (f.name, (f.declares ++ f.claims).flatMap (filesOf env ws files) |>.filter (· != f.name))
  let rests (g h : String) := uses.any fun (n, us) => n == g && us.contains h
  let mut d : Drawing := {}
  let mut domains : Array (String × Nat) := #[]
  for f in files do
    let (d', i) := d.add (.thing domain)
    d := d'; domains := domains.push (f.name, i)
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
      for (n, k) in domains do if far.contains n then d := d.line spans j k
      claims := claims.push (c, f.name, far, j)
  return { book, rules, drawing := d, claims }

/-- The names written in a source, each as it stands there. -/
def wordsIn (text : String) : List String :=
  ((text.map fun c => if nameChar c || c == '.' then c else ' ').splitOn " ").filter fun w => !w.isEmpty && !w.front.isDigit

/-- One domain: its name, and its files in the order in which they are read. -/
structure Domain where
  name : String
  files : Array (String × String)

/-- What rests on nothing left out comes first. What rests on itself in the end is refused. -/
partial def inOrder (what : String) (left : List (String × List String)) (done : List String := []) : Except String (List String) :=
  if left.isEmpty then .ok done.reverse else
  match left.find? fun (_, on) => on.all fun o => !left.any (·.1 == o) with
  | some (n, _) => inOrder what (left.filter (·.1 != n)) (n :: done)
  | none =>
    -- What only rests on the circle is no part of it.
    let rec core (l : List (String × List String)) (n : Nat) : List (String × List String) := match n with
      | 0 => l | n + 1 => core (l.filter fun (x, _) => l.any (·.2.contains x)) n
    let left := core left left.length
    .error s!"[FAIL] code:goes_in_a_circle / {what}:[{", ".intercalate (left.map (·.1))}]"

/-- A directory is a domain: its name is that of the domain, and its files are read in the order they need. -/
def readDomain (root name : String) : CommandElabM Domain := do
  let dir := s!"{root}/{name}"
  let entries ← System.FilePath.readDir dir
  let paths : Array String := ((entries.map fun e => e.path.toString).filter fun p => p.endsWith ".cscl").qsort fun a b => a < b
  if paths.isEmpty then throwError "[FAIL] domain:{name} / code:no_source"
  let names ← sign "names"
  let texts : Array (String × String) ← paths.mapM fun p => do let t ← IO.FS.readFile (System.FilePath.mk p); return (p, t)
  let told (text : String) : List String := (text.splitOn "\n").flatMap fun l => match l.splitOn names with
    | h :: _ :: _ => wordsIn h | _ => []
  let all := texts.map fun (p, t) => (p, told t, wordsIn t)
  let on := all.map fun (p, _, used) => (p, (all.filter fun (q, says, _) => q != p && says.any used.contains).toList.map (·.1))
  match inOrder "files" on.toList with
  | .ok l => return { name, files := (l.filterMap fun p => texts.find? (·.1 == p)).toArray }
  | .error m => throwError m

/-- The domains a domain needs, and itself, those that are needed first. Which these are is seen from the names it uses: nothing else says it. -/
def readDomains (root name : String) : CommandElabM (Array Domain) := do
  let mut open' := [name]
  let mut found : Array (Domain × List String) := #[]
  repeat
    let n :: rest := open' | break
    open' := rest
    if found.any (·.1.name == n) then continue
    let d ← readDomain root n
    let on := (d.files.toList.flatMap fun (_, t) => (wordsIn t).filterMap fun w => match w.splitOn "." with
      | x :: y :: _ => if x.isEmpty || y.isEmpty then none else some ((x.dropWhile (· == '_')).toString) | _ => none).eraseDups.filter (· != n)
    for o in on do unless ← System.FilePath.isDir s!"{root}/{o}" do throwError "[FAIL] domain:{n} / code:no_such_domain / name:{o}"
    found := found.push (d, on)
    open' := open' ++ on
  match inOrder "domains" (found.toList.map fun (d, on) => (d.name, on)) with
  | .ok l => return (l.filterMap fun n => (found.find? (·.1.name == n)).map (·.1)).toArray
  | .error m => throwError m

/-- The domains that were read into this environment, or into one it goes on from: the name, what was in the files, and what came of them. -/
initialize kept : SimplePersistentEnvExtension (String × UInt64 × Source) (Array (String × UInt64 × Source)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }
/-- The cases that were drawn for them. What was seen to hold in a case is not looked at again. -/
initialize drawnFor : SimplePersistentEnvExtension (String × Drawing × List Record) (Array (String × Drawing × List Record)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }

/-- What is said of how sources are laid out, read before any domain: it has words of its own. -/
initialize laidDownFor : SimplePersistentEnvExtension (Book × Array Record) (Array (Book × Array Record)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }

def takeUpCases : CommandElabM Unit := do
  for (k, x) in drawnFor.getState (← getEnv) do
    unless (← drawnBefore.get).contains k do drawnBefore.modify (·.insert k x)
def layDownCases : CommandElabM Unit := do
  for (k, d, seen) in (← drawnBefore.get).toArray do
    modifyEnv (drawnFor.addEntry · (k, { spots := d.spots, lines := d.lines, none' := d.none' }, seen))

def lexiconOf (d : Domain) (tongue : String) : String :=
  s!"{((System.FilePath.mk d.files[0]!.1).parent.map (·.toString)).getD "."}/{tongue}.lexicon"

/-- What is in the files of a domain, as one number: another domain of the same name is another. -/
def markOf (d : Domain) (tongue : String) : CommandElabM UInt64 := do
  return hash (d.name, (← IO.FS.readFile (lexiconOf d tongue)), d.files.map (·.2))

def domainsAt (path : String) : CommandElabM (Option (Array Domain)) := do
  unless ← System.FilePath.isDir path do return none
  let path := System.FilePath.mk ((path.dropEndWhile (· == '/')).toString)
  return some (← readDomains ((path.parent.map (·.toString)).getD ".") (path.fileName.getD ""))

/-- The domains that one needs, in the order they are read, each with a mark of all that is read up to it. -/
elab "#domains " p:str " in " d:str : command => do
  let mut mark : UInt64 := 7
  for x in (← withRef p (domainsAt p.getString)).getD #[] do
    mark := hash (mark, ← markOf x d.getString)
    logInfo m!"[DOMAIN] {x.name} {mark}"

/-- What is in a domain is read in the space of that name. -/
def inside (space : Name) : CommandElabM Unit := modifyScope fun s => { s with currNamespace := space }

/-- Read sources, one after the other; list the records that fall under a word; then look for a proof of each sentence asked, or of its denial. -/
syntax (name := shapeCmd) "#shape " str,+ " in " str (" first " num)? (&" show")? (" list " ident,+)? (" ask " str,+)? (" fit " str,+)? (&" review")? (" why " str,+)?
  (" hear " str,+)? (" write " ident " by " ident+ " to " str)? : command

@[command_elab shapeCmd] def elabShape : CommandElab
  | `(#shape $ps,* in $d:str $[first $upto]? $[show%$shown]? $[list $ls,*]? $[ask $qs,*]? $[fit $fs,*]? $[review%$review]? $[why $ys,*]? $[hear $hs,*]? $[write $w by $ms* to $o]?) => do
    let env ← getEnv
    let space ← getCurrNamespace
    let p : TSyntax `str := ps.getElems.back!
    -- One directory is a domain; the ones it needs are read with it. `d` is then the language of the dictionaries.
    let domains : Option (Array Domain) ← withRef p (domainsAt p.getString)
    let domains : Option (Array Domain) := match upto with | some n => domains.map fun ds => ds.extract 0 n.getNat | none => domains
    takeUpCases
    let before := kept.getState (← getEnv)
    for x in domains.getD #[] do
      if let some (_, m, _) := before.find? (·.1 == x.name) then
        unless m == (← markOf x d.getString) do throwErrorAt p "[FAIL] domain:{x.name} / code:changed_since"
    let sources : Array (Name × String × Array (String × String)) ← match domains with
      | some ds => pure (ds.map fun d => (space ++ .mkSimple d.name, d.name, d.files))
      | none => ps.getElems.mapM fun p => return (space, p.getString, #[(p.getString, ← IO.FS.readFile p.getString)])
    let rules ← if let some r := (laidDownFor.getState (← getEnv))[0]? then pure (some r) else
      if sources.size > 1 || upto.isSome then some <$> withRef d layout else pure none
    if let some r := rules then if upto.isSome && before.isEmpty then modifyEnv (laidDownFor.addEntry · r)
    match domains with
      | some ds => for x in ds do unless before.any (·.1 == x.name) do dictionary (lexiconOf x d.getString) (.mkSimple x.name)
      | none => dictionary d.getString
    let mut files : Array Source := #[]
    for (at', name, texts) in sources do
      inside at'
      if let some (_, _, s) := before.find? (·.1 == name) then
        files := files.push s
        continue
      let before := ((declared.getState (← getEnv)).size, (records.getState (← getEnv)).size)
      let layDown : CommandElabM Unit := do
        for (path, text) in texts do
          let file := if sources.size > 1 || texts.size > 1 then s!"file:{path} / " else ""
          let stmts ← readSigned text path `shape_stmt
          for (s, l) in stmts do
            try withRef p <| shape' s catch e => logErrorAt p m!"{file}line:{l} / {e.toMessageData}"
          for n in commentLines (← sign "remark") text do
            let near := stmts.find? fun (_, l) => n ≤ l
            logErrorAt p m!"[FAIL] {file}line:{n} / code:comment{← readBack (near.map (·.1))}"
      -- All of it is laid down and looked at together; where that finds a fault, it is done again, each looked at as it comes.
      let start ← get
      modify fun s => { s with messages := {} }
      waiting.set (some #[])
      layDown
      if ← withRef p settled then modify fun s => { s with messages := start.messages ++ s.messages }
      else
        set start
        layDown
      let env ← getEnv
      let s : Source := ⟨name, (declared.getState env).extract before.1, ((records.getState env).extract before.2).map (·.name)⟩
      files := files.push s
      if let some x := (domains.getD #[]).find? (·.name == name) then
        let m ← markOf x d.getString
        modifyEnv (kept.addEntry · (name, m, s))
    if upto.isSome then
      layDownCases
      return
    let laid ← match rules with
      | some (b, rs) => some <$> withRef p (laidOut files b rs space)
      | none => pure none
    if let some l := laid then
      for (c, f, far, i) in l.claims do
        for r in l.rules do
          if r.what.all && l.is r.what.subject i && l.is r.what.says i == r.what.denied then
            logErrorAt p m!"[FAIL] file:{f} / of:{c.said} / code:norm_not_met / norm:{r.name.said} / spans:[{", ".intercalate far.toList}]"
    if let some moved ← automorphism then
      let one (p : Name × Name) := p.1.said ++ "->" ++ p.2.said
      logErrorAt p m!"[FAIL] code:automorphism / moves:[{", ".intercalate (moved.map one).toList}] / wanted:\"what holds of one and not of the other\""
    for (w, code, r) in ← withRef p breaches do
      logErrorAt p m!"[FAIL] word:{w.said} / code:{code} / of:{r.said}"
    if shown.isSome then showWords env
    let m ← written
    for l in (ls.map (·.getElems)).getD #[] do
      let c := Target.word (← known l)
      logInfo m!"[LIST] of:{l.getId} / records:[{", ".intercalate ((m.texts.filter fun w => m.meets (.word w) c).map (·.said)).toList}]"
    let (e, ws) := (← getEnv, words.getState (← getEnv))
    let most (f : Name → Nat) : Nat × String := ws.foldl (fun m w => if f w > m.1 then (f w, w.said) else m) (0, "")
    let (u, r) := (most fun w => (atOnce e ws w).size, most fun w => (reach e ws w).size)
    logInfo m!"[INFO] uses:{u.1} / limit:{usesLimit} / of:{u.2} / reaches:{r.1} / limit:{reachLimit} / of:{r.2}"
    -- That no contradiction was found says little; a case in which all that is claimed holds, and is about something, says there is none.
    let facts := (records.getState (← getEnv)).filter (!·.what.norm)
    unless facts.isEmpty do
      let there (w : World) := facts.toList.mapM fun r => do return Holds.or (← (w.things r.what.subject).mapM (w.fits r.what.subject))
      let b : Book := entries.getState (← getEnv)
      let beside ← b.drawnBeside facts
      let found := match World.find b (facts.map (·.what)) there [] with
        | some (n, _) => s!"yes / size:{n}"
        | none => if beside || b.drawnTogether facts then "yes" else
          -- Of which no case was found, taken for itself: there the others may leave no room.
          let none' := facts.filter fun r => !b.anyNumber r.what.subject && (b.caseFor facts r.what.subject).isNone
          s!"unknown / no_case_of:{names none'}"
      logInfo m!"[INFO] facts:{facts.size} / hold_together:{found}"
    let asked : Array (TSyntax `str) := (qs.map (·.getElems)).getD #[]
    for q in asked do
      for (s, _) in ← readSigned q.getString "ask" `shape_said do
        try withRef q <| do question (← shapeSaid s) catch e => logErrorAt q e.toMessageData
    -- What was seen: is there a case of it in which all that is claimed holds?
    let seen : Array (TSyntax `str) := (fs.map (·.getElems)).getD #[]
    let mut refused : Array (Nat × Statement) := #[]
    let mut count := 0
    for f in seen do
      for (s, _) in ← readSigned f.getString "fit" `shape_said do
        count := count + 1
        try refused ← withRef f <| do
          let s ← shapeSaid s
          let b : Book := entries.getState (← getEnv)
          let text := match b.say s with | .ok t => t | .error m => m
          let whole := b.seen s
          if b.fits facts s then logInfo m!"[OK] fits:\"{text}\""; return refused
          else
            let against := match b.breaks facts whole s with
              | some (ns, false, _) => s!" / against:[{", ".intercalate (ns.map fun (n : Name) => n.said)}]"
              | some (ns, true, _) => s!" / against:[{", ".intercalate (ns.map (fun (n : Name) => n.said) ++ ["itself"])}]"
              | none => ""
            logErrorAt f m!"[FAIL] fits:\"{text}\" / code:no_case{against}"
            return refused.push (count, s)
        catch e => logErrorAt f e.toMessageData
    -- What passes without an interpretation, of what was refused: that needs it to be shut out, maybe with others. Where nothing does, it is held against nothing.
    if review.isSome then
      let env ← getEnv
      let b : Book := entries.getState env
      let some l := laid | throwErrorAt p "[FAIL] code:one_source_only / of:review"
      let some reading := l.book.find? (·.name == space ++ `interpretation) | throwErrorAt p "[FAIL] file:layout.cscl / code:no_word / wanted:interpretation"
      let across := facts.filter fun r => l.claims.any fun (c, _, _, i) => c == r.name && l.is (.word reading.name) i
      let tasks := across.map fun r => (r, refused.map fun (i, s) => (i, Task.spawn fun _ => b.fits (facts.filter (·.name != r.name)) s))
      for (r, shut) in tasks do
        let shut := shut.filter (·.2.get) |>.map fun (i, _) => s!"seen_{i}"
        logInfo m!"[INFO] interpretation:{r.name.said} / passes_without:[{", ".intercalate shut.toList}]"
    let whys : Array (TSyntax `str) := (ys.map (·.getElems)).getD #[]
    let mut found : Found := #[]
    for y in whys do
      for (s, _) in ← readSigned y.getString "why" `shape_said do
        try found ← withRef y <| do reasons (← shapeSaid s) found
        catch e => logErrorAt y e.toMessageData
    for h in (hs.map (·.getElems)).getD #[] do hearFreely h.getString
    if let (some w, some ms, some o) := (w, ms, o) then
      try
        if (← get).messages.hasErrors then throwError "[FAIL] word:{w.getId} / code:source_refused"
        let ms ← ms.mapM known
        unless ms.size == 3 || ms.size == 4 do throwError "[FAIL] code:wrong_count / expected:\"part of, place, value, followed by\""
        let bytes ← bytesOf (← known w) ms[0]! ms[1]! ms[2]! ms[3]?
        IO.FS.writeBinFile o.getString bytes
        logInfo m!"[OK] word:{w.getId} / bytes:{bytes.size} / determined:yes"
      catch e => logErrorAt w e.toMessageData
    inside space
    setEnv env
  | _ => throwUnsupportedSyntax

end Cscl
