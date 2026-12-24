import Notation

/-! The entrance for sources written in CSCL alone. A source is parsed by the grammar `cscl_stmt`, which has no
place for a term or a command of Lean; each statement is then turned into Lean, checked, and written to a file.
Words tied to Lean are made only in the dictionary, which belongs to the back end. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

structure Field where
  name : Name
  genus : Name
  deriving Inhabited

structure Read where
  thing : Name
  into : Name
  through : Name
  parts : Array (Option Nat × Bool × Nat)
  deriving Inhabited

/-- Bytes of a change, in hexadecimal. -/
initialize codes : SimplePersistentEnvExtension (Name × String) (Array (Name × String)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }
/-- A part of the upper thing (or `by`: false, `at`: true) and the part of the lower one it is read as. -/
initialize reads : SimplePersistentEnvExtension Read (Array Read) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }

initialize things : SimplePersistentEnvExtension (Name × Array Field) (Array (Name × Array Field)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun a => a.foldl (· ++ ·) #[] }

/-! ## Grammar -/

declare_syntax_cat cscl_stmt (behavior := both)
declare_syntax_cat cscl_value (behavior := both)
declare_syntax_cat cscl_cond (behavior := both)
declare_syntax_cat cscl_put (behavior := both)
declare_syntax_cat cscl_do (behavior := both)

syntax fieldDecl := ident ppSpace str ppSpace ident
syntax fieldValue := ident ppSpace (num <|> str)

syntax num : cscl_value
syntax "by" : cscl_value
syntax "at" (" + " num)? : cscl_value
syntax ident (ppSpace ident)? (ppSpace cscl_value)? : cscl_cond
syntax "no " cscl_cond : cscl_cond
syntax ident ppSpace ident ppSpace ident : cscl_cond
syntax "at" ppSpace ident ppSpace cscl_value : cscl_cond
syntax ident " + " num : cscl_put
syntax ident ppSpace ident " + " num : cscl_put
syntax ident ppSpace cscl_value : cscl_put
syntax ident ppSpace ident (ppSpace cscl_value)* : cscl_put
syntax ident (ppSpace str)? (" at " num)? : cscl_do

syntax conceptCmd : cscl_stmt
syntax relationCmd : cscl_stmt
syntax (name := thingStmt) &"thing " ident ppSpace str &" has " fieldDecl,+ : cscl_stmt
syntax (name := changeStmt) &"change " ident &" of " ident (" by " ident)? (" at " ident)?
  (ppLine "when " cscl_cond,+)? ppLine " then " cscl_put,+ (ppLine " else " cscl_put,+)? : cscl_stmt
syntax (name := askStmt) &"ask " ident &" of " ident (" by " ident)? (" at " ident)? " when " cscl_cond,+ : cscl_stmt
/-- Changes one after the other are a change. -/
syntax (name := doesStmt) &"change " ident &" of " ident " does " ident,+ : cscl_stmt
/-- The machine code of a change. Taken from outside: a processor is what shows that it is so. -/
syntax (name := codeStmt) &"code " ident ppSpace str : cscl_stmt
/-- Another source, under a name of its own. -/
syntax (name := useStmt) &"use " str " as " ident : cscl_stmt
syntax readPart := (ident <|> "by" <|> "at") ppSpace ident
/-- How the parts of a thing in one namespace are read as those of a thing in another. -/
syntax (name := readStmt) &"read " ident " as " ident " through " ident " with " readPart,+ : cscl_stmt
/-- The change below does what the change above says. -/
syntax (name := asStmt) &"claim " ident " as " ident (" when " cscl_cond,+)? : cscl_stmt
syntax (name := claimStmt) &"claim " ident &" of " ident &" gives " ("no ")? ident : cscl_stmt
syntax (name := besideStmt) &"claim " ident &" beside " ident &" of " ident : cscl_stmt
syntax (name := runStmt) &"run " ident " with " fieldValue,+ ppLine " do " cscl_do,+ : cscl_stmt

/-- The marks and reserved words of CSCL. Those of Lean are plain names here. -/
def tokens : Parser.TokenTable :=
  [",", "(", ")", "+", "no", "by", "at", "of", "then", "else", "do", "with", "from", "to", "is", "itself", "it", "least",
    "most", "other", "concept", "relation", "change", "turned", "when", "has", "gives", "beside", "does", "as", "through"].foldl (fun t s => t.insert s s) {}

def fileParser : Parser.ParserFn :=
  Parser.andthenFn Parser.whitespace (Parser.manyFn (Parser.categoryParserFn `cscl_stmt))

/-! ## Turning statements into Lean -/

/-- Closes what is left of a claim between two namespaces: cases, then arithmetic on words of the machine. -/
macro "cscl_read" : tactic => `(tactic| (
  try simp only [apply_ite Prod.fst, apply_ite Prod.snd, ite_self, ← BitVec.toNat_inj, apply_ite BitVec.toNat,
    BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, BitVec.ofNat_eq_ofNat, ge_iff_le, Nat.not_le] at *
  grind))

/-- The type of the things a word is about. -/
def about (n : Name) : CommandElabM Term := do
  let t := (← getConstInfo n).type
  unless t.isForall do throwError "[FAIL] code:not_a_genus / name:{n}"
  liftTermElabM <| PrettyPrinter.delab t.bindingDomain!

def fieldsOf (n : Name) : CommandElabM (Array Field) := do
  let some (_, fs) := (things.getState (← getEnv)).find? (·.1 == n) | throwError "[FAIL] code:not_a_thing / name:{n}"
  return fs

def project (x : Term) (i n : Nat) : CommandElabM Term :=
  if n ≤ 1 then return x else if i == 0 then `($x.1) else do project (← `($x.2)) (i - 1) (n - 1)

def fieldAt (thing : Name) (i : Ident) : CommandElabM Nat := do
  let n ← known i
  let some k := (← fieldsOf thing).findIdx? (·.name == n) | throwErrorAt i "[FAIL] code:not_a_field / name:{n} / of:{thing}"
  return k

/-- The emitted Lean, as text. -/
initialize emitted : IO.Ref (Array String) ← IO.mkRef #[]

def emit (stx : Syntax) : CommandElabM Unit := do
  let f ← liftCoreM <| PrettyPrinter.ppCommand ⟨stx⟩
  emitted.modify (·.push (f.pretty.replace "✝" ""))

def allWords : CommandElabM (Array Ident) := return (words.getState (← getEnv)).map (mkCIdent ·)

/-- Give Lean a way to decide the word, if there is one. -/
def decider (n : Name) : CommandElabM Unit := do
  let ws ← allWords
  let arity := (← getConstInfo n).type.getForallBinderNames.length
  let xs := (List.range arity).toArray.map fun i => mkIdent (.mkSimple s!"x{i}")
  let p ← `($(mkCIdent n) $xs*)
  let bs ← xs.mapM fun x => `(Lean.Parser.Term.bracketedBinderF| ($x))
  let plain ← `(instance $bs:bracketedBinder* : Decidable $p := by unfold $(mkCIdent n); infer_instance)
  if ← attempt plain then return ← emit plain
  let c ← `(instance $bs:bracketedBinder* : Decidable $p := by simp only [$[$ws:ident],*, true_and, and_true, exists_eq_left, exists_eq_right, exists_eq_left',
          exists_eq_right', and_assoc, exists_eq_right_right]; infer_instance)
  if ← attempt c then emit c

def made (e : Entry) (c : TSyntax `command) : CommandElabM Unit := do
  make e c
  if (words.getState (← getEnv)).contains e.name then emit c

structure Ctx where
  thing : Name
  self : Term
  word : Option Term
  time : Option Term

def value (c : Ctx) : TSyntax `cscl_value → CommandElabM Term
  | `(cscl_value| $n:num) => `($n)
  | `(cscl_value| by) => do
    let some w := c.word | throwError "[FAIL] code:no_by"
    return w
  | `(cscl_value| at $[+ $n]?) => do
    let some t := c.time | throwError "[FAIL] code:no_at"
    match n with | some n => `($t + $n) | none => return t
  | _ => throwUnsupportedSyntax

partial def cond (c : Ctx) : TSyntax `cscl_cond → CommandElabM Term
  | `(cscl_cond| no $x:cscl_cond) => do `(¬ $(← cond c x))
  | `(cscl_cond| at $r:ident $v:cscl_value) => do
    let some t := c.time | throwError "[FAIL] code:no_at"
    `($(mkCIdent (← stateWord r)) $t $(← value c v))
  | `(cscl_cond| $a:ident $r:ident $b:ident) => do
    let n := (← fieldsOf c.thing).size
    `($(mkCIdent (← stateWord r)) $(← project c.self (← fieldAt c.thing a) n) $(← project c.self (← fieldAt c.thing b) n))
  | `(cscl_cond| $a:ident $[$r:ident]? $[$v:cscl_value]?) => do
    match r, v with
      | none, none => `($(mkCIdent (← known a)) $(c.self))
      | none, some v => `($(mkCIdent (← known a)) $(c.self) $(← value c v))
      | some r, some v => do
        let fs ← fieldsOf c.thing
        `($(mkCIdent (← known r)) $(← project c.self (← fieldAt c.thing a) fs.size) $(← value c v))
      | some r, none => do
        let fs ← fieldsOf c.thing
        `($(mkCIdent (← stateWord r)) $(← project c.self (← fieldAt c.thing a) fs.size))
  | _ => throwUnsupportedSyntax

def conds (c : Ctx) (cs : Array (TSyntax `cscl_cond)) : CommandElabM Term := do conj (← cs.toList.mapM (cond c))

/-- What is not named stays as it was. -/
def puts (c : Ctx) (ps : Array (TSyntax `cscl_put)) : CommandElabM Term := do
  let fs ← fieldsOf c.thing
  let mut vs ← (List.range fs.size).mapM fun i => project c.self i fs.size
  for p in ps do
    let (i, v) ← match p with
      | `(cscl_put| $f:ident + $n:num) => do
        let i ← fieldAt c.thing f
        pure (i, ← `($(← project c.self i fs.size) + $n))
      | `(cscl_put| $f:ident $g:ident + $n:num) => do
        pure (← fieldAt c.thing f, ← `($(← project c.self (← fieldAt c.thing g) fs.size) + $n))
      | `(cscl_put| $f:ident $g:ident $us:cscl_value*) => do
        if let some j := fs.findIdx? (·.name == (← known g)) then
          if us.isEmpty then pure (← fieldAt c.thing f, ← project c.self j fs.size) else throwErrorAt g "[FAIL] code:not_a_change / name:{g.getId}"
        else
          -- A part goes through a change of its own.
          let i ← fieldAt c.thing f
          let args ← us.mapM (value c)
          let part ← project c.self i fs.size
          let g' ← known g
          if (← getConstInfo g').type.getForallBody.isProp then throwErrorAt g "[FAIL] code:wrong_side / name:{g'} / expected:transition"
          pure (i, ← `($(mkCIdent g') $part $args*))
      | `(cscl_put| $f:ident $v:cscl_value) => pure (← fieldAt c.thing f, ← value c v)
      | _ => throwUnsupportedSyntax
    vs := vs.set i v
  let r := vs.reverse
  r.tail.foldlM (fun b a => `(($a, $b))) r.head!

/-- The places of a change or a question: the thing, what is given, the time. -/
def places (a : Name) (w t : Option Ident) : CommandElabM (Ctx × Array Ident × Array Term) := do
  let x := mkIdent `a; let y := mkIdent `w; let z := mkIdent `t
  let mut xs := #[x]; let mut ts := #[← about a]
  if let some w := w then xs := xs.push y; ts := ts.push (← about (← known w))
  if let some t := t then xs := xs.push z; ts := ts.push (← about (← known t))
  return ({ thing := a, self := x, word := w.map fun _ => y, time := t.map fun _ => z }, xs, ts)

/-- The statements of a file, with the line of each. -/
def parse (path : String) : CommandElabM (Array (Syntax × Nat)) := do
  let text ← IO.FS.readFile path
  let ictx := Parser.mkInputContext text path
  let st := fileParser.run ictx { env := ← getEnv, options := {} } tokens (Parser.mkParserState text)
  if st.hasError then throwError "[FAIL] code:not_cscl / {st.toErrorMsg ictx}"
  unless ictx.atEnd st.pos do
    let q := ictx.fileMap.toPosition st.pos
    throwError "[FAIL] code:not_cscl / line:{q.line} / column:{q.column}"
  return st.stxStack.back.getArgs.map fun s => (s, (ictx.fileMap.toPosition (s.getPos?.getD 0)).line)

/-- A concept or a relation: its command writes the Lean; what is emitted is the same term. -/
def conceptStmt (c : Syntax) : CommandElabM Unit := do
  elabCommand c
  let n : Ident := ⟨c.getArg 1⟩
  let name ← fresh n
  if (words.getState (← getEnv)).contains name then
    let b : Book := entries.getState (← getEnv)
    if let some (g, ds) := b.form? name then
      let body ← conTerm g ds (← `(x)) 1
      emit (← `(@[word] def $n := fun x => $body))
    decider name

def binders (xs : Array Ident) (ts : Array Term) : CommandElabM (TSyntaxArray ``Lean.Parser.Term.bracketedBinder) :=
  (xs.zip ts).mapM fun (x, t) => `(Lean.Parser.Term.bracketedBinderF| ($x : $t))

mutual
partial def source (path : String) : CommandElabM Unit := do
  for (s, l) in ← parse path do
    try stmt ⟨s⟩ catch e => logError m!"line:{l} / {e.toMessageData}"

partial def stmt (stx : TSyntax `cscl_stmt) : CommandElabM Unit := do
  let first := stx.raw.getArg 0
  if first.getKind == ``conceptCmd then return ← conceptStmt first
  if first.getKind == ``relationCmd then return ← elabCommand first
  match stx with
  | `(cscl_stmt| thing $n:ident $s:str has $fs:fieldDecl,*) => do
    let name ← fresh n
    let decl ← fs.getElems.mapM fun f => match f with
      | `(fieldDecl| $f:ident $s:str $g:ident) => do return (f, s.getString, ← known g)
      | _ => throwUnsupportedSyntax
    let ts ← decl.mapM fun (_, _, g) => about g
    let r := ts.toList.reverse
    let ty ← r.tail.foldlM (fun b a => `($a × $b)) r.head!
    let x := mkIdent `a
    let body ← conj (← decl.toList.zipIdx.mapM fun ((_, _, g), i) => do `($(mkCIdent g) $(← project x i decl.size)))
    newText name [s.getString]
    made { name, text := some (.noun s.getString) } (← `(@[word] def $n : $ty → Prop := fun $x => $body))
    for ((f, s, _), i) in decl.zipIdx do
      let holds := s!"を{s}とする"; let fails := s!"も{s}としない"
      newText (← fresh f) [holds, fails]
      let y := mkIdent `v
      made { name := ← fresh f, text := some (.relation holds fails none) }
        (← `(@[word] def $f : $ty → $(ts[i]!) → Prop := fun $x $y => $y = $(← project x i decl.size)))
      decider (← fresh f)
    modifyEnv (things.addEntry · (name, ← decl.mapM fun (f, _, g) => return ⟨← fresh f, g⟩))
  | `(cscl_stmt| change $n:ident of $a:ident $[by $w:ident]? $[at $t:ident]? $[when $cs,*]? then $ps,* $[else $qs,*]?) => do
    let a ← known a
    let (c, xs, ts) ← places a w t
    let rest ← match qs with | some qs => puts c qs.getElems | none => pure c.self
    let bs ← binders xs ts
    let (ty, yes) := (← about a, ← puts c ps.getElems)
    let body ← match cs with
      | some cs => do `(if $(← conds c cs.getElems) then $yes else $rest)
      | none => pure yes
    let d ← `(@[word] def $n $bs:bracketedBinder* : $ty := $body)
    made { name := ← fresh n } d
  | `(cscl_stmt| ask $n:ident of $a:ident $[by $w:ident]? $[at $t:ident]? when $cs,*) => do
    let a ← known a
    let (c, xs, ts) ← places a w t
    let bs ← binders xs ts
    let body ← conds c cs.getElems
    made { name := ← fresh n } (← `(@[word] def $n $bs:bracketedBinder* : Prop := $body))
    decider (← fresh n)
  | `(cscl_stmt| claim $f:ident of $p:ident gives $[no%$q]? $r:ident) => do
    let (f', p, r') := (← known f, ← known p, ← known r)
    let ws ← allWords
    let k := (← getConstInfo f').type.getForallBinderNames.length
    let xs := (List.range k).toArray.map fun i => mkIdent (.mkSimple s!"x{i}")
    let res ← `($(mkCIdent r') ($(mkCIdent f') $xs*))
    let res ← if q.isSome then `(¬ $res) else pure res
    let h := mkIdent `h
    let goal ← xs.foldrM (fun x b => `(∀ $x:ident, $b)) (← `($(mkCIdent p) $(xs[0]!) → $res))
    let c ← `(example : $goal := by
      intro $xs* $h
      simp [$[$ws:ident],*] at $h ⊢ <;> grind)
    if ← attempt c then
      emit c
      if ← neverHolds { name := p } then
        return ← logWarning m!"[WARN] claim:{f.getId} / of:{p.getString!} / code:holds_of_nothing"
      logInfo m!"[OK] claim:{f.getId} / of:{p.getString!} / gives:{if q.isSome then "no " else ""}{r.getId}"
    else throwErrorAt f "[FAIL] claim:{f.getId} / of:{p.getString!} / gives:{if q.isSome then "no " else ""}{r.getId} / code:not_proved"
  | `(cscl_stmt| claim $f:ident beside $g:ident of $a:ident) => do
    -- Two changes may run at one time when either order gives the same.
    let (f', g', a') := (← known f, ← known g, ← known a)
    let n (c : Name) : CommandElabM Nat := return (← getConstInfo c).type.getForallBinderNames.length
    let x := mkIdent `a
    let vars (p : String) (k : Nat) := (List.range (k - 1)).toArray.map fun i => mkIdent (.mkSimple s!"{p}{i}")
    let ys := vars "y" (← n f'); let zs := vars "z" (← n g')
    let one ← `($(mkCIdent g') ($(mkCIdent f') $x $ys*) $zs*)
    let two ← `($(mkCIdent f') ($(mkCIdent g') $x $zs*) $ys*)
    let goal ← (#[x] ++ ys ++ zs).foldrM (fun x b => `(∀ $x:ident, $b)) (← `($(mkCIdent a') $x → $one = $two))
    let ws ← allWords
    let c ← `(example : $goal := by
      intros
      simp [$[$ws:ident],*] <;> grind)
    if ← attempt c then
      emit c
      logInfo m!"[OK] claim:{f.getId} / beside:{g.getId} / of:{a.getId}"
    else throwErrorAt f "[FAIL] claim:{f.getId} / beside:{g.getId} / of:{a.getId} / code:not_proved"
  | `(cscl_stmt| run $a:ident with $vs:fieldValue,* do $ds,*) => do
    let a ← known a
    let fs ← fieldsOf a
    let mut given' : Array (Option Term) := fs.map fun _ => none
    for v in vs.getElems do
      match v with
      | `(fieldValue| $f:ident $n:num) => given' := given'.set! (← fieldAt a f) (some (← `($n)))
      | `(fieldValue| $f:ident $s:str) => given' := given'.set! (← fieldAt a f) (some (← `($s)))
      | _ => throwUnsupportedSyntax
    let all ← (given'.toList.zip fs.toList).mapM fun (v, f) => match v with
      | some v => return v
      | none => throwError "[FAIL] code:field_missing / name:{f.name}"
    let r := all.reverse
    let mut now ← r.tail.foldlM (fun b a => `(($a, $b))) r.head!
    let mut acts : Array Term := #[]
    -- The concepts about this thing, to say after each step which of them hold.
    let ty := (← getConstInfo a).type.bindingDomain!
    let env ← getEnv
    let b : Book := entries.getState env
    let states := b.filter fun e => e.form.isSome && match env.find? e.name with
      | some i => i.type.isForall && i.type.bindingDomain! == ty
      | none => false
    for d in ds.getElems do
      match d with
      | `(cscl_do| $f:ident $[$w:str]? $[at $t:num]?) => do
        let f' ← known f
        let mut args : Array Term := #[now]
        if let some w := w then args := args.push (← `($w))
        if let some t := t then args := args.push (← `($t))
        let call ← `($(mkCIdent f') $args*)
        let says := s!"step:{f.getId}{(w.map fun w => s!" / by:\"{w.getString}\"").getD ""}{(t.map fun t => s!" / at:{t.getNat}").getD ""}"
        if (← getConstInfo f').type.getForallBody.isProp then
          acts := acts.push (← `(s!"[{if $call then "OK" else "NO"}] {$(quote says)}"))
        else
          now := call
          let vals ← fs.toList.zipIdx.mapM fun (f, i) => do `(s!" / {$(quote f.name.getString!)}:{$(← project now i fs.size)}")
          let vals := vals.toArray
          let parts ← states.mapM fun e => `(s!" / {$(quote e.name.getString!)}:{decide ($(mkCIdent e.name) $now)}")
          acts := acts.push (← `("[STEP] " ++ $(quote says) ++ String.join [$(vals ++ parts),*]))
      | _ => throwUnsupportedSyntax
    let c ← `(#eval IO.println ("\n".intercalate [$acts,*]))
    elabCommand c
    emit c
  | `(cscl_stmt| change $n:ident of $a:ident does $fs:ident,*) => do
    let a ← known a
    let x := mkIdent `a
    let mut now : Term := x
    let mut hex := some ""
    let known' := codes.getState (← getEnv)
    for f in fs.getElems do
      let f' ← known f
      if (← getConstInfo f').type.getForallBody.isProp then throwErrorAt f "[FAIL] code:wrong_side / name:{f'} / expected:transition"
      now ← `($(mkCIdent f') $now)
      hex := do return (← hex) ++ (← known'.find? (·.1 == f')).2
    made { name := ← fresh n } (← `(@[word] def $n ($x : $(← about a)) : $(← about a) := $now))
    if let some h := hex then modifyEnv (codes.addEntry · (← fresh n, h))
  | `(cscl_stmt| code $n:ident $s:str) => do
    let n ← known n
    modifyEnv (codes.addEntry · (n, s.getString.replace " " ""))
  | `(cscl_stmt| use $s:str as $n:ident) => do
    let open' ← `(namespace $n)
    let close ← `(end $n)
    elabCommand open'; emit open'
    source s.getString
    elabCommand close; emit close
  | `(cscl_stmt| read $a:ident as $b:ident through $r:ident with $ps,*) => do
    let (a, b, r) := (← known a, ← known b, ← stateWord r)
    let parts ← ps.getElems.mapM fun p => do
      let q := p.raw
      let into ← fieldAt b ⟨q.getArg 1⟩
      let f := q.getArg 0
      if f.isIdent then return (some (← fieldAt a ⟨f⟩), false, into) else return (none, (f.reprint.getD "").trimAscii == "at", into)
    for (f, i) in (← fieldsOf a).zipIdx do
      unless parts.any (·.1 == some i) do throwError "[FAIL] code:part_not_read / name:{f.name}"
    modifyEnv (reads.addEntry · ⟨a, b, r, parts⟩)
  | `(cscl_stmt| claim $f:ident as $g:ident $[when $cs,*]?) => do
    let (f', g') := (← known f, ← known g)
    let ty (n : Name) : CommandElabM Expr := return (← getConstInfo n).type.bindingDomain!
    let some r ← (reads.getState (← getEnv)).findM? fun r => return (← ty r.thing) == (← ty f') && (← ty r.into) == (← ty g')
      | throwError "[FAIL] code:no_reading / of:{f'} / as:{g'}"
    let x := mkIdent `a; let w := mkIdent `w; let t := mkIdent `t; let s := mkIdent `s
    let names := (← getConstInfo f').type.getForallBinderNames
    let args := names.toArray.map fun n => if n == `w then w else if n == `t then t else x
    let c : Ctx := { thing := r.thing, self := x, word := if names.contains `w then some w else none, time := if names.contains `t then some t else none }
    let (n, m) := ((← fieldsOf r.thing).size, (← fieldsOf r.into).size)
    let read (up down : Term) (all : Bool) : CommandElabM Term := do
      conj (← (r.parts.toList.filter fun (i, isAt, _) => i.isSome || (all && names.contains (if isAt then `t else `w))).mapM fun (i, isAt, j) => do
        let u : Term ← match i with | some i => project up i n | none => pure (if isAt then t else w)
        `($(mkCIdent r.through) $(← project down j m) $u))
    let hyp ← read x s true
    let res ← read (← `(($(mkCIdent f') $args*))) (← `(($(mkCIdent g') $s))) false
    let body ← match cs with
      | some cs => do `($hyp → $(← conds c cs.getElems) → $res)
      | none => `($hyp → $res)
    let goal ← (args.push s).foldrM (fun x b => `(∀ $x:ident, $b)) body
    let env ← getEnv
    let all := words.getState env
    let ws := (reach env all f' ++ reach env all g').toArray ++ #[f', g', r.through]
    let ws := (ws ++ all.filter fun n => n.getPrefix == r.through.getPrefix || n.getPrefix == `Cscl).toList.eraseDups.toArray.map (mkCIdent ·)
    let k ← `(example : $goal := by
      intros
      simp only [$[$ws:ident],*] at *
      cscl_read)
    if ← attempt k then
      emit k
      let hex := ((codes.getState env).find? (·.1 == g')).map (·.2)
      logInfo m!"[OK] claim:{f.getId} / as:{g.getId}{(hex.map (" / code:" ++ ·)).getD ""}"
    else throwErrorAt f "[FAIL] claim:{f.getId} / as:{g.getId} / code:not_proved"
  | _ => throwUnsupportedSyntax
end

/-! ## Reading a file -/

syntax (name := fileCmd) "#cscl " str (&" to " str)? : command

@[command_elab fileCmd] def elabFile : CommandElab
  | `(#cscl $p:str $[to $o:str]?) => do
    let env ← getEnv
    emitted.set #[]
    withRef p <| source p.getString
    if let some o := o then
      IO.FS.writeFile o.getString ("im" ++ "port Dict\n\nnamespace Cscl\n\nset_option linter.unusedSimpArgs false\n\n" ++ "\n\n".intercalate (← emitted.get).toList ++ "\n\nend Cscl\n")
    -- Every source starts from the dictionary alone, whatever was read before it.
    setEnv env
  | _ => throwUnsupportedSyntax

end Cscl
