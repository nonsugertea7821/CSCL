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
syntax ident " + " num : cscl_put
syntax ident ppSpace cscl_value : cscl_put
syntax ident ppSpace ident (ppSpace cscl_value)* : cscl_put
syntax ident (ppSpace str)? (" at " num)? : cscl_do

syntax conceptCmd : cscl_stmt
syntax relationCmd : cscl_stmt
syntax (name := thingStmt) &"thing " ident ppSpace str &" has " fieldDecl,+ : cscl_stmt
syntax (name := changeStmt) &"change " ident &" of " ident (" by " ident)? (" at " ident)?
  ppLine &"when " cscl_cond,+ ppLine " then " cscl_put,+ (ppLine " else " cscl_put,+)? : cscl_stmt
syntax (name := askStmt) &"ask " ident &" of " ident (" by " ident)? (" at " ident)? &" when " cscl_cond,+ : cscl_stmt
syntax (name := claimStmt) &"claim " ident &" of " ident &" gives " ("no ")? ident : cscl_stmt
syntax (name := besideStmt) &"claim " ident &" beside " ident &" of " ident : cscl_stmt
syntax (name := runStmt) &"run " ident " with " fieldValue,+ ppLine " do " cscl_do,+ : cscl_stmt

/-- The marks and reserved words of CSCL. Those of Lean are plain names here. -/
def tokens : Parser.TokenTable :=
  [",", "(", ")", "+", "no", "by", "at", "of", "then", "else", "do", "with", "from", "to", "is", "itself", "it", "least",
    "most", "other", "concept", "relation", "change", "turned", "when", "has", "gives", "beside"].foldl (fun t s => t.insert s s) {}

def fileParser : Parser.ParserFn :=
  Parser.andthenFn Parser.whitespace (Parser.manyFn (Parser.categoryParserFn `cscl_stmt))

/-! ## Turning statements into Lean -/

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

/-- Elaborate; on an error put the environment back. Says whether it went through. -/
def attempt (stx : TSyntax `command) : CommandElabM Bool := do
  let env ← getEnv
  let msgs := (← get).messages
  modify fun s => { s with messages := {} }
  try elabCommand stx catch e => logError e.toMessageData
  let ok := !(← get).messages.hasErrors
  modify fun s => { s with messages := msgs }
  unless ok do setEnv env
  return ok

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
      | `(cscl_put| $f:ident $g:ident $us:cscl_value*) => do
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

def stmt (stx : TSyntax `cscl_stmt) : CommandElabM Unit := do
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
  | `(cscl_stmt| change $n:ident of $a:ident $[by $w:ident]? $[at $t:ident]? when $cs,* then $ps,* $[else $qs,*]?) => do
    let a ← known a
    let (c, xs, ts) ← places a w t
    let rest ← match qs with | some qs => puts c qs.getElems | none => pure c.self
    let bs ← binders xs ts
    let (ty, i, yes) := (← about a, ← conds c cs.getElems, ← puts c ps.getElems)
    let d ← `(@[word] def $n $bs:bracketedBinder* : $ty := if $i then $yes else $rest)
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
  | _ => throwUnsupportedSyntax

/-! ## Reading a file -/

syntax (name := fileCmd) "#cscl " str (&" to " str)? : command

@[command_elab fileCmd] def elabFile : CommandElab
  | `(#cscl $p:str $[to $o:str]?) => do
    let text ← IO.FS.readFile p.getString
    let env ← getEnv
    let ictx := Parser.mkInputContext text p.getString
    let st := fileParser.run ictx { env, options := {} } tokens (Parser.mkParserState text)
    if st.hasError then throwError "[FAIL] code:not_cscl / {st.toErrorMsg ictx}"
    unless ictx.atEnd st.pos do
      let q := ictx.fileMap.toPosition st.pos
      throwError "[FAIL] code:not_cscl / line:{q.line} / column:{q.column}"
    emitted.set #[]
    for s in st.stxStack.back.getArgs do
      let q := ictx.fileMap.toPosition (s.getPos?.getD 0)
      try withRef p <| stmt ⟨s⟩ catch e => logErrorAt p m!"line:{q.line} / {e.toMessageData}"
    if let some o := o then
      IO.FS.writeFile o.getString ("im" ++ "port Dict\n\nnamespace Cscl\n\nset_option linter.unusedSimpArgs false\n\n" ++ "\n\n".intercalate (← emitted.get).toList ++ "\n\nend Cscl\n")
    -- Every source starts from the dictionary alone, whatever was read before it.
    setEnv env
  | _ => throwUnsupportedSyntax

end Cscl
