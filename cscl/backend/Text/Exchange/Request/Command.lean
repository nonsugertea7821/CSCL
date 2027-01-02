import Text.Domain.Orderer
import Text.Domain.Renamer
import Evidence.Model.Observer
import Text.Exchange.Request.Explainer
import Text.Exchange.Request.Inductor
import Text.Refusal.Breaker
import Text.Refusal.Mirror
import Text.Exchange.Request.Asker
import Text.Exchange.Request.Guesser
import Text.Exchange.Request.Reconciler
import Text.Exchange.Request.Shower
import Text.Exchange.Request.Writer
import Text.Exchange.Request.Certifier

/-! `#shape`: takes what is asked for on the line of a command and has the other parts do it.

Asking is no part of the notation: it is a transition, from a question to an answer with its proof. `ask` holds its place until the notation of
transitions is there. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- What a word is in the end a species of. -/
partial def Book.genusOf (b : Book) (n : Name) : Name := ((b.form? n).map (·.1)).elim n fun g => if g == n then n else b.genusOf g

/-- By which morphisms the bytes of a thing are told, as they are declared and as the laws have them; no name of them is known here. A byte is what is of
the thing and of which one leads to the next. It has one place and one value, and the place is the one that no two bytes share. What is told of these is
given in this order: to what it is a part of, its place, its value, the next one; then what leads from each thing of another domain to one byte. Where
they are not told apart by that, it is told which, and what was found. -/
def Book.bytesTold (b : Book) (facts : Array Record) (w : Name) : Except (String × List Name) (Array Name) := do
  let whole := b.genusOf w
  let all := b.all.toList.filterMap fun e => e.ends.map fun (x, y) => (e.name, x, y)
  let own := all.filter (·.1.getPrefix == whole.getPrefix)
  let one (what : String) (l : List Name) : Except (String × List Name) Name := match l.eraseDups with | [n] => .ok n | l => .error (what, l)
  let inward := own.filter fun (_, x, y) => y == whole && own.any fun (_, u, v) => u == x && v == x
  let has ← one "part" (inward.map (·.1))
  let byte ← one "byte" (inward.map (·.2.1))
  let next ← one "next" ((own.filter fun (_, x, y) => x == byte && y == byte).map (·.1))
  -- A law of all things of a kind that so many of them are there.
  let counted (of : Name) (q : Quant) (r : Name) (turned : Bool) : Bool := facts.any fun f => !f.what.norm && match f.what.subject with
    | .word s => s == of && (b.flat f.what.says).2.any fun (.mk q' r' t _) => q' == q && r' == r && t == turned
    | _ => false
  let told := own.filter fun (r, x, y) => x == byte && y.getPrefix != whole.getPrefix && counted byte (.just 1) r false
  let (places, values) := told.partition fun (r, _, y) => counted y (.most 1) r true
  let (at', worth) := (← one "place" (places.map (·.1)), ← one "value" (values.map (·.1)))
  let starting := all.filter fun (r, x, y) => y == byte && x.getPrefix != whole.getPrefix && counted x (.just 1) r false
  return #[has, at', worth, next] ++ (starting.map (·.1)).toArray

/-- Read sources, one after the other; list the records that fall under a word; then look for a proof of each sentence asked, or of its denial. -/
syntax (name := shapeCmd) "#shape " str,+ " in " str,+ (" first " num (&" models " str)?)? (&" show")? (" list " ident,+)? (&" reconcile " ident)? (" ask " str,+)? (" fit " str,+)? (&" review")? (" why " str,+)?
  (" hear " str,+)? (" write " ident " to " str)? (&" faulty")? (&" staged")? (&" laws")? (&" settle")? : command

/-- Holds where the cases of the checks stand against the layout. -/
elab "#cases " cs:str,+ &" of " ds:str,+ : command =>
  casesPlaced (cs.getElems.map (·.getString)) (ds.getElems.map (·.getString))

/-- Holds where the domains that describe the language stand against the layout; first those whose laws are held against facts. -/
elab "#shelves " cs:str,* &" beside " ds:str,* : command =>
  shelvesHeld ((cs.getElems.map (true, ·.getString)) ++ ds.getElems.map (false, ·.getString))

/-- Holds what was seen, as it stands in a file, against the norms in a directory. -/
elab "#facts " f:str " by " d:str : command => do
  factsHeld d.getString ((← IO.FS.lines f.getString).filter (!·.isEmpty))

/-- Holds the examples that stand in a file, each on a line, against the laws in a directory. -/
elab "#examples " f:str " by " d:str : command => do
  let lines := (← IO.FS.lines f.getString).filter (!·.isEmpty)
  let (book, rules) ← normsAt d.getString
  let started ← allocations
  examplesHeld d.getString book rules lines
  logInfo m!"[COST] of:examples / allocations:{(← allocations) - started} / words:{rules.size}"

/-- Holds the laws that stand in a file, each on a line, against the norms in a directory. -/
elab "#renamings " f:str " by " d:str : command => do
  renamingsHeld d.getString ((← IO.FS.lines f.getString).filter (!·.isEmpty))

@[command_elab shapeCmd] def elabShape : CommandElab
  | `(#shape $ps,* in $ls':str,* $[first $upto $[models $store]?]? $[show%$shown]? $[list $ls,*]? $[reconcile $rc]? $[ask $qs,*]? $[fit $fs,*]? $[review%$review]? $[why $ys,*]? $[hear $hs,*]? $[write $w to $o]? $[faulty%$faulty]? $[staged%$staged]? $[laws%$laws]? $[settle%$settle]?) => do
    let started ← allocations
    let env ← getEnv
    let space ← getCurrNamespace
    let p : TSyntax `str := ps.getElems.back!
    let d : TSyntax `str := ls'.getElems[0]!
    -- One directory is a domain; the ones it needs are read with it. `d` is then the language of the dictionaries.
    let domains : Option (Array Domain) ← withRef p do domainsAt (← sign "names") p.getString
    let domains : Option (Array Domain) := match upto with | some n => domains.map fun ds => ds.extract 0 n.getNat | none => domains
    takeUpCases
    let store : Option System.FilePath := (store.bind id).map fun s => .mk s.getString
    if let some f := store then deserializeModels f
    let before := kept.getState (← getEnv)
    for x in domains.getD #[] do
      if let some (_, m, _) := before.find? (·.1 == x.name) then
        unless m == (← contentHash x d.getString) do throwErrorAt p "[FAIL] domain:{x.name} / code:changed_since"
    let sources : Array (Name × String × Array (String × String)) ← match domains with
      | some ds => pure (ds.map fun d => (space ++ .mkSimple d.name, d.name, d.files))
      | none => ps.getElems.mapM fun p => return (space, p.getString, #[(p.getString, ← IO.FS.readFile p.getString)])
    let rules ← if let some r := (laidDownFor.getState (← getEnv))[0]? then pure (some r) else
      if sources.size > 1 || upto.isSome then some <$> withRef d layout else pure none
    if let some r := rules then if upto.isSome && before.isEmpty then modifyEnv (laidDownFor.addEntry · r)
    match domains with
      | some ds => for x in ds do unless before.any (·.1 == x.name) do dictionary (lexiconOf x d.getString) (.mkSimple x.name)
      | none => for l in ls'.getElems do dictionary l.getString
    let mut files : Array Source := #[]
    let mut twice := false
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
            try withRef p <| shape' s (stmts.map (·.1)) catch e => logErrorAt p m!"{file}line:{l} / {e.toMessageData}"
          for (names, l) in ← lateImports (stmts.map fun (s, l) => (s, l)) do
            logErrorAt p m!"{file}line:{l} / [FAIL] code:import_after_own / names:[{names}] / wanted:front_of_file"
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
        twice := true
        layDown
      let env ← getEnv
      let s : Source := ⟨name, (declared.getState env).extract before.1, ((records.getState env).extract before.2).map (·.name)⟩
      files := files.push s
      if let some x := (domains.getD #[]).find? (·.name == name) then
        let m ← contentHash x d.getString
        modifyEnv (kept.addEntry · (name, m, s))
    if upto.isSome then
      layDownCases
      if let (some f, some s) := (store, files.back?) then serializeModels f s.claims
      if let some s := files.back? then logInfoAt p m!"[COST] of:domain:{s.name} / allocations:{(← allocations) - started} / words:{(words.getState (← getEnv)).size}"
      return
    let laid ← match rules with
      | some (b, rs) => do
        let settled := (domains.getD #[]).any (·.settling)
        let ways ← if settled then waysOf (← placesOf (System.FilePath.mk ((p.getString.dropEndWhile (· == '/')).toString))).2 ((domains.getD #[]).map (·.name)) else pure #[]
        some <$> withRef p (laidOut files b rs space (fun n => (domains.getD #[]).find? (·.name == n) >>= (·.library)) (fun n => ((domains.getD #[]).find? (·.name == n)).elim #[] (·.classified))
        (fun n => (domains.getD #[]).any fun d => d.name == n && d.inner) (fun n => (domains.getD #[]).any fun d => d.name == n && d.settling) ways)
      | none => pure none
    if let some l := laid then
      for (c, f, far, i) in l.claims do
        for r in l.rules do
          if r.what.all && l.is r.what.subject i && l.is r.what.says i == r.what.denied then
            logErrorAt p m!"[FAIL] file:{f} / of:{c.said} / code:norm_not_met / norm:{r.name.said} / spans:[{", ".intercalate far.toList}]"
      for (n, on, i) in l.domains do
        for r in l.rules do
          if r.what.all && l.is r.what.subject i && l.is r.what.says i == r.what.denied then
            logErrorAt p m!"[FAIL] domain:{n} / code:norm_not_met / norm:{r.name.said} / rests_on:[{", ".intercalate on.toList}]"
      unless l.idle.isEmpty do logInfoAt p m!"[INFO] idle:[{", ".intercalate (l.idle.map (·.said)).toList}] / code:no_law_speaks_of"
      for (n, ways) in l.unchosen do logInfoAt p m!"[INFO] domain:{n} / chosen:none / one_of:[{", ".intercalate ways.toList}]"
      for (m, f, ends, i) in l.relations do
        for r in l.rules do
          if r.what.all && l.is r.what.subject i && l.is r.what.says i == r.what.denied then
            logErrorAt p m!"[FAIL] file:{f} / of:{m.said} / code:norm_not_met / norm:{r.name.said} / between:[{", ".intercalate (ends.map (·.said)).toList}]"
      for (n, on, i) in l.libraries do
        for r in l.rules do
          if r.what.all && l.is r.what.subject i && l.is r.what.says i == r.what.denied then
            logErrorAt p m!"[FAIL] library:{n} / code:norm_not_met / norm:{r.name.said} / supplies:[{", ".intercalate on.toList}]"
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
    -- What the records of this kind say is to hold together, though each only speaks of it.
    if let some k := rc then
      let c := Target.word (← known k)
      let of := (spoken.getState (← getEnv)).filter fun (n, _) => m.meets (.word n) c
      let mut unsettled := #[]
      -- That something is not as it must be is no clash: what must be is held against what must be, and what is against what is.
      for norm in [true, false] do
        let (clashes, left) ← withRef k <| reconcile ((of.filter (·.2.norm == norm)).map fun (n, s) => { name := n, what := { s with norm := false } })
        for l in clashes do logErrorAt k m!"[FAIL] of:{k.getId} / code:clashes / between:{names l}"
        unsettled := unsettled ++ left
      logInfo m!"[INFO] of:{k.getId} / reconciled:{of.size} / unsettled:{names unsettled}"
    let (e, ws) := (← getEnv, (entries.getState (← getEnv) : Book).withoutNumerals (words.getState (← getEnv)))
    let most (f : Name → Nat) : Nat × String := ws.foldl (fun m w => if f w > m.1 then (f w, w.said) else m) (0, "")
    let (u, r) := (most fun w => (atOnce e ws w).size, most fun w => (reach e ws w).size)
    logInfo m!"[INFO] uses:{u.1} / limit:{usesLimit} / of:{u.2} / reaches:{r.1} / limit:{reachLimit} / of:{r.2}"
    -- What is taken for granted: nothing it is said of is of the domain that says it, and it does not follow.
    let supposing ← do
      let (b, given) : Book × Array Name := (entries.getState (← getEnv), following.getState (← getEnv))
      let between : Std.HashSet Name := match laid with
        | some l => match l.book.entry? (space ++ `interpretation) with
          | some reading => .ofArray (l.claims.filterMap fun (c, _, _, i) => if l.is (.word reading.name) i then some c else none)
          | none => {}
        | none => {}
      let taken := ((records.getState (← getEnv)).filter (!·.what.norm)).filter fun r => b.ofOthers r.name.getPrefix (between.contains r.name) r.what && !given.contains r.name
      pure (if taken.isEmpty then "" else s!" / assumptions:{names taken}")
    -- That no contradiction was found says little; a case in which all that is claimed holds, and is about something, says there is none.
    let facts := (records.getState (← getEnv)).filter (!·.what.norm)
    unless facts.isEmpty do
      let there (w : FiniteModel) := facts.toList.mapM fun r => do return Constraint.or (← (w.things r.what.subject).mapM (w.fits r.what.subject))
      let b : Book := entries.getState (← getEnv)
      -- One small case for each of them settles it. One case of all of them at once grows with all, so it is looked for only where that does not.
      let found ← if ← b.satisfiableByParts facts then pure "yes" else match FiniteModel.find b (facts.map (·.what)) there [] with
        | some (n, _) => pure s!"yes / size:{n}"
        | none => if b.satisfiable facts then pure "yes" else
          -- Of which no case was found, taken for itself: there the others may leave no room.
          let none' := facts.filter fun r => !b.anyNumber r.what.subject && (b.modelFor facts r.what.subject (b.toldByLaws r.name facts)).isNone
          pure s!"unknown / no_case_of:{names none'}"
      logInfo m!"[INFO] facts:{facts.size} / hold_together:{found}{if w.isSome then "" else supposing}"
    let asked : Array (TSyntax `str) := (qs.map (·.getElems)).getD #[]
    for q in asked do
      for (s, _) in ← readSigned q.getString "ask" `shape_said do
        try withRef q <| do question (← shapeSaid s) catch e => logErrorAt q e.toMessageData
    -- What was seen: is there a case of it in which all that is claimed holds?
    let seen : Array (TSyntax `str) := (fs.map (·.getElems)).getD #[]
    let left ← IO.mkRef refutingAtMost.2
    let mut refused : Array (Nat × Statement) := #[]
    let mut tried : Array Name := #[]
    -- A number that is written is a word from then on: all is read before it is laid out what the words stand for.
    let mut count := 0
    let mut read' : Array (TSyntax `str × Nat × Statement) := #[]
    for f in seen do
      for (s, _) in ← readSigned f.getString "fit" `shape_said do
        count := count + 1
        try read' := read'.push (f, count, ← withRef f (shapeSaid s)) catch e => logErrorAt f e.toMessageData
    let b : Book := entries.getState (← getEnv)
    let mut observer := b.observer facts
    for (f, place, s) in read' do
      let (found, next) := observer.fits s
      observer := next
      let observed := next
      try (refused, tried) ← withRef f <| do
        let text := match b.say s with | .ok t => t | .error m => m
        let whole := b.seen s
        if found then logInfo m!"[OK] fits:\"{text}\""; return (refused, tried)
        else
          let broken := observed.breaks s
          -- The domain in which numbers are written is no other one to speak of. Where only its laws do not hold in the case that comes nearest, it is
          -- held against the first of the others without which there is one. How many there can be is seldom what was meant: that is asked last.
          -- Of many that are only counted, no one asks what each is held against: to try all laws for each would grow with both.
          let writing := (b.all.filterMap (b.numeralsOf ·.name)).map (·.rests.getPrefix)
          let (limits, own) := (facts.filter fun r => !writing.contains r.name.getPrefix).partition fun r => (b.flat r.what.says).2.any fun (.mk q ..) => q.bounds.2.isSome
          let others := own ++ limits
          let (ns, itself) := match broken with | some (ns, itself, _) => (ns, itself) | none => ([], false)
          let named := ns.filter fun n => !writing.contains n.getPrefix
          let named := if !named.isEmpty || (ns.isEmpty && itself) then named else if review.isNone && 1 < seen.size then ns else
            match others.find? fun r => b.fits (facts.filter (·.name != r.name)) s with | some r => [r.name] | none => ns
          let told := named.map (fun (n : Name) => n.said) ++ if itself then ["itself"] else []
          let against := if told.isEmpty then "" else s!" / against:[{", ".intercalate told}]"
          -- That none was found is told apart from that there is none: the second is proved.
          let proof ← refutation left facts whole
          let told := match proof with | some rs => s!"no_case{against} / proved_by:{names rs}" | none => s!"no_case_found{against}"
          logErrorAt f m!"[FAIL] fits:\"{text}\" / code:{told}"
          return (refused.push (place, s), tried ++ named.toArray)
      catch e => logErrorAt f e.toMessageData
    -- What passes without an interpretation, of what was refused: that needs it to be shut out, maybe with others. Where nothing does, it is held against nothing.
    if review.isSome then
      let env ← getEnv
      let b : Book := entries.getState env
      let some l := laid | throwErrorAt p "[FAIL] code:one_source_only / of:review"
      let some reading := l.book.entry? (space ++ `interpretation) | throwErrorAt p "[FAIL] file:layout.cscl / code:no_word / wanted:interpretation"
      let across := facts.filter fun r => l.claims.any fun (c, _, _, i) => c == r.name && l.is (.word reading.name) i
      let tasks ← across.mapM fun r => return (r, ← refused.mapM fun (i, s) => return (i, ← meteredTask fun _ => b.fits (facts.filter (·.name != r.name)) s))
      for (r, shut) in tasks do
        if shut.any (·.2.get) then tried := tried.push r.name
        let shut := shut.filter (·.2.get) |>.map fun (i, _) => s!"seen_{i}"
        logInfo m!"[INFO] interpretation:{r.name.said} / passes_without:[{", ".intercalate shut.toList}]"
    -- What no observation that was told here has put to the test: each by its name if it is one's own, and by its domain if a library has it.
    -- What is observed is a program in its surroundings, so it is told of a configuration only: a domain by itself does not run.
    if let (some l, some ds, none, none) := (laid, domains, w, hs) then if ds.back?.any (·.settling) then
      let some reading := l.book.entry? (space ++ `interpretation) | throwErrorAt p "[FAIL] file:layout.cscl / code:no_word / wanted:interpretation"
      let left := l.claims.filter fun (c, _, _, i) => !tried.contains c && l.is (.word reading.name) i
      let last := (ds.back?.map (·.name)).getD ""
      let own (f : String) := f == last || (ds.find? (·.name == f)).any (·.library.isNone)
      let (mine, theirs) := left.partition fun (_, f, _, _) => own f
      let theirs := (theirs.map (·.2.1)).toList.eraseDups
      unless left.isEmpty do
        logInfo m!"[INFO] untested:[{", ".intercalate (mine.map (·.1.said)).toList}] / untested_in:[{", ".intercalate theirs}]"
    let whys : Array (TSyntax `str) := (ys.map (·.getElems)).getD #[]
    let mut found : Found := #[]
    for y in whys do
      for (s, _) in ← readSigned y.getString "why" `shape_said do
        try found ← withRef y <| do reasons (← shapeSaid s) found
        catch e => logErrorAt y e.toMessageData
    for h in (hs.map (·.getElems)).getD #[] do hearFreely h.getString
    if settle.isSome then if let some f := files.back? then withRef p <| settleNorms facts ((records.getState (← getEnv)).filter fun r => r.what.norm && f.claims.contains r.name)
    if laws.isSome then if let some f := files.back? then withRef p <| tellLaws (space ++ .mkSimple f.name)
    if let (some w, some o) := (w, o) then
      try
        if (← get).messages.hasErrors then throwError "[FAIL] word:{w.getId} / code:source_refused"
        let before ← allocations
        let b₀ : Book := entries.getState (← getEnv)
        let ms ← match b₀.bytesTold facts (← known w) with
          | .ok ms => pure ms
          | .error (what, l) => throwError "[FAIL] word:{w.getId} / code:no_bytes_told / of:{what} / found:[{", ".intercalate (l.map (·.said))}]"
        if staged.isSome then equivalenceCheck (← known w) ms[0]! ms[1]! ms[2]! else
        let (wanted, roles) := (← known w, some (ms[0]!, ms[1]!, ms[2]!))
        -- In stages first: that all laws hold is then seen by the kernel, part by part. What is not seen so, or not told, is looked at in one model of the whole.
        let inStages ← speculativelyStaged (← known w) ms[0]! ms[1]! ms[2]! ms[3]? fun model facts bytes => certify wanted model facts roles bytes
        let (bytes, model, facts) ← match inStages with
          | some (told, _) => pure told
          | none => bytesOf (← known w) ms[0]! ms[1]! ms[2]! ms[3]?
        let (granted, unborne, supposedAtOnce) ← grantedIn (← known w) ms[0]! ms[1]! ms[2]! facts model (ms.extract 4 ms.size) (inStages.elim #[] fun (_, _, _, _, stages) => stages)
        unless unborne.isEmpty do throwError "[FAIL] word:{w.getId} / code:not_borne_out / of:[{", ".intercalate (unborne.toList.map (·.said))}]"
        let allocated := (← allocations) - before - (inStages.elim 0 fun (_, _, _, spent, _) => spent)
        -- The kernel looks at all of it once more: only what it bears out is written.
        let (left, vacuous, atOnce) ← match inStages with
          | some (_, seen, _) => pure seen
          | none => certify (← known w) model facts roles bytes
        -- The theorems by which a law is what the kernel has run, in both directions.
        let borne := (← getEnv).constants.map₂.foldl (init := ({} : NameSet)) fun s n c =>
          if n.getPrefix != .anonymous && (`Cscl.Certified).isPrefixOf n && n.getString!.startsWith "law_" then (c.type.iff?.bind (·.1.constName?)).elim s s.insert else s
        let equated := (facts.filter fun f => borne.contains f.name).size
        if faulty.isSome then refusals (← known w) model facts (ms[0]!, ms[1]!, ms[2]!) bytes
        IO.FS.writeBinFile o.getString ⟨bytes.map (·.1.toUInt8)⟩
        let supposing := if granted.isEmpty then "" else s!" / assumptions:[{", ".intercalate (granted.toList.map (·.said))}]"
        let b : Book := entries.getState (← getEnv)
        let none' := b.unpromised (← known w)
        let without := if none'.isEmpty then "" else s!" / unclaimed:[{", ".intercalate (none'.map (·.said))}]"
        logInfo m!"[OK] word:{w.getId} / bytes:{bytes.size} / determined:yes{without}{supposing}"
        logInfo m!"[INFO] word:{w.getId} / allocations:{allocated}"
        let without := if left.isEmpty then "" else s!" / uncertified:[{", ".intercalate (left.toList.map (·.said))}]"
        logInfo m!"[INFO] word:{w.getId} / certified_laws:{facts.size - left.size} / equated:{equated} / vacuous:{vacuous.size}{without}"
        -- What the bytes rest on is found in models that are built as that of the bytes was.
        logInfo m!"[INFO] word:{w.getId} / evaluated_for:[bytes, assumptions, certified_laws] / bytes_at_once:[{inStages.elim bytes.size fun (_, _, most, _) => most}, {inStages.elim bytes.size fun (_, _, most, _) => max most supposedAtOnce}, {atOnce}] / divided_from:{2 * Decide.bytesAtOnce}"
        -- What the file rests on, for whoever gets it: the libraries, what is not promised, what is taken for granted, and what no one has tried.
        if let (some l, some ds) := (laid, domains) then
          let some reading := l.book.entry? (space ++ `interpretation) | throwError "[FAIL] file:layout.cscl / code:no_word / wanted:interpretation"
          let across := l.claims.filter fun (_, _, _, i) => l.is (.word reading.name) i
          let said (ns : List Name) : Json := toJson (ns.map (·.said))
          let laws := ds.filterMap fun d =>
            let of := across.filter (·.2.1 == d.name)
            if of.isEmpty then none else some (Json.mkObj [("domain", d.name), ("laws", said (of.map (·.1)).toList)])
          let rests := Json.mkObj [("definition", toString w.getId), ("dependencies", Json.arr (l.libraries.map fun (n, on, _) => Json.mkObj [("name", n), ("domains", toJson on)])),
            ("sources", toJson ((ds.filter (·.library.isNone)).map (·.name))), ("unclaimed", said none'), ("vacuous", said vacuous.toList), ("uncertified", said left.toList), ("assumptions", said granted.toList),
            ("interpretations", Json.arr laws)]
          logInfo m!"[MANIFEST] {rests.compress}"
      catch e => logErrorAt w e.toMessageData
    inside space
    let size := (words.getState (← getEnv)).size
    setEnv env
    let kind := if w.isSome then "write" else if settle.isSome then "settle" else if rc.isSome then (if twice then "reconcile_twice" else "reconcile") else if ys.isSome then "why" else if fs.isSome then "fit" else if qs.isSome then "ask" else if ls.isSome then "list" else if twice then "read_twice" else "read"
    logInfoAt p m!"[COST] of:{kind} / allocations:{(← allocations) - started} / words:{size}"
  | _ => throwUnsupportedSyntax

end Cscl
