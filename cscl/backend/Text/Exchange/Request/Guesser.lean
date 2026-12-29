import Text.Refusal.Garbler
import Text.Source.Namer
import Text.Sayer

/-! Takes a text that was written freely and gives the sentence of the notation it is, or the words that would have to be added. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- What the words that a statement makes say, without its names: to hold a comment against. -/
def readBack (s : Option Syntax) : CommandElabM String := do
  let some s := s | return ""
  let b : Book := entries.getState (← getEnv)
  let i := if (s.getArg 0).isIdent then s.getArg 0 else (s.getArg 0).getArg 0
  let has (n : Name) := n.getString! == i.getId.toString
  let told : Except String String → String := fun | .ok t => s!" / reads:{t}" | .error _ => ""
  if let some r := (records.getState (← getEnv)).find? (has ·.name) then return s!" / of:{i.getId}{told (b.say r.what)}"
  let some e := b.all.find? (has ·.name) | return s!" / of:{i.getId}"
  return s!" / of:{i.getId}{match e.form with | some (g, ds) => told (b.tell g ds) | none => ""}"

/-- The words of the notation for what a text says. -/
partial def sourceOf (sign : String → String) (b : Book) (t : Target) (here : Name := .anonymous) : String := match t with
  | .word n => match b.numeral? n with | some k => toString k | none => called n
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
  let nouns := b.all.toList.filterMap fun e => match e.text with | some (.noun t) => if (t.splitOn b.gap).length == 1 then some (e.name, t) else none | _ => none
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
    let book : Book := b ++ (s.flatMap (·.entries)).toArray ++ (if s.any (·.open') then #[{ name := gap, text := some (.noun "something") }] else #[] : Array Entry)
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
      -- In the order a source has them: what is taken in stands at its front, and what goes between things after them.
      let made := ((s.filter fun x => x.kind.isNone && !x.verb) ++ (s.filter fun x => x.kind.isNone && x.verb) ++ s.filter (·.kind.isSome)).map fun x => if let some g := x.kind then s!"{x.name} {eq} {g.said} \{ ? }" else if !x.verb then s!"{x.name} {eq} object" else
        let e := ((endsIn book x.name t []).head?).getD ("?", "?")
        s!"{x.name} {eq} morphism({e.1}, {e.2})"
      -- What is there already between the same two: the new one has to differ from each.
      let like := (s.filter (·.verb)).flatMap fun x => match (endsIn book x.name t []).head? with
        | some e => b.all.toList.filterMap fun y => match y.ends with
          | some (g, h) => if (g.getString!, h.getString!) == e then some y.name.getString! else none
          | none => none
        | none => []
      let missing := (s.filter (·.open')).length
      found := found ++ [(missing, s!"\{add:[{", ".intercalate made}] / dictionary:[{", ".intercalate (s.map (·.line))}] / differs_from:[{", ".intercalate like.eraseDups}] / source:\"{source book t}\"}")]
  let least := (found.map (·.1)).foldl min 9
  return ((found.filter (·.1 == least)).map (·.2)).eraseDups

/-- The noun of a word, as the dictionary has it. -/
def _root_.Cscl.Book.nameOf (b : Book) (n : Name) : String := match (b.entry? n).bind (·.text) with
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
      if let some k := b.all.find? fun e => match e.text with | some (.noun t) => t == n | _ => false then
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
    let known := b.all.toList.flatMap fun e => match e.text with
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

end Cscl
