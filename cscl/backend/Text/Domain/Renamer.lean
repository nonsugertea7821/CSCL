import Text.Domain.Placer
import Evidence.Reason.Swapper
import Text.Word.Definer

/-! Takes the laws of the domains and tells which of them are those of another domain under a renaming, held against what `renaming.cscl` says. -/

set_option autoImplicit false

open Lean Elab Command

namespace Cscl

/-- One law with all its words written out: the words in it, the morphisms among them, and how it looks where all objects are alike, and all morphisms. -/
structure WrittenOut where
  name : Name
  subject : Target
  says : Target
  denied : Bool
  morphisms : List Name
  names : List Name := []
  shape : UInt64 := 0

/-! ## Laid down as text

The domains are read one by one, each by itself, so that the words of two need not be told apart: what is read of one is given as lines. -/

def Quant.toText : Quant → Json
  | .no => "no" | .least n => .arr #["least", n] | .most n => .arr #["most", n] | .just n => .arr #["just", n]
def Quant.ofText (j : Json) : Option Quant := match j with
  | .str "no" => Option.some .no
  | .arr #[.str k, n] => do
    let n ← n.getNat?.toOption
    match k with | "least" => Option.some (.least n) | "most" => Option.some (.most n) | "just" => Option.some (.just n) | _ => none
  | _ => none
mutual
partial def Target.toText : Target → Json
  | .word n => .arr #["word", toString n]
  | .itself => "itself"
  | .outer k n => .arr #["outer", k, toString n]
  | .lit n => .arr #["lit", n]
  | .con g ds => .arr #["con", toString g, .arr (ds.map Dif.toText).toArray]
  | .said n a d s t => .arr #["said", n, a, d, s.toText, t.toText]
partial def Dif.toText : Dif → Json
  | .mk q r u t => .arr #[q.toText, toString r, u, t.toText]
end
mutual
partial def Target.ofText (j : Json) : Option Target := match j with
  | .str "itself" => some .itself
  | .arr #[.str "word", .str n] => some (.word n.toName)
  | .arr #[.str "outer", k, .str n] => k.getNat?.toOption.map (.outer · n.toName)
  | .arr #[.str "lit", n] => n.getNat?.toOption.map .lit
  | .arr #[.str "con", .str g, .arr ds] => (ds.toList.mapM Dif.ofText).map (.con g.toName)
  | .arr #[.str "said", .bool n, .bool a, .bool d, s, t] => return .said n a d (← Target.ofText s) (← Target.ofText t)
  | _ => none
partial def Dif.ofText (j : Json) : Option Dif := match j with
  | .arr #[q, .str r, .bool u, t] => return .mk (← Quant.ofText q) r.toName u (← Target.ofText t)
  | _ => none
end

def WrittenOut.toText (l : WrittenOut) : String :=
  (Json.arr #[toString l.name, l.subject.toText, l.says.toText, l.denied, .arr (l.morphisms.map fun n => Json.str (toString n)).toArray]).compress
def WrittenOut.ofText (t : String) : Option WrittenOut := do
  let .arr #[.str n, s, t, .bool d, .arr ms] ← (Json.parse t).toOption | none
  let (s, t) := (← Target.ofText s, ← Target.ofText t)
  return { name := n.toName, subject := s, says := t, denied := d, names := (s.names ++ t.names).eraseDups,
           morphisms := ms.toList.filterMap fun m => m.getStr?.toOption.map String.toName }

mutual
/-- The morphisms of which something is told but how many there may be: to say no more than that links nothing. -/
partial def Target.linking : Target → List Name
  | .con _ ds => ds.flatMap Dif.linking
  | .said _ _ _ s t => s.linking ++ t.linking
  | _ => []
partial def Dif.linking : Dif → List Name
  | .mk q r _ t => if q.bounds.2.isSome && q != .no && (match t with | .word _ => true | .con _ ds => ds.isEmpty | _ => false) then [] else r :: t.linking
end

/-- Tells the laws of a domain, one on each line. One that it has from the genus of a morphism is told where that is: it is no other law. -/
def tellLaws (of : Name) : CommandElabM Unit := do
  let env ← getEnv
  let b : Book := entries.getState env
  let all := records.getState env
  let species := (speciesTold.getState env).filter (·.name.getPrefix == of)
  let has (n : Name) : Bool := species.any fun x => all.any fun r => r.name.getPrefix == x.genus.getPrefix && !r.what.norm &&
    (let own := s!"{x.name.getString!}_{r.name.getString!}"; n.getString! == own || n.getString!.startsWith s!"{own}_")
  for r in all do if r.name.getPrefix == of && !r.what.norm && !has r.name then
    let (s, t) := (b.deep r.what.subject, b.deep r.what.says)
    let ms := (s.names ++ t.names).eraseDups.filter fun n => (b.entry? n).any (·.ends.isSome)
    logInfo m!"[LAW] {({ name := r.name, subject := s, says := t, denied := r.what.denied, morphisms := ms } : WrittenOut).toText}"

/-! ## Under a renaming -/

def WrittenOut.look (l : WrittenOut) (c : Colours) : UInt64 := inOne [hash l.denied, l.subject.look c, l.says.look c]

/-- A renaming that takes the one law to the other, and goes on from what is taken where already. Each name is put to one that is seen alike where it
is marked; at last the law with its new names is held against the other, so that what is given is always a renaming. -/
def renamingOf (kind : Name → UInt64) (a b : WrittenOut) (before : List (Name × Name)) : Option (List (Name × Name)) := do
  guard (a.shape == b.shape && a.names.length == b.names.length)
  let seen (l : WrittenOut) (n : Name) : UInt64 := l.look (mark kind n (mixHash 11 (kind n)))
  let there := b.names.map fun m => (m, seen b m)
  let p ← a.names.foldlM (init := before) fun p n =>
    if p.any (·.1 == n) then some p else
      let v := seen a n
      (there.find? fun (m, w) => w == v && !p.any (·.2 == m)).map fun (m, _) => (n, m) :: p
  let to' (n : Name) : Name := ((p.find? (·.1 == n)).map (·.2)).getD n
  guard (a.look (fun n => hash (to' n)) == b.look fun n => hash n)
  return p

/-- Of two domains, the laws of the one that are those of the other under one renaming: the most that were found by beginning with each pair. -/
def commonUnder (kind : Name → UInt64) (one other : Array WrittenOut) : Array (Name × Name) := Id.run do
  let pairs := one.flatMap fun a => (other.filter (·.shape == a.shape)).map (a, ·)
  let mut best := #[]
  for first in pairs do
    -- One that was mapped already in the best way so far leads to no more than that.
    if best.contains (first.1.name, first.2.name) then continue
    let mut p : List (Name × Name) := []
    let mut found := #[]
    for (a, b) in #[first] ++ pairs do
      if found.any fun (x, y) => x == a.name || y == b.name then continue
      if let some q := renamingOf kind a b p then
        p := q
        found := found.push (a.name, b.name)
    if best.size < found.size then best := found
  return best

/-- Holds the laws of the domains, each a line that `tellLaws` gave, against the norms for renamings. What still has to be so is only told of; what is
said to be so and is not is a failure. -/
def renamingsHeld (norms : System.FilePath) (lines : Array String) : CommandElabM Unit := do
  let space ← getCurrNamespace
  let laws ← lines.mapM fun l => match WrittenOut.ofText l with | some l => pure l | none => throwError "[FAIL] code:no_law / of:{l}"
  let isMorphism : Std.HashSet Name := .ofArray (laws.flatMap (·.morphisms.toArray))
  let kind (n : Name) : UInt64 := if isMorphism.contains n then 21 else 20
  let laws := laws.map fun l => { l with shape := l.look kind }
  let (book, rules) ← normsAt norms
  let word (s : String) : CommandElabM Name := do
    match book.entry? (space ++ .mkSimple s) with
    | some e => pure e.name | none => throwError "[FAIL] file:{norms} / code:no_word / wanted:{s}"
  let mut d : PartialModel := {}
  let mut domains : Array (Name × Nat) := #[]
  let mut placed : Std.HashMap Name Nat := {}
  for l in laws do
    let (d', i) := d.add (.thing (← word "law"))
    d := d'; placed := placed.insert l.name i
    let of := l.name.getPrefix
    let k ← match domains.find? (·.1 == of) with
      | some (_, k) => pure k
      | none =>
        let (d', k) := d.add (.thing (← word "domain"))
        d := d'; domains := domains.push (of, k)
        pure k
    d := d.line (← word "governs") i k
    for _ in (l.subject.linking ++ l.says.linking).eraseDups do
      let (d', j) := d.add (.thing (← word "relation"))
      d := d'.line (← word "connects") i j
  let at' (l : WrittenOut) : Nat := placed.getD l.name 0
  let held (d : PartialModel) (t : Target) (i : Nat) : Bool := book.sight.counts d (book.deep t) i [] == some true
  -- Only those are looked for that the norms ask of.
  let asked := rules.filter fun r => r.what.all && (book.flat r.what.subject).1 == space ++ `law
  let laws := laws.filter fun l => asked.any fun r => held d r.what.subject (at' l)
  let of : Std.HashMap Name (Array WrittenOut) := laws.foldl (init := {}) fun m l => m.alter l.name.getPrefix fun o => some ((o.getD #[]).push l)
  let mut told := #[]
  for (one, i) in domains do for (other, j) in domains do if i < j then
    let found := commonUnder kind (of.getD one #[]) (of.getD other #[])
    if found.isEmpty then continue
    told := told.push (one, other, found)
    for (x, y) in found do
      let (d', k) := d.add (.thing (← word "renaming"))
      d := (d'.line (← word "maps") k (placed.getD x 0)).line (← word "reaches") k (placed.getD y 0)
  for (one, other, found) in told.qsort fun x y => y.2.2.size < x.2.2.size do
    logInfo m!"[INFO] renaming:[{one.getString!}, {other.getString!}] / laws:{found.size} / of:[{(of.getD one #[]).size}, {(of.getD other #[]).size}] / such_as:{(found.map (·.1.getString!)).toList.take 3}"
  for r in asked do
    let broken := laws.filter fun l => held d r.what.subject (at' l) && held d r.what.says (at' l) == r.what.denied
    let text := s!"norm:{r.name.getString!} / laws:{laws.size} / not_so:{broken.size}"
    if broken.isEmpty then logInfo m!"[OK] {text}" else if r.what.norm then logInfo m!"[OPEN] {text}" else logError m!"[FAIL] {text}"

end Cscl
