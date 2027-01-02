import Evidence.Model.Composer
import Std.Data.HashMap
import Std.Data.HashSet

/-! Parts a model, so that the kernel can look at each part alone. What is put into a part is only looked for here: whether it is enough, the kernel is to see. -/

set_option autoImplicit false

namespace Cscl.Decide

instance : Inhabited Row := ⟨.leaf⟩
/-- Numbers in their order, halved time and again. -/
partial def Row.of (l : Array Nat) : Row :=
  if h : 0 < l.size then let k := l.size / 2; .node (Row.of (l.extract 0 k)) (l[k]'(Nat.div_lt_self h (by decide))) (Row.of (l.extract (k + 1) l.size)) else .leaf
partial def Row.toArray : Row → Array Nat
  | .leaf => #[]
  | .node l v r => l.toArray ++ #[v] ++ r.toArray
partial def Trie.insert {A : Type} (t : Trie A) (n : Nat) (a : A) : Trie A :=
  let (v, l, r) := match t with | .leaf => (none, .leaf, .leaf) | .node v l r => (v, l, r)
  if n == 0 then .node (some a) l r else if (n - 1) % 2 == 0 then .node v (Trie.insert l ((n - 1) / 2) a) r else .node v l (Trie.insert r ((n - 1) / 2) a)
partial def Trie.values {A : Type} : Trie A → Array A → Array A
  | .leaf, l => l
  | .node v a b, l => b.values (a.values (match v with | some v => l.push v | none => l))

/-- The lines of a model, by where they start and by the way they go. -/
structure Lines where
  rows : Std.HashMap (Nat × Nat) (Array Nat) := {}
  ways : Std.HashMap Nat (Array Nat) := {}
deriving instance Inhabited for Lines
def Lines.row (l : Lines) (x k : Nat) : Array Nat := l.rows.getD (x, k) #[]
def wayOf (r : Nat) (u : Bool) : Nat := if u then 2 * r + 1 else 2 * r
def reversed (k : Nat) : Nat := if k % 2 == 0 then k + 1 else k - 1
def Lines.known (l : Lines) (x : Nat) : Lines := if l.ways.contains x then l else { l with ways := l.ways.insert x #[] }
def Lines.half (l : Lines) (x k y : Nat) : Lines :=
  let there := l.rows.contains (x, k)
  { rows := l.rows.alter (x, k) fun t => some ((t.getD #[]).push y), ways := if there then l.ways else l.ways.alter x fun w => some ((w.getD #[]).push k) }
def Lines.of (m : Model) : Lines := (m.values #[]).foldl (init := {}) fun l v =>
  { rows := v.out.foldl (fun t (k, r) => t.insert (v.code, k) r.toArray) l.rows, ways := l.ways.insert v.code (v.out.map (·.1)).toArray }

def Lines.ends (l : Lines) (r : Rel) (u : Bool) (x : Nat) : Array Nat := match r with
  | .line r => l.row x (wayOf r u)
  | .next => if x % 2 == 0 then #[] else if u then (if 3 ≤ x then #[x - 2] else #[]) else #[x + 2]
  | .below => #[]
def Lines.on (l : Lines) (r : Rel) (u : Bool) (x y : Nat) : Bool := match r with
  | .line r =>
    let (a, b) := (l.row x (wayOf r u), l.row y (wayOf r !u))
    if a.size ≤ b.size then a.contains y else b.contains x
  | .next => (l.ends .next u x).contains y
  | .below => x % 2 == 1 && y % 2 == 1 && (if u then y < x else x < y)
partial def Lines.check (l : Lines) (c : Cond) (o : List Nat) (x : Nat) : Bool := match c with
  | .top => true
  | .kind k => match k with | none => x % 2 == 1 | some a => x % 2 == 0 && (x / 2) % 65536 == a
  | .both a b => l.check a o x && l.check b o x
  | .least n r u c => n ≤ ((l.ends r u x).filter (l.check c (x :: o))).size
  | .most n r u c => ((l.ends r u x).filter (l.check c (x :: o))).size ≤ n
  | .beside few n r u s v k c =>
    let found := match (x :: o)[k]? with | some z => ((l.ends s (!v) z).filter fun y => l.on r u x y && l.check c (x :: o) y).size | none => 0
    if few then found ≤ n else n ≤ found
  | .tie yes r u k => match (x :: o)[k]? with | some y => yes == l.on r u x y | none => false
  | .lit yes r u n => yes == l.on r u x (2 * n + 1)

/-- A part while it is put together: its lines so far, and which of the rows of others it is to have in full. -/
structure Partial where
  lines : Lines := {}
  whole : Std.HashSet (Nat × Nat) := {}
abbrev Growing := StateM Partial
section
variable (all : Lines) (own : Nat → Bool)
def Growing.line (x k y : Nat) : Growing Unit := do
  let p ← get
  -- The shorter side tells it.
  let (a, b) := (p.lines.row x k, p.lines.row y (reversed k))
  if if a.size ≤ b.size then a.contains y else b.contains x then return
  set { p with lines := (p.lines.half x k y).half y (reversed k) x }
def Growing.full (x k : Nat) : Growing Unit := do
  if own x || (← get).whole.contains (x, k) then return
  modify fun p => { p with whole := p.whole.insert (x, k) }
  for y in all.row x k do line x k y
def Growing.wholly (r : Rel) (u : Bool) (x : Nat) : Growing Unit := match r with | .line r => full all own x (wayOf r u) | _ => pure ()
def Growing.settled (r : Rel) (u : Bool) (x y : Nat) : Growing Unit := do
  let .line k := r | return
  if own x || own y then return
  let (a, b) := ((x, wayOf k u), (y, wayOf k !u))
  let w := (← get).whole
  if w.contains a || w.contains b then return
  -- Of a number no part has all.
  if y % 2 == 1 || (x % 2 == 0 && (all.row a.1 a.2).size ≤ (all.row b.1 b.2).size) then wholly all own r u x else wholly all own r (!u) y
def Growing.join (r : Rel) (u : Bool) (x y : Nat) : Growing Unit := match r with | .line r => line x (wayOf r u) y | _ => pure ()
/-- What `Cond.sure` is to find in the part, so that it tells what is so in the whole: that the thing falls under it, or that it does not. Of many that show it those are
taken first that are there. -/
partial def Growing.tell (c : Cond) (o : List Nat) (x : Nat) : Growing Unit := do
  let yes := all.check c o x
  let first (r : Rel) (u : Bool) (x : Nat) : Growing (Array Nat) := do
    let l := all.ends r u x
    if own x then return l
    let there := (← get).lines.ends r u x
    return there ++ l.filter fun y => !there.contains y
  -- So many that fall under it; or that there are fewer, by those that do not.
  let many (n : Nat) (r : Rel) (u : Bool) (c : Cond) : Growing Unit := do
    let mut left := n
    for y in ← first r u x do
      if left == 0 then break
      if all.check c (x :: o) y then
        left := left - 1
        join r u x y
        tell c (x :: o) y
  let few (n : Nat) (r : Rel) (u : Bool) (c : Cond) : Growing Unit := do
    wholly all own r u x
    let l := all.ends r u x
    let mut left := l.size + 1 - n
    for y in l do
      if left == 0 then break
      if !all.check c (x :: o) y then
        left := left - 1
        tell c (x :: o) y
  match c with
  | .top | .kind _ => pure ()
  | .both a b => if yes then do tell a o x; tell b o x else if all.check a o x then tell b o x else tell a o x
  | .least n r u c => if yes then many n r u c else few n r u c
  | .most n r u c => if yes then few (n + 1) r u c else many (n + 1) r u c
  | .beside most n r u s v k c =>
    let some z := (x :: o)[k]? | return
    if yes != most then
      -- As many as are asked for.
      let mut left := if most then n + 1 else n
      for y in ← first s (!v) z do
        if left == 0 then break
        if all.on r u x y && all.check c (x :: o) y then
          left := left - 1
          join s (!v) z y
          join r u x y
          tell c (x :: o) y
    else
      wholly all own s (!v) z
      let l := all.ends s (!v) z
      let mut left := l.size + 1 - (if most then n + 1 else n)
      for y in l do
        if left == 0 then break
        if !all.on r u x y then left := left - 1; settled all own r u x y
        else if !all.check c (x :: o) y then left := left - 1; join r u x y; tell c (x :: o) y
  | .tie is r u k => if let some y := (x :: o)[k]? then if yes == is then join r u x y else settled all own r u x y
  | .lit is r u n => if yes == is then join r u x (2 * n + 1) else settled all own r u x (2 * n + 1)
/-- The digits of a numeral. -/
def Growing.digits (rests sets : Nat) (x : Nat) : Growing Unit := do
  let mut x := x
  for _ in [0:16] do
    full all own x (wayOf sets false)
    let some y := (all.row x (wayOf rests false))[0]? | return
    line x (wayOf rests false) y
    x := y
end

/-- A law that gives how many there are at most, where they are too many to be in one part: each part counts its own. -/
def Law.counted (all : Lines) (kind : Option Nat) (l : Law) : Option (Nat × Nat × Bool × Cond) := do
  let .most n (.line r) u c := l.says | none
  let k ← kind
  guard (all.ways.any fun x _ => x % 2 == 0 && (x / 2) % 65536 == k && 64 < (all.row x (wayOf r u)).size)
  return (n, r, u, c)

/-- So many bytes begin a part each. -/
def bytesAtOnce : Nat := 256
/-- The parts of a model, and by what each thing is told in them. `none`, where something is said of numbers, or there would be one part only. -/
structure Division where
  /-- How many parts there can be, by the digits that tell them. -/
  width : Nat
  pieces : Array Piece
  /-- Of a law that each part counts for itself, by its place among them: the morphism, and how many there are in each. -/
  tallies : Std.HashMap Nat (Nat × List Nat)
  told : Nat → Nat
def divide (m : Model) (laws : Array (Option Nat × Law)) (ends : Array (Nat × Cond × Cond)) (file : Nat × Cond) (bytes : Array (Nat × Nat)) (layout : ByteLayout) (atOnce : Nat := bytesAtOnce) : Option Division := Id.run do
  let many := bytes.size / atOnce
  if many < 2 || laws.any (·.1.isNone) then return none
  let all := Lines.of m
  let width := 2 ^ (many - 1).log2.succ
  -- Each goes to the part that comes to it first, along rows that are not wide.
  let mut owner : Std.HashMap Nat Nat := {}
  let mut order := #[]
  for (b, i) in bytes.map (·.1) |>.zipIdx do
    owner := owner.insert b (min (i / atOnce) (many - 1))
    order := order.push b
  repeat
    let mut new := #[]
    for x in order do for k in all.ways.getD x #[] do
      let l := all.row x k
      if l.size ≤ 4 then for y in l do if y % 2 == 0 && !owner.contains y then
        owner := owner.insert y (owner.getD x 0)
        new := new.push y
    if new.isEmpty then break
    order := new
  let mut things : Array (Array Nat) := .replicate many #[]
  for (x, _) in all.ways do if x % 2 == 0 then things := things.modify (owner.getD x 0) (·.push x)
  things := things.map (·.qsort (· < ·))
  let mut names : Std.HashMap Nat Nat := {}
  for (l, p) in things.zipIdx do for (x, j) in l.zipIdx do names := names.insert x (2 * ((j * width + p) * 65536 + (x / 2) % 65536))
  let told := fun x => names.getD x x
  let counted := laws.filterMap fun (k, l) => (l.counted all k).map (k, ·)
  let local' := laws.filter fun (k, l) => (l.counted all k).isNone
  let mut byKind : Std.HashMap Nat (Array Law) := {}
  for (k, l) in local' do byKind := byKind.alter (k.getD 0) fun t => some ((t.getD #[]).push l)
  let endsAt : Std.HashMap Nat (Cond × Cond) := ends.foldl (fun h (r, e) => h.insert r e) {}
  let mut parts : Array Partial := #[]
  for p in [0:many] do
    let own := fun x => x % 2 == 0 && owner.getD x 0 == p
    let grow : Growing Unit := do
      for x in things[p]! do
        modify fun q => { q with lines := q.lines.known x }
        for k in all.ways.getD x #[] do for y in all.row x k do Growing.line x k y
      for x in things[p]! do
        for l in byKind.getD ((x / 2) % 65536) #[] do
          Growing.tell all own (if all.check l.subject [] x then l.says else l.subject) [] x
        for (_, _, r, u, c) in counted do for z in all.row x (reversed (wayOf r u)) do unless all.check c [z] x do Growing.tell all own c [z] x
        for k in all.ways.getD x #[] do if k % 2 == 0 then if let some (a, b) := endsAt[k / 2]? then
          Growing.tell all own a [] x
          for y in all.row x k do Growing.tell all own b [] y
      for (_, l) in laws do if let some x := l.case then if own x then Growing.tell all own l.subject [] x
      if own file.1 then Growing.tell all own file.2 [] file.1
      for (b, _) in bytes do if own b then
        for y in all.row b (wayOf layout.at' false) do Growing.digits all own layout.placeRests layout.placeSets y
        for y in all.row b (wayOf layout.worth false) do Growing.digits all own layout.worthRests layout.worthSets y
    parts := parts.push (grow.run {}).2
  -- What others take, by whose it is.
  let mut lent : Array Lines := .replicate many {}
  let mut shown : Array Lines := .replicate many {}
  let mut lentHas : Std.HashSet (Nat × Nat × Nat) := {}
  let mut shownHas : Std.HashSet (Nat × Nat) := {}
  let mut from' : Array (Std.HashSet Nat) := .replicate many {}
  for (q, p) in parts.zipIdx do for (x, ks) in q.lines.ways do if x % 2 == 0 then
    let o := owner.getD x 0
    if o != p then
      from' := from'.modify p (·.insert o)
      lent := lent.modify o (·.known x)
      for k in ks do for y in q.lines.row x k do unless lentHas.contains (x, k, y) do
        lentHas := lentHas.insert (x, k, y)
        lent := lent.modify o (·.half x k y)
  for q in parts do for (x, k) in q.whole do if x % 2 == 0 && !shownHas.contains (x, k) then
    shownHas := shownHas.insert (x, k)
    shown := shown.modify (owner.getD x 0) fun l => { rows := l.rows.insert (x, k) (all.row x k), ways := l.ways.alter x fun w => some ((w.getD #[]).push k) }
  let model (l : Lines) : Model := l.ways.fold (init := .leaf) fun m x ks =>
    let c := told x
    m.insert (if x % 2 == 1 then x else 2 * (c / 131072)) { code := c, out := ((ks.qsort (· < ·)).map fun k => (k, Row.of (((l.row x k).map told).qsort (· < ·)))).toList }
  let pieces := parts.zipIdx.map fun (q, p) =>
    let mine := (bytes.filter fun (b, _) => owner.getD b 0 == p).map fun (b, v) => (told b, v)
    { model := model q.lines, lent := model lent[p]!, shown := model shown[p]!, of := (from'[p]!.toArray.qsort (· < ·)).toList, bytes := mine.toList, start := p * atOnce : Piece }
  let mut tallies : Std.HashMap Nat (Nat × List Nat) := {}
  for ((k, l), i) in laws.zipIdx do if let some (_, r, u, c) := l.counted all k then
    let most := parts.zipIdx.map fun (q, p) => q.lines.ways.fold (init := 0) fun m x _ =>
      if x % 2 == 0 && some ((x / 2) % 65536) == k then max m ((q.lines.row x (wayOf r u)).filter fun y => y % 2 == 0 && owner.getD y 0 == p && all.check c [x] y).size else m
    tallies := tallies.insert i (r, most.toList)
  return some { width, pieces, tallies, told }

end Cscl.Decide
