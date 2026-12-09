/- 実験G 手順2: 型検査器の評価（matches と evaluate）を Lean で写した評価器。
   使い方: ./eval world.json result.json [skipG4]
   実験H の写し: 第3引数があれば G4（規則を1件ずつ抜く）を省く。
   規則の意味は README に書いたとおり。型検査器のコードを読んで写したもの。 -/
import Lean
import Std.Data.HashMap
import Std.Data.HashSet
open Lean Std

abbrev Tup := Array Nat

structure Store where
  byRel : Array (Array Tup)
  mem : HashSet (Nat × Tup) := {}
  key : HashMap (Nat × Nat × Nat) Nat := {}
  lists : Array (Array Tup) := #[]

def Store.empty (nrels : Nat) : Store := { byRel := Array.replicate nrels #[] }

def Store.has (s : Store) (r : Nat) (t : Tup) : Bool := s.mem.contains (r, t)

def Store.add (s : Store) (r : Nat) (t : Tup) : Store := Id.run do
  if s.has r t then return s
  let mut s := s
  let byRel := s.byRel
  s := { s with byRel := #[] }
  s := { s with byRel := byRel.modify r (·.push t), mem := s.mem.insert (r, t) }
  for i in [0:t.size] do
    let k := (r, i, t[i]!)
    match s.key[k]? with
    | some j =>
      let ls := s.lists
      s := { s with lists := #[] }
      s := { s with lists := ls.modify j (·.push t) }
    | none => s := { s with key := s.key.insert k s.lists.size, lists := s.lists.push #[t] }
  return s

def Store.size (s : Store) : Nat := s.mem.size

def Store.find (s : Store) (r : Nat) (pat : Array (Option Nat)) : Array Tup := Id.run do
  let mut best : Option (Array Tup) := none
  for i in [0:pat.size] do
    if let some v := pat[i]! then
      let c := match s.key[(r, i, v)]? with | some j => s.lists[j]! | none => #[]
      match best with
      | none => best := some c
      | some b => if c.size < b.size then best := some c
  let cand := best.getD (s.byRel[r]!)
  return cand.filter fun t =>
    t.size == pat.size && (List.range pat.size).all fun i =>
      match pat[i]! with | none => true | some v => t[i]! == v

structure Atom where
  n : Bool
  r : Nat
  c : Option (String × Nat)
  a : Array Int
  deriving Inhabited

structure Rule where
  id : String
  level : Option Int
  nv : Nat
  vn : Array Nat
  assume : Array Atom
  derive : Array Atom
  require : Array Atom
  deriving Inhabited

def countOk (c : String × Nat) (v : Nat) : Bool :=
  match c.1 with
  | "eq" => v == c.2 | "gt" => v > c.2 | "ge" => v ≥ c.2 | "lt" => v < c.2 | "le" => v ≤ c.2 | _ => true

abbrev Bnd := Array (Option Nat)

def valOf (b : Bnd) (x : Int) : Option Nat := if x < 0 then b[(-x - 1).toNat]! else some x.toNat

/-- cs[i:] を満たす束縛を k に渡す。first = (j, d) なら、位置 j の肯定の前提は d の中から探す。 -/
partial def matchFrom (sameId : Nat) (F : Store) (cs : Array Atom) (i : Nat) (b : Bnd)
    (first : Option (Nat × Store)) (k : Bnd → IO Unit) : IO Unit := do
  if i == cs.size then
    k b
    return
  let a := cs[i]!
  let negish := a.n || a.c.isSome
  if a.r == sameId then
    let x := valOf b a.a[0]!
    let y := valOf b a.a[1]!
    if negish then
      if x.isNone || y.isNone || x != y then matchFrom sameId F cs (i + 1) b first k
    else
      match x, y with
      | some x, some y => if x == y then matchFrom sameId F cs (i + 1) b first k
      | some kn, none =>
        let v := (-a.a[1]! - 1).toNat
        matchFrom sameId F cs (i + 1) (b.set! v (some kn)) first k
      | none, some kn =>
        let v := (-a.a[0]! - 1).toNat
        matchFrom sameId F cs (i + 1) (b.set! v (some kn)) first k
      | none, none => pure ()
    return
  let pat := a.a.map (valOf b)
  if let some c := a.c then
    if countOk c (F.find a.r pat).size then matchFrom sameId F cs (i + 1) b first k
    return
  if a.n then
    if (F.find a.r pat).isEmpty then matchFrom sameId F cs (i + 1) b first k
    return
  let src := match first with | some (j, d) => if j == i then d else F | none => F
  for t in src.find a.r pat do
    let mut nb := b
    let mut ok := true
    for h : p in [0:a.a.size] do
      let x := a.a[p]!
      if x < 0 then
        let v := (-x - 1).toNat
        match nb[v]! with
        | some y => if y != t[p]! then ok := false
        | none => nb := nb.set! v (some t[p]!)
    if ok then matchFrom sameId F cs (i + 1) nb first k

def headTup (r : Rule) (h : Atom) (b : Bnd) : Tup :=
  h.a.map fun x => if x < 0 then (let v := (-x - 1).toNat; (b[v]!).getD r.vn[v]!) else x.toNat

/-- 導く規則を、層ごとに、新しい文が出なくなるまで当てる。skip の規則は使わない。 -/
def closeAll (sameId nrels : Nat) (rules : Array Rule) (seed : Array (Nat × Tup)) (skip : Option Nat) : IO Store := do
  let mut F := Store.empty nrels
  for (r, t) in seed do F := F.add r t
  let levels := (rules.filterMap (fun r => if r.derive.isEmpty then none else r.level)).qsort (· < ·)
  let levels := levels.foldl (fun acc l => if acc.back? == some l then acc else acc.push l) #[]
  for lv in levels do
    let layer := (rules.zipIdx).filter fun (r, j) => !r.derive.isEmpty && r.level == some lv && some j != skip
    let delta ← IO.mkRef (Store.empty nrels)
    for (r, _) in layer do
      matchFrom sameId F r.assume 0 (Array.replicate r.nv none) none fun b => do
        for h in r.derive do
          let t := headTup r h b
          if !F.has h.r t then delta.modify (·.add h.r t)
    let mut d ← delta.get
    while d.size > 0 do
      for rel in [0:nrels] do
        for t in d.byRel[rel]! do F := F.add rel t
      let nw ← IO.mkRef (Store.empty nrels)
      for (r, _) in layer do
        for i in [0:r.assume.size] do
          let a := r.assume[i]!
          if a.n || a.c.isSome || a.r == sameId || d.byRel[a.r]!.isEmpty then continue
          matchFrom sameId F r.assume 0 (Array.replicate r.nv none) (some (i, d)) fun b => do
            for h in r.derive do
              let t := headTup r h b
              if !F.has h.r t then nw.modify (·.add h.r t)
      d ← nw.get
  return F

/-- 求める文が破られた束縛を挙げる。(法則の番号, 束縛, 求める文の番号) -/
def violations (sameId : Nat) (F : Store) (rules : Array Rule) : IO (Array (String × Array (Option Nat) × Nat)) := do
  let out ← IO.mkRef (#[] : Array (String × Array (Option Nat) × Nat))
  for r in rules do
    if r.require.isEmpty then continue
    matchFrom sameId F r.assume 0 (Array.replicate r.nv none) none fun b => do
      for h : j in [0:r.require.size] do
        let found ← IO.mkRef false
        matchFrom sameId F #[r.require[j]] 0 b none fun _ => found.set true
        if !(← found.get) then out.modify (·.push (r.id, b, j))
  out.get

-- ---------------------------------------------------------------- 読み込み
def jNat (j : Json) : Nat := (j.getNat?).toOption.getD 0
def jInt (j : Json) : Int := (j.getInt?).toOption.getD 0
def jArr (j : Json) : Array Json := (j.getArr?).toOption.getD #[]
def jStr (j : Json) : String := (j.getStr?).toOption.getD ""

def readAtom (j : Json) : Atom :=
  { n := jNat (j.getObjValD "n") == 1, r := jNat (j.getObjValD "r"),
    c := match j.getObjValD "c" with
      | .null => none
      | c => let l := jArr c; some (jStr l[0]!, jNat l[1]!),
    a := (jArr (j.getObjValD "a")).map jInt }

def readRule (j : Json) : Rule :=
  { id := jStr (j.getObjValD "id"),
    level := match j.getObjValD "level" with | .null => none | l => some (jInt l),
    nv := jNat (j.getObjValD "nv"), vn := (jArr (j.getObjValD "vn")).map jNat,
    assume := (jArr (j.getObjValD "assume")).map readAtom, derive := (jArr (j.getObjValD "derive")).map readAtom,
    require := (jArr (j.getObjValD "require")).map readAtom }

def readFacts (j : Json) : Array (Nat × Tup) :=
  (jArr j).map fun f => let l := (jArr f).map jNat; (l[0]!, l.extract 1 l.size)

def storeFacts (s : Store) : Array (Nat × Tup) :=
  (Array.range s.byRel.size).foldl (fun acc r => acc ++ s.byRel[r]!.map (r, ·)) #[]

def tupJson (r : Nat) (t : Tup) : Json := Json.arr ((#[r] ++ t).map fun (x : Nat) => (x : Json))

def main (args : List String) : IO UInt32 := do
  let txt ← IO.FS.readFile args[0]!
  let j ← IO.ofExcept (Json.parse txt)
  let rels := (jArr (j.getObjValD "rels")).map jStr
  let nrels := rels.size
  let sameId := (rels.findIdx? (· == "same")).getD 0
  let rules := (jArr (j.getObjValD "rules")).map readRule
  let seed := readFacts (j.getObjValD "seed")
  let py := readFacts (j.getObjValD "py")
  let t0 ← IO.monoMsNow
  let F ← closeAll sameId nrels rules seed none
  let t1 ← IO.monoMsNow
  -- G2: Python が閉じた結果との比較
  let pyStore := py.foldl (fun s (r, t) => s.add r t) (Store.empty nrels)
  let lean := storeFacts F
  let onlyLean := lean.filter fun (r, t) => !pyStore.has r t
  let onlyPy := (storeFacts pyStore).filter fun (r, t) => !F.has r t
  -- G3
  let vs ← violations sameId F rules
  let t2 ← IO.monoMsNow
  -- G4: 導く規則を1件ずつ抜く
  let mut g4 : Array Json := #[]
  for h : i in [0:(if args.length > 2 then 0 else rules.size)] do
    let r := rules[i]!
    if r.derive.isEmpty then continue
    let G ← closeAll sameId nrels rules seed (some i)
    let lost := (lean.filter fun (rr, t) => !G.has rr t)
    let gained := (storeFacts G).filter fun (rr, t) => !F.has rr t
    let byRel := fun (xs : Array (Nat × Tup)) =>
      Json.mkObj ((List.range nrels).filterMap fun rr =>
        let n := (xs.filter (·.1 == rr)).size
        if n == 0 then none else some (rels[rr]!, (n : Json)))
    g4 := g4.push (Json.mkObj [("id", r.id), ("lost", (lost.size : Json)), ("gained", (gained.size : Json)),
      ("lostByRel", byRel lost), ("gainedByRel", byRel gained)])
  let t3 ← IO.monoMsNow
  let count := fun (xs : Array (Nat × Tup)) (r : Nat) => (xs.filter (·.1 == r)).size
  let g2 := Json.arr ((List.range nrels).toArray.filterMap fun r =>
    let a := count lean r; let b := count py r
    if a == 0 && b == 0 then none else
    some (Json.mkObj [("rel", rels[r]!), ("lean", (a : Json)), ("py", (b : Json)),
      ("onlyLean", (count onlyLean r : Json)), ("onlyPy", (count onlyPy r : Json))]))
  let res := Json.mkObj [
    ("leanTotal", (lean.size : Json)), ("pyTotal", (py.size : Json)), ("seed", (seed.size : Json)),
    ("facts", Json.arr (lean.map fun (r, t) => tupJson r t)),
    ("onlyLean", Json.arr ((onlyLean.extract 0 20).map fun (r, t) => tupJson r t)),
    ("onlyPy", Json.arr ((onlyPy.extract 0 20).map fun (r, t) => tupJson r t)),
    ("g2", g2),
    ("g3", Json.arr (vs.map fun (id, b, k) => Json.mkObj [("law", id), ("b", Json.arr (b.map fun x => match x with | some v => (v : Json) | none => Json.null)), ("k", (k : Json))])),
    ("g4", Json.arr g4),
    ("ms", Json.mkObj [("closure", ((t1 - t0 : Nat) : Json)), ("check", ((t2 - t1 : Nat) : Json)), ("g4", ((t3 - t2 : Nat) : Json))])]
  IO.FS.writeFile args[1]! (res.compress)
  IO.println s!"lean {lean.size} py {py.size} onlyLean {onlyLean.size} onlyPy {onlyPy.size} violations {vs.size} ms {t1 - t0} {t3 - t2}"
  return 0
