/- 実験P6 の評価器（stepK・closeK・evalLvl の naive 評価）を、有限の世界で計算できる形に写したもの。
   入力（標準入力）は、ケースごとに（C r x n は、個数の限定: 関係 r で x から出る組が n 個以下）:
     CASE / D n / F r a b（事実）/ R（規則の始まり）/ P r x y / N r x y / Q x y（≠）/ H r x y（頭）/ E（規則の終わり）/ END
   出力は、ケースごとに1行: 層別できなければ "UNSTRAT"、できれば "OK" のあとに、閉じた世界の組を「r,a,b」で、辞書順に ; で区切って並べる。
   層は、この評価器が最小の割り当て（導く関係は、肯定の前提の関係以上、否定・≠でない否定の前提の関係より後）で求める。 -/

inductive Lit where
  | pos (r x y : Nat)
  | neg (r x y : Nat)
  | neq (x y : Nat)
  | cnt (r x n : Nat)

structure Rule where
  body : List Lit
  head : List (Nat × Nat × Nat)

abbrev Model := List (Nat × Nat × Nat)

def has (F : Model) (t : Nat × Nat × Nat) : Bool := F.contains t

/-- 束縛 v（変数の番号 → 要素）で、前提がすべて F で成り立つか。 -/
def holdsBody (en : Nat) (F : Model) (v : Nat → Nat) : List Lit → Bool
  | [] => true
  | Lit.pos r x y :: t => has F (r, v x, v y) && holdsBody en F v t
  | Lit.neg r x y :: t => !(has F (r, v x, v y)) && holdsBody en F v t
  | Lit.neq x y :: t => (v x != v y) && holdsBody en F v t
  | Lit.cnt r x n :: t => (((List.range en).filter (fun y => has F (r, v x, y))).length ≤ n) && holdsBody en F v t

/-- 変数 nv 個、要素 n 個のすべての束縛（リストで表す）。 -/
def allVals (n nv : Nat) : List (List Nat) :=
  match nv with
  | 0 => [[]]
  | k + 1 => (allVals n k).flatMap (fun l => (List.range n).map (fun e => e :: l))

def valOf (l : List Nat) : Nat → Nat := fun i => l.getD i 0

/-- 層 k の規則（頭の層が k）を、今の F に当てて、頭の文を足す（stepK）。足したか、を返す。 -/
def stepK (n nv : Nat) (rs : List Rule) (F : Model) : Model × Bool :=
  let vals := allVals n nv
  rs.foldl (fun (acc : Model × Bool) ρ =>
    vals.foldl (fun (acc : Model × Bool) l =>
      let v := valOf l
      if holdsBody n F v ρ.body then
        ρ.head.foldl (fun (acc : Model × Bool) h =>
          let t := (h.1, v h.2.1, v h.2.2)
          if has acc.1 t then acc else (t :: acc.1, true)) acc
      else acc) acc) (F, false)

/-- 増えなくなるまで（fuel 回まで）繰り返す（closeK）。fuel は、可能な組の数 + 1 で足りる。 -/
def closeK (n nv : Nat) (rs : List Rule) : Nat → Model → Model
  | 0, F => F
  | fuel + 1, F =>
    let (F', ch) := stepK n nv rs F
    if ch then closeK n nv rs fuel F' else F'

/-- 層の割り当て（最小）。nrel 個の関係。収束しなければ none（層別できない）。 -/
def strata (nrel : Nat) (rs : List Rule) : Option (List Nat) :=
  let init := List.replicate nrel 0
  let rec go (fuel : Nat) (st : List Nat) : Option (List Nat) :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      let st' := rs.foldl (fun st ρ =>
        ρ.head.foldl (fun st h =>
          ρ.body.foldl (fun st lit =>
            match lit with
            | Lit.pos r _ _ => if st.getD r 0 > st.getD h.1 0 then st.set h.1 (st.getD r 0) else st
            | Lit.neg r _ _ => if st.getD r 0 + 1 > st.getD h.1 0 then st.set h.1 (st.getD r 0 + 1) else st
            | Lit.cnt r _ _ => if st.getD r 0 + 1 > st.getD h.1 0 then st.set h.1 (st.getD r 0 + 1) else st
            | Lit.neq _ _ => st) st) st) st
      if st' == st then some st else go fuel st'
  go (nrel + 3) init

def evalAll (n nv nrel : Nat) (facts : Model) (rs : List Rule) : Option Model :=
  match strata nrel rs with
  | none => none
  | some st =>
    let K := st.foldl max 0
    let fuel := nrel * n * n + 2
    some ((List.range (K + 1)).foldl (fun F k =>
      -- 頭ごとに層を見る（実験P6 の形式化: 頭の層が k の頭だけを導く）
      let layer := rs.filterMap (fun ρ => let hs := ρ.head.filter (fun h => st.getD h.1 0 == k); if hs.isEmpty then none else some { ρ with head := hs })
      closeK n nv layer fuel F) facts)

structure Case where
  n : Nat := 0
  facts : Model := []
  rules : List Rule := []

def toNat (s : String) : Nat := s.toNat!

def parseCases (lines : List String) : List Case :=
  let rec go (ls : List String) (cur : Case) (body : List Lit) (head : List (Nat × Nat × Nat)) (acc : List Case) : List Case :=
    match ls with
    | [] => acc.reverse
    | l :: rest =>
      let ws := (l.splitOn " ").filter (· ≠ "")
      match ws with
      | ["CASE"] => go rest {} [] [] acc
      | ["D", n] => go rest { cur with n := toNat n } body head acc
      | ["F", r, a, b] => go rest { cur with facts := (toNat r, toNat a, toNat b) :: cur.facts } body head acc
      | ["R"] => go rest cur [] [] acc
      | ["P", r, x, y] => go rest cur (body ++ [Lit.pos (toNat r) (toNat x) (toNat y)]) head acc
      | ["N", r, x, y] => go rest cur (body ++ [Lit.neg (toNat r) (toNat x) (toNat y)]) head acc
      | ["C", r, x, n] => go rest cur (body ++ [Lit.cnt (toNat r) (toNat x) (toNat n)]) head acc
      | ["Q", x, y] => go rest cur (body ++ [Lit.neq (toNat x) (toNat y)]) head acc
      | ["H", r, x, y] => go rest cur body (head ++ [(toNat r, toNat x, toNat y)]) acc
      | ["E"] => go rest { cur with rules := cur.rules ++ [{ body := body, head := head }] } [] [] acc
      | ["END"] => go rest {} [] [] (cur :: acc)
      | _ => go rest cur body head acc
  go lines {} [] [] []

def fmt (F : Model) : String :=
  let sorted := F.toArray.qsort (fun a b => a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 < b.2.2)))) |>.toList
  String.intercalate ";" (sorted.map (fun t => s!"{t.1},{t.2.1},{t.2.2}"))

def main : IO Unit := do
  let stdin ← IO.getStdin
  let mut lines : Array String := #[]
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    lines := lines.push line.trimAsciiEnd.toString
  let cases := parseCases lines.toList
  for c in cases do
    let nrel := 6
    match evalAll c.n 3 nrel c.facts c.rules with
    | none => IO.println "UNSTRAT"
    | some F => IO.println s!"OK {fmt F}"
