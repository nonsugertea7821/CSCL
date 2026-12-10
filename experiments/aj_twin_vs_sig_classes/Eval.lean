/-! 実験AJ: 実験AF の Dist・Twin の、計算できる版 -/

def distB (lit : Array Nat) (refs : Array (Array Nat)) : Nat → Nat → Nat → Bool
  | 0, x, y => lit[x]! != lit[y]! || refs[x]!.size != refs[y]!.size
  | k + 1, x, y => distB lit refs k x y ||
      (List.range refs[x]!.size).any (fun i => distB lit refs k refs[x]![i]! refs[y]![i]!)

def twinB (lit : Array Nat) (refs : Array (Array Nat)) (depth x y : Nat) : Bool :=
  !((List.range (depth + 1)).any (fun k => distB lit refs k x y))

def pairsB (lit : Array Nat) (refs : Array (Array Nat)) (depth : Nat) : List (Nat × Nat) :=
  let n := lit.size
  (List.range n).flatMap fun i => (List.range n).filterMap fun j =>
    if i < j && twinB lit refs depth i j then some (i, j) else none
