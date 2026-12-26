import Lean

/-! What is told on the line of a command: which command, and the words after it. The paths among them are of the directory it was told in,
while the backend stands in its own, where the dictionaries are. -/

set_option autoImplicit false

namespace Cscl

structure Order where
  command : String
  words : List String
  /-- The directory it was told in. -/
  at' : System.FilePath

/-- A path of the order, as it is found from anywhere. -/
def Order.path (o : Order) (p : String) : System.FilePath :=
  (if (p : System.FilePath).isAbsolute then (p : System.FilePath) else o.at' / p).normalize

/-- What a command says when its words are not those it takes. -/
def Order.usage (o : Order) (words : String) : String := s!"[FAIL] command:{o.command} / usage:\"{o.command} {words}\""

/-- What stands between two marks of a line, the first `a` and the last `b` after it; the rest of the line if there is no such `b`. -/
def between (a b line : String) : Option String :=
  match line.splitOn a with
  | _ :: l@(_ :: _) =>
    let l := a.intercalate l
    some (match l.splitOn b with
      | ps@(_ :: _ :: _) => b.intercalate ps.dropLast
      | _ => l)
  | _ => none

def failed (l : String) : Bool := (l.splitOn "[FAIL]").length > 1

/-- Goes on to say what was said, and whether it was well. -/
def tell (lines : Array String) : IO UInt32 := do
  for l in lines do IO.println l
  return if lines.any failed then 1 else 0

end Cscl
