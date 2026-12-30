import Text.Exchange.Order.Loader

/-! How many instructions it takes to read a domain, counted by valgrind. What is allocated is counted at every check; what is worked out without allocating
anything is not seen there. Counted here it is, but that takes some fifty times as long, so it is asked for by itself. -/

set_option autoImplicit false

namespace Cscl

/-- What valgrind tells at its end: `I refs: 1,234`. -/
def instructionsIn (said : String) : Option Nat := (said.splitOn "\n").findSome? fun l => match l.splitOn "refs:" with
  | [a, n] => if (a.splitOn " I ").length == 2 then ((n.trimAscii.toString.splitOn " ").headD "").replace "," "" |>.toNat? else none
  | _ => none

/-- One domain, read as if it had never been read; those it rests on are read before and are not counted. -/
def instructionsOf (place : System.FilePath) (tongue : String := "en") : IO (Except String Nat) := do
  let place := (place.toString.dropEndWhile (· == '/')).toString
  let refused (code : String) : Except String Nat := .error s!"[FAIL] domain:{(System.FilePath.mk place).fileName.getD ""} / code:{code}"
  let said ← load place tongue ""
  if said.any failed then return refused "refused"
  let (_, needed) ← neededFor place tongue
  if needed.isEmpty then return refused "not_a_domain"
  IO.FS.withTempDir fun dir => do
    let (one, text) := stepOf needed (← groundInputs tongue) tongue (shapeOf place tongue) (needed.size - 1) (dir / "models")
    IO.FS.writeFile (dir / "asked") text
    let tool := ["--tool=cachegrind", "--cache-sim=no", "--cachegrind-out-file=/dev/null", (← IO.appPath).toString]
    let o ← try IO.Process.output { cmd := "valgrind", args := (tool ++ ["read", (dir / "asked").toString, one]).toArray } catch _ => return refused "no_valgrind"
    return match instructionsIn o.stderr with | some n => .ok n | none => refused "not_counted"

/-- Several, at the same time: what each takes, and how much that is in hundredths of the one before. Given in sizes that double, 200 is in
proportion and 400 the square. -/
def profile (places : List System.FilePath) : IO (Array String) := do
  let tasks ← places.mapM fun p => IO.asTask (instructionsOf p) .dedicated
  let mut out := #[]
  let mut before : Option Nat := none
  for (p, t) in places.zip tasks do
    match ← IO.ofExcept t.get with
    | .error m => out := out.push m; before := none
    | .ok n =>
      let grown := (before.map fun b => s!" / hundredths_of_the_one_before:{100 * n / max 1 b}").getD ""
      out := out.push s!"[INFO] domain:{p.fileName.getD ""} / instructions:{n}{grown}"
      before := some n
  return out

end Cscl
