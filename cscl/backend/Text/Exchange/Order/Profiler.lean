import Text.Exchange.Order.Loader

/-! What it takes to read a domain: how often memory is allocated, or how many instructions are run, counted by valgrind. What is allocated is counted at every check; what is worked out without allocating
anything is not seen there. Counted here it is, but that takes some fifty times as long, so it is asked for by itself. -/

set_option autoImplicit false

namespace Cscl

/-- What valgrind tells at its end: `I refs: 1,234`. -/
def instructionsIn (said : String) : Option Nat := (said.splitOn "\n").findSome? fun l => match l.splitOn "refs:" with
  | [a, n] => if (a.splitOn " I ").length == 2 then ((n.trimAscii.toString.splitOn " ").headD "").replace "," "" |>.toNat? else none
  | _ => none

/-- One domain, read as if it had never been read: no answer is taken from what is kept, and no model of an earlier version is looked at first, so that what
it takes hangs on nothing but the domain. Those it rests on are read before and are not counted. `within`: what the reading is run by. -/
def coldReading (place : System.FilePath) (within : List String := []) (tongue : String := "en") : IO (Except String String) := do
  let place := (place.toString.dropEndWhile (· == '/')).toString
  let refused (code : String) : Except String String := .error s!"[FAIL] domain:{(System.FilePath.mk place).fileName.getD ""} / code:{code}"
  let said ← load place tongue ""
  if said.any failed then return refused "refused"
  let (_, needed) ← neededFor place tongue
  if needed.isEmpty then return refused "not_a_domain"
  IO.FS.withTempDir fun dir => do
    let (one, text) := stepOf needed (← groundInputs tongue) tongue (shapeOf place tongue) (needed.size - 1) (dir / "models")
    IO.FS.writeFile (dir / "asked") text
    match within ++ [(← IO.appPath).toString, "read", (dir / "asked").toString, one] with
    | [] => return refused "not_counted"
    | cmd :: args =>
      let o ← try IO.Process.output { cmd, args := args.toArray } catch _ => return refused s!"no_{cmd}"
      return if o.exitCode == 0 then .ok (o.stdout ++ o.stderr) else refused "not_counted"

def instructionsOf (place : System.FilePath) : IO (Except String Nat) := do
  let said ← coldReading place ["valgrind", "--tool=cachegrind", "--cache-sim=no", "--cachegrind-out-file=/dev/null"]
  return said.bind fun t => match instructionsIn t with | some n => .ok n | none => .error s!"[FAIL] domain:{place.fileName.getD ""} / code:not_counted"

def allocationsOf (place : System.FilePath) : IO (Except String Nat) := do
  let name := place.fileName.getD ""
  return (← coldReading place).bind fun t => match (t.splitOn "\n").findSome? fun l =>
      if l.startsWith s!"[COST] of:domain:{name} / " then ((l.splitOn "allocations:")[1]?).bind fun r => ((r.splitOn " ").headD "").toNat? else none with
    | some n => .ok n
    | none => .error s!"[FAIL] domain:{name} / code:not_counted"

/-- Several, at the same time: what each takes, and how much that is in hundredths of the one before. Given in sizes that double, 200 is in
proportion and 400 the square. -/
def counted (what : String) (count : System.FilePath → IO (Except String Nat)) (places : List System.FilePath) : IO (Array String) := do
  let tasks ← places.mapM fun p => IO.asTask (count p) .dedicated
  let mut out := #[]
  let mut before : Option Nat := none
  for (p, t) in places.zip tasks do
    match ← IO.ofExcept t.get with
    | .error m => out := out.push m; before := none
    | .ok n =>
      let grown := (before.map fun b => s!" / hundredths_of_the_one_before:{100 * n / max 1 b}").getD ""
      out := out.push s!"[INFO] domain:{p.fileName.getD ""} / {what}:{n}{grown}"
      before := some n
  return out

def profile (places : List System.FilePath) : IO (Array String) := counted "instructions" instructionsOf places
def cost (places : List System.FilePath) : IO (Array String) := counted "allocations" allocationsOf places

end Cscl
