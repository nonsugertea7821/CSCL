import Text.Exchange.Order.Announcer
import Text.Exchange.Order.Attester
import Text.Exchange.Order.Designer
import Text.Exchange.Order.Founder
import Text.Exchange.Order.Loader
import Text.Exchange.Order.Mutator
import Text.Exchange.Order.Noter
import Text.Exchange.Order.Profiler
import Text.Exchange.Order.Publisher
import Text.Exchange.Order.Surveyor
import Text.Exchange.Order.Tester
import Text.Exchange.Order.Trier
import Text.Exchange.Order.Watcher

/-! The way in: from the line of a command to the part that does it. -/

set_option autoImplicit false

open Lean

namespace Cscl

/-- What is asked may be long: `@file` has it read from there. -/
def spelled (o : Order) (w : String) : IO String := if w.startsWith "@" then IO.FS.readFile (o.path (w.drop 1).toString) else pure w

def choose (o : Order) : IO UInt32 := do
  match o.command, o.words with
  | "memory", more => tell (← memory (more.map o.path))
  | "reconcile", more => tell (← reconciled (more.map o.path))
  | "domain", [p] => tell (← load (o.path p) "en" "")
  | "domain", [p, t] => tell (← load (o.path p) t "")
  | "domain", [p, t, w] => tell (← load (o.path p) t (← spelled o w))
  | "domain", _ => tell #[o.usage "directory [language] [asked]"]
  | "hear", t :: ps :: d :: s :: more => tell (← heard t ((ps.splitOn ",").map o.path) [o.path d] (s :: more))
  | "hear", _ => tell #[o.usage "language source,source words sentence ..."]
  | "try", p :: d :: more => tell (← try' (o.path p) (o.path d) more)
  | "try", _ => tell #[o.usage "source words [sentence ...]"]
  | "mutate", [f, n] => tell (← mutate (o.path f) n none)
  | "mutate", [f, n, d] => tell (← mutate (o.path f) n (some (o.path d)))
  | "mutate", _ => tell #[o.usage "file definition [directory]"]
  | "trial", c :: f :: n :: d :: more =>
    if c == "cost" || c == "profile" then tell (← trial c (o.path f) n ((d :: more).map o.path)) else tell #[o.usage "cost|profile file definition directory ..."]
  | "trial", _ => tell #[o.usage "cost|profile file definition directory ..."]
  | "note", [k, n, r, s] => tell (← note k n r s none)
  | "note", [k, n, r, s, m, a] => tell (← note k n r s (some (m, a)))
  | "note", _ => tell #[o.usage "kind name reason[,reason] sentence [relation record]"]
  | "new", [p] => tell (← found (o.path p) p)
  | "new", _ => tell #[o.usage "domain/name"]
  | "cost", p :: more => tell (← cost ((p :: more).map o.path))
  | "cost", _ => tell #[o.usage "directory [directory ...]"]
  | "profile", p :: more => tell (← profile ((p :: more).map o.path))
  | "profile", _ => tell #[o.usage "directory [directory ...]"]
  | "write", [p, f] => tell (← publish (o.path p) (o.path f))
  | "write", _ => tell #[o.usage "domain/name file"]
  | "test", [p, f] => tell (← attest (o.path p) (o.path f))
  | "test", _ => tell #[o.usage "configuration/name file"]
  | "compare", [a, b] => tell (← versionDiff a (o.path a) (o.path b))
  | "compare", _ => tell #[o.usage "version|directory directory"]
  | "aims", [] => tell (← aims)
  | "aims", _ => tell #[o.usage ""]
  | "examples", [] => tell (← examples)
  | "examples", ["new"] => tell (← exemplify)
  | "examples", ["trial", out] => tell (← vacuous (o.path out))
  | "examples", _ => tell #[o.usage "[new]"]
  | "dependences", [] => tell (← dependences (".." / "library" / "standard"))
  | "dependences", [p] => tell (← dependences (o.path p))
  | "dependences", _ => tell #[o.usage "[library]"]
  | "surveys", [] => tell (← surveys (".." / "library" / "standard"))
  | "surveys", _ => tell #[o.usage ""]
  | "cases", [] => tell (← casesHeld)
  | "cases", _ => tell #[o.usage ""]
  | "shelvings", [] => tell (← shelvings)
  | "shelvings", _ => tell #[o.usage ""]
  | "compositions", [] => tell (← compositions "..")
  | "compositions", _ => tell #[o.usage ""]
  | "implementations", [] => tell (← implementations)
  | "implementations", _ => tell #[o.usage ""]
  | "renamings", [] => tell (← renamings (".." / "library" / "standard"))
  | "renamings", [p] => tell (← renamings (o.path p))
  | "renamings", _ => tell #[o.usage "[library]"]
  | "design", [s, d, w, out] => tell (← design (o.path s) (o.path d) (o.path w) (o.path out).toString none)
  | "design", [s, d, w, out, seen] => tell (← design (o.path s) (o.path d) (o.path w) (o.path out).toString (some (o.path seen)))
  | "design", _ => tell #[o.usage "source words sentences out [seen]"]
  | "observe", [p] => tell ((← observed (o.path p)).map Seen.said)
  | "observe", _ => tell #[o.usage "program"]
  | "commands", [d, p, b, of] => tell (← commands (o.path d) (o.path p) (b.toNat?.getD 0) of)
  | "commands", _ => tell #[o.usage "domains program byte domain"]
  | "read", f :: n :: more => tell (← readOnce (← IO.FS.readFile f) (.mkSimple n) (more.head?.map (·)))
  | "domains", [out] => tell (← rehearse (o.path out))
  | "check", [] => tell (← test (".." / ".cache" / "check"))
  | _, _ => tell #["[FAIL] command:cscl / commands:[aims, cases, check, commands, compare, compositions, cost, dependences, design, domain, domains, examples, hear, implementations, memory, mutate, new, note, observe, profile, reconcile, renamings, shelvings, surveys, test, trial, try, write]"]

end Cscl

/-- The backend stands beside the place it is built in. -/
def main (args : List String) : IO UInt32 := do
  let told ← IO.Process.getCurrentDir
  let bin ← IO.appDir
  IO.Process.setCurrentDir (bin / ".." / ".." / ".." / "cscl")
  Cscl.choose { command := args.headD "", words := args.drop 1, at' := told }
