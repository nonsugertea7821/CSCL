import Text.Exchange.Order.Loader

/-! Checks a program and writes it out as a file that the system runs by itself. Nothing is written unless all holds and the file is the only
one there can be. -/

set_option autoImplicit false

namespace Cscl

def runnable (file : System.FilePath) : IO Unit :=
  let all : IO.AccessRight := { read := true, «write» := true, execution := true }
  IO.setAccessRights file { user := all, group := { all with «write» := false }, other := { all with «write» := false } }

def publish (domain file : System.FilePath) : IO (Array String) := do
  if ← file.pathExists then IO.FS.removeFile file
  let said ← load domain "en" s!"write runnable by assembly.part_of assembly.stands_at assembly.worth assembly.followed_by to {file.toString.quote}"
  let said := said.filter fun l => ["FAIL", "OPEN", "error", "bytes:", "hold_together"].any fun w => (l.splitOn w).length > 1
  unless ← file.pathExists do return said.push s!"[FAIL] command:write / code:not_written / of:{domain}"
  runnable file
  return said

end Cscl
