import Evidence.Reason.Solver

/-! Finds records that cannot hold together with an earlier one.

This is looked for by laying the differentiae side by side and not by a proof: each new record is held against all others, so one look has to be
cheap. What only a proof would find is missed here; for claims the proof is looked for. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- One asks for more of them than the other allows. -/
def Book.clash (b : Book) (ds es : List Dif) : Bool :=
  let over : Dif → Dif → Bool := fun (.mk q f u t) (.mk q' f' u' t') =>
    f == f' && u == u' && (q'.bounds.2.any (· < q.bounds.1)) && b.under t t'
  ds.any fun d => es.any fun e => over d e || over e d

/-- Can the two not hold together, if there is what they speak of? -/
def Book.disagree (b : Book) (s t : Statement) : Bool :=
  let against (s t : Statement) : Bool :=
    t.all && b.under s.subject t.subject &&
      let (g, ds) := b.flat s.subject
      let ds := if s.denied then ds else ds ++ (b.flat s.says).2
      if t.denied then b.under (.con g ds) t.says
      else (s.denied && b.under (.con g (ds ++ (b.flat t.says).2)) s.says) || b.clash ds (b.flat t.says).2
  s.norm == t.norm && (against s t || against t s)

def compare (i : Ident) (ds : List Dif) : CommandElabM Unit := do
  let name ← fresh i
  let b : Book := entries.getState (← getEnv)
  for d in ds do
    unless d.speaks do continue
    let .mk _ _ _ (.said norm all denied subject says) := d | continue
    let s : Statement := { norm, all, denied, subject, says }
    let against := (spoken.getState (← getEnv)).filter fun (_, t) => b.disagree s t
    unless against.isEmpty do logWarning m!"[WARN] word:{i.getId} / code:disagrees / with:{names (against.map fun (n, t) => ⟨n, t⟩)}"
    modifyEnv (spoken.addEntry · (name, s))

end Cscl
