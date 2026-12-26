import Evidence.Model.Holder
import Evidence.Model.Sampler

/-! Takes many statements and gives one drawing in which all of them hold and each is about something. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- Is there a drawing in which the premises hold and `s`, said of every thing, does not? Then it does not follow from them. -/
def Book.drawnAgainst (b : Book) (rs : Array Record) (s : Statement) : Bool :=
  s.all && (b.denying s.subject s.says s.denied).any fun x => [false, true].any fun fresh => b.drawnWith rs x (fresh := fresh) fun d => (b.holdsIn d s).map (!·)

/-- "Every number": there are numbers in every drawing, so none has to be made for it. -/
def Book.anyNumber (b : Book) (s : Target) : Bool := b.numeric s && (b.flat s).2.isEmpty

/-- One drawing in which all of them hold, and each is about something. -/
def Book.drawnTogether (b : Book) (rs : Array Record) : Bool :=
  let b := b.bare
  [false, true].any fun fresh =>
    ((b.drawingOf ((rs.toList.map (·.what.subject)).filter fun s => !b.anyNumber s) (Book.rules rs b) (grown := true) (fresh := fresh)).bind fun d => b.allHold d rs.toList).getD false

mutual
/-- Does what is told of the things themselves stay as it is, when another drawing that shares nothing but the numbers is laid beside it?
A number then has more lines than before, so what is counted along them has to be tied, thing by thing, to one that is spoken of already:
what is tied to it so is in its own drawing. -/
partial def Book.alone (b : Book) (t : Target) : Bool := match t with
  | .con .. => (b.flat t).2.all fun d => b.aloneDif d
  | .word _ => (b.flat t).2.all fun d => b.aloneDif d
  | .said .. => false
  | _ => true
partial def Book.aloneDif (b : Book) : Dif → Bool
  | .mk q r u t =>
    let ofNumber := u && ((b.find? (·.name == r)).bind (·.ends)).any fun (_, y) => b.numeric (.word y)
    b.alone t && (!ofNumber || b.isGiven r || b.tied t)
partial def Book.tied (b : Book) (t : Target) : Bool := match t with
  | .outer _ n => n != .anonymous && !b.numeric (.word n)
  | .con .. => !b.numeric t && (b.flat t).2.any fun (.mk q _ _ t) => 0 < q.bounds.1 && b.tied t
  | _ => false
end

mutual
partial def Target.speaksOf (ns : List Name) : Target → Bool
  | .word n => ns.contains n
  | .con g ds => ns.contains g || ds.any (Dif.speaksOf ns)
  | _ => false
partial def Dif.speaksOf (ns : List Name) : Dif → Bool
  | .mk _ _ _ t => t.speaksOf ns
end

/-- Do all hold in the drawing, and is there an `s` in it? -/
def Book.stillCase (b : Book) (rs : Array Record) (s : Target) (d : Drawing) : Bool :=
  let s := b.deep s
  let sight := b.bare.sight
  ((List.range d.spots.size).any fun i => sight.counts d s i [] == some true) && b.bare.allHold d rs.toList == some true

/-- Is there a case of `s` in which all hold? Drawn for itself first; else as a part of what is defined by it, the last defined first: what
stands in a row with others may have no case but there. -/
def Book.caseFor (b : Book) (rs : Array Record) (s : Target) : Option Drawing :=
  let bare := b.bare
  let rules := Book.rules rs bare
  let alone := [false, true].findSome? fun fresh => (bare.drawing s rules (grown := true) (fresh := fresh)).bind fun (d, _) =>
    if bare.allHold d rs.toList == some true then some d else none
  alone.orElse fun _ => Id.run do
    let head := match s with | .word n | .con n _ => n | _ => .anonymous
    let wider := b.foldl (init := [head]) fun ns e => match e.form with
      | some (g, ds) => if (Target.con g ds).speaksOf ns then e.name :: ns else ns
      | none => ns
    return (wider.filter (· != head)).take 2 |>.findSome? fun w => [false, true].findSome? fun grown =>
      (bare.drawing (.word w) rules (grown := grown)).bind fun (d, _) => if b.stillCase rs s d then some d else none

/-- The same words, telling the same: a name can be given again after what had it was refused. -/
def Record.same (r q : Record) : Bool :=
  r.name == q.name && r.what.norm == q.what.norm && r.what.all == q.what.all && r.what.denied == q.what.denied &&
    r.what.subject.beq q.what.subject && r.what.says.beq q.what.says

/-- Cases that were drawn before, by the word they were drawn for. Each is held against all that is laid down whenever it is used. -/
initialize drawnBefore : IO.Ref (Std.HashMap String (Drawing × List Record)) ← IO.mkRef {}

/-- Those of them that are not among what was seen. -/
def unseen (rs : Array Record) (seen : List Record) : List Record :=
  let by' : Std.HashMap Name (List Record) := seen.foldl (fun m r => m.insert r.name (r :: m.getD r.name [])) {}
  rs.toList.filter fun r => !(by'.getD r.name []).any r.same

/-- Has each of them a case in which all hold, and can these cases be laid side by side? Then there is one of all. -/
def Book.drawnBeside (b : Book) (rs : Array Record) : CommandElabM Bool := do
  let before ← drawnBefore.get
  unless rs.all (fun r => (before[toString r.name]?.any fun (_, seen) => seen.any r.same) || r.what.all && !r.what.denied && !b.numeric r.what.subject && b.alone r.what.subject && b.alone r.what.says) do return false
  let sight := b.bare.sight
  -- What was seen to hold in a case holds: only what is laid down since is looked at.
  let mut good : Array Drawing := #[]
  let mut left : Array Record := #[]
  for r in rs do
    match (← drawnBefore.get)[toString r.name]? with
    | some (d, seen) =>
      let new := unseen rs seen
      if sight.allHold d new == some true then
        unless new.isEmpty do
          drawnBefore.modify (·.insert (toString r.name) (d, seen ++ new))
          good := good.push d
      else left := left.push r
    | none => left := left.push r
  -- What the longest word stands for is drawn as it is, with nothing chosen: if all holds in it, it is a case of all that it is about.
  if 1 < left.size then
    let sizes := (b.filter (·.form.isSome)).map fun e => ((b.deep (.word e.name)).parts, e.name)
    if let some (_, w) := sizes.foldl (init := none) fun (m : Option (Nat × Name)) x => if m.any (x.1 ≤ ·.1) then m else some x then
      if let some (d, _) := b.bare.drawing (.word w) (Book.rules rs b.bare true) then
        if sight.allHold d rs.toList == some true then good := good.push d
  -- One case has room for many: the last laid down is drawn first, for it stands on the most, and the others are looked for in it.
  for r in left.reverse do
    let there (d : Drawing) := (List.range d.spots.size).any fun i => sight.counts d r.what.subject i [] == some true
    let some d := (good.find? there).orElse fun _ => b.caseFor rs r.what.subject | return false
    unless good.any there do good := good.push d
    drawnBefore.modify (·.insert (toString r.name) (d, rs.toList))
  return true

/-- Is there a case in which all of them hold, and each is about something? Then they do not go against each other. -/
def agree (rs : Array Record) : CommandElabM Bool := do
  let b : Book := entries.getState (← getEnv)
  let there (w : World) := rs.toList.mapM fun r => do return Holds.or (← (w.things r.what.subject).mapM (w.fits r.what.subject))
  -- Each for itself first: that is one small case more, and one large case only where they cannot be laid side by side.
  if (← b.drawnBeside rs) || b.drawnTogether rs then return true
  return (World.find b (rs.map (·.what)) there []).isSome

end Cscl
