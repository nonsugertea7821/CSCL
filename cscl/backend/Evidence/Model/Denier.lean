import Evidence.Model.Holder

/-! Takes statements and one more, and gives a model in which the first hold and the last does not. -/

set_option autoImplicit false

open Lean Meta Elab Command

namespace Cscl

/-- The numbers at the edges of what all of these allow: what is to fall under it (`true`) and what is not. None, if one of them speaks of
more than numbers. -/
def Sight.edgesOf (s : Sight) (ts : List (Target × Bool)) : List Nat := Id.run do
  -- One that is told as it is, and nothing else but such: there is nothing to look for.
  let only := ts.all fun | (.lit _, _) => true | _ => false
  if let (true, some n) := (only, ts.findSome? fun | (.lit n, true) => some n | _ => none) then
    return if ts.all fun | (.lit m, yes) => (n == m) == yes | _ => false then [n] else []
  let lits := ts.filterMap fun | (.lit n, _) => some n | _ => none
  let top := lits.foldl max 9 + 3
  let d : PartialModel := (List.range (top + 1)).foldl (fun d n => (d.number n).1) {}
  let ok (n : Nat) := ts.all fun | (.lit m, yes) => (n == m) == yes | (t, yes) => s.counts d t n [] == some yes
  let all := (List.range top).map ok
  let at' (n : Nat) := all.getD n false
  (List.range top).filter fun n => at' n && (n == 0 || !at' (n - 1) || (n + 1 < top && !at' (n + 1)))

/-- Is it told that there is a line and that there is none? -/
def Target.against (t : Target) (b : Sight) : Bool := match t with
  | .con _ ds => ds.any fun (.mk q r u t) => q == .no && b.isWord t && ds.any fun (.mk q' r' u' _) => r == r' && u == u' && 0 < q'.bounds.1
  | _ => false

/-- "It goes to none that is such" is told by where it goes: to one that lacks a differentia of these. A number that is only told of is
taken at the edges, or left open for what else is told to settle. Each way is one case of what was told, not all of it. -/
partial def Sight.ways (b : Sight) (t : Target) : List Target := match t with
  | .con g ds =>
    -- "None that is so" is also said of the one that is told of already: that one is not so.
    let same := ds.zipIdx.findSome? fun (d, i) => match d with
      | .mk .no r u (.con h es) => ds.zipIdx.findSome? fun (d', j) => match d' with
        | .mk .some r' u' (.con h' fs) => if r == r' && u == u' && h == h' && !es.isEmpty && !b.numeric (.con h es) then
            some ((es.flatMap Dif.denials).map fun e => Target.con g ((ds.set j (.mk .some r u (.con h (fs ++ [e])))).eraseIdx i)) else none
        | _ => none
      | _ => none
    let same := (same.getD []).filter fun t => match t with | .con _ ds => !ds.any (fun | .mk .some _ _ t => t.against b | _ => false) | _ => true
    -- All that is told of the numbers one line goes to is met by one number.
    let ofNumber : Dif → Option (Name × Target × Bool) := fun (.mk q r u t) =>
      if u || b.isGiven r || b.isWord t || !(q == .no || q == .some) || !(match t with | .lit _ => true | t => b.numeric t) then none else some (r, t, q == .some)
    let told := ds.filterMap ofNumber
    let lines := (told.map (·.1)).eraseDups.filterMap fun r =>
      match b.edgesOf ((told.filter (·.1 == r)).map (·.2)) with | [] => none | ns => some (r, ns)
    let ds := ds.filter fun d => !(ofNumber d).any fun (r, _) => lines.any (·.1 == r)
    let first := lines.foldl (init := [[]]) fun ls (r, ns) => ls.flatMap fun l => ns.map fun n => l ++ [Dif.mk .some r false (.lit n)]
    let choices : List (List (List Dif)) := first :: ds.map fun d => (dif d).map ([·]) ++ two d
    -- All ways of all of them together are as many as their product. Where that is much, one is chosen at a time and the others stay as they were
    -- told: then they are as many as their sum.
    -- The one told of already is then left as it is too: to look at all else again for each way it is not so grows as a power of how deep it goes.
    let few := (choices.map (·.length)).foldl (· * ·) 1 ≤ (400 : Nat)
    let all := if few then choices.foldl (init := [[]]) fun ls l => ls.flatMap fun k => l.map (k ++ ·) else
      let told := first.headD [] :: ds.map ([·])
      told.flatten :: choices.zipIdx.flatMap fun (l, i) => l.map fun k => (told.set i k).flatten
    (if few then same.flatMap b.ways else same) ++ all.map (.con g)
  | t => [t]
where
  -- Two numbers are any two, so the first two will do.
  two : Dif → List (List Dif)
    | .mk q r u t => if q == .least 2 && !u && b.isWord t && b.numeric t then [[.mk .some r u (.lit 0), .mk .some r u (.lit 1)]] else []
  dif : Dif → List Dif
    | .mk q r u t =>
      let d := Dif.mk q r u t
      if b.isWord t || b.isGiven r || b.numeric t || (match t with | .con .. => false | _ => true) then [d] else
      if q == .no then
        let (g, es) := b.flat t
        -- That there is none at all is the least there is to build, so it comes first: only the first few of all ways are looked at.
        d :: ((es.flatMap Dif.denials).flatMap fun e => (b.ways (.con g [e])).map fun t => .mk .some r u t) ++ [.mk .some r u (.word g)]
      else if q == .some then (b.ways t).map fun t => .mk .some r u t
      else [d]

/-- Tell of a thing of the concept `g` that is spoken of in `t` what else is told: of the thing itself, or of one it goes to. -/
def Target.telling (t : Target) (g : Name) (more : List Dif) : List Target := match t with
  | .con h ds => (if g == h then [.con h (ds ++ more)] else []) ++ (List.range ds.length).filterMap fun i => match (ds[i]? : Option Dif) with
    | some (Dif.mk .some r u (Target.con k es)) => if k == g then some (.con h (ds.set i (.mk .some r u (.con k (es ++ more))))) else none
    | _ => none
  | _ => []

/-- What a thing is of which the statement does not hold. -/
def Book.against (b : Book) (s : Statement) : List Target :=
  if !s.all then [] else
  let (g, ds) := b.flat (b.deep s.subject)
  let (_, es) := b.flat (b.deep s.says)
  if s.denied then [.con g (ds ++ es)] else (es.flatMap Dif.denials).map fun e => .con g (ds ++ [e])

/-- The same model with every number one later. -/
def PartialModel.later (d : PartialModel) : PartialModel :=
  { d with elements := d.elements.map (fun | .number n => .number (n + 1) | s => s), numbers := {}, kept := 0 }

/-- The same model with one line going to another number. -/
def PartialModel.moved (d : PartialModel) (b : Book) : List PartialModel :=
  let near := d.nearby 1 1
  (List.range d.elements.size).flatMap fun i => (d.at' i).toList.flatMap fun (r, u, j) => match d.elements[j]? with
    | some (ModelElement.number n) => if u || b.isGiven r then [] else (near.filter (· != n)).map fun m =>
      let less := { d with lines := (d.lines.modify i (·.erase (r, false, j))).modify j (·.erase (r, true, i)) }
      let (e, k) := less.number m
      e.line r i k
    | _ => []

/-- Is it told that a line is there and that none is, or that it goes to two numbers, where `one` says that it goes to one at most? -/
partial def Book.cannotBe (b : Book) (one : Name → Bool) : Target → Bool
  | .con _ ds =>
    let lits (r : Name) := (ds.filterMap fun (d : Dif) => match d with | .mk .some r' false (.lit n) => if r == r' then some n else none | _ => none).eraseDups
    ds.any fun (.mk q r u t) => (q == .no && b.isWord t && ds.any fun (.mk q' r' u' _) => r == r' && u == u' && 0 < q'.bounds.1) ||
      (!u && one r && 1 < (lits r).length) || (0 < q.bounds.1 && b.cannotBe one t)
  | _ => false

/-- The numbers that are told outright. -/
partial def Target.exact : Target → List Nat
  | .lit n => [n]
  | .con _ ds => ds.flatMap fun (.mk _ _ _ t) => t.exact
  | .said _ _ _ s t => s.exact ++ t.exact
  | _ => []

/-- The number `n` in the place of the thing that is `k` things further out. -/
partial def Target.at (n : Nat) (k : Nat) : Target → Target
  | .outer j g => if j == k then .lit n else .outer j g
  | .con g ds => .con g (ds.map fun (.mk q r u t) => .mk q r u (t.at n (k + 1)))
  | t => t

/-- What is told of a number is told, for one number, of the things that go to it, and of those they go to. -/
def Book.ofNumber (b : Book) (ns : List Nat) (t : Target) : List Target := match t with
  | .con g ds => if !b.numeric (.word g) then [t] else t :: ns.flatMap fun n => ds.flatMap fun d => match d with
    | .mk .some r true (.con h es) =>
      let es := es.map fun (.mk q r u t) => Dif.mk q r u (t.at n 1)
      .con h (es ++ [.mk .some r false (.lit n)]) :: es.filterMap fun e => match e with
        | .mk .some _ _ (.con h' fs) => some (.con h' fs)
        | _ => none
    | _ => []
  | t => [t]

/-- The first `n` of what `f` gives for all of these, where no more of it is made than is taken. -/
def upTo {α β : Type} (n : Nat) (f : α → List β) : List α → List β
  | [] => []
  | x :: xs => if n == 0 then [] else
    let ys := (f x).take n
    ys ++ upTo (n - ys.length) f xs

/-- Every way in which `s` does not hold. It is the same whichever statements are to hold, so it is told once for all of them. -/
def Book.startsOf (b : Book) (s : Statement) : List Target := (b.against s).flatMap b.sight.ways

/-- A case in which `rs` hold and `s` does not, built from what breaks `gone`. -/
@[specialize] def Book.withoutM {m : Type → Type} [Monad m] (stop : m Bool) (b : Book) (rs : Array Record) (gone : Option Record) (s : Statement) (tries : Nat := 40)
    (starts : List Target := b.startsOf s) : m (Option PartialModel) :=
  let rules := Book.rules rs b
  let seen := b.sight
  -- Of each kind of case only so many are looked at.
  let many := tries * 10
  -- What breaks the statement, also with what a rule then asks for: there the rest can be told.
  let wider (t : Target) : List Target := match t with
    | .con g ds => rules.filterMap fun (s, es) =>
      let (h, cs) := b.flat (b.deep s)
      if h == g && es.any (fun | .mk .some _ _ (.con ..) => true | _ => false) then some (.con g (ds ++ cs ++ es.map b.deepDif)) else none
    | _ => []
  let near := b.against s
  let far := near.flatMap wider
  let against (r : Record) := (b.against r.what).flatMap (b.ofNumber (s.subject.exact ++ s.says.exact).eraseDups)
  let told : List (List Target) := match gone with
    -- Any case will do, so those are tried too that another statement speaks of; and a number is looked for in the case of something else.
    | none => if b.numeric s.subject then rs.toList.filterMap fun r => if b.numeric r.what.subject then none else some [r.what.subject] else
      starts :: rs.toList.map fun r => match b.deep r.what.subject with
        | .con g ds => upTo many (fun (t : Target) => t.telling g ds) starts
        | _ => []
    | some r => ((against r).map fun (v : Target) => upTo many (fun (v : Target) => match v with
      | .con g ds => upTo many (fun (t : Target) => t.telling g ds) starts
      | _ => []) (seen.ways v))
  -- Told together first, and the numbers chosen then. These are larger, so they are looked at last.
  let more (_ : Unit) : List (List Target) := match gone with
    | none => []
    | some r => (against r).map fun (v : Target) => match v with
        | .con g ds => upTo many seen.ways ((near ++ far).flatMap fun (t : Target) => t.telling g ds)
        | _ => []
  let sight := b.sight
  let whole := rules.map fun (s, ds) => (b.deep s, ds.map b.deepDif)
  let roots := b.roots.sight
  let laid (s : Statement) := ({ s with subject := b.deep s.subject, says := b.deep s.says }, b.numeric s.subject)
  let goal := (laid s).1
  let rests := rs.map fun (r : Record) => laid r.what
  -- `first`: what is most likely not to hold is looked at first.
  let broken (d : PartialModel) (first : Array (Statement × Bool) := #[]) : Option PartialModel := do
    let e := d.numbered
    -- One thing that is spoken of and of which it is not so.
    let fails (s : Statement) := s.all && (List.range e.elements.size).any fun i =>
      sight.counts e s.subject i [] == some true && sight.counts e s.says i [] == some s.denied
    guard (fails goal)
    -- Of the numbers themselves only what is built is told.
    guard (← first.allM fun (r, ofNumber) => sight.holdsIn (if ofNumber then d else e) r)
    guard (← rests.allM fun (r, ofNumber) => sight.holdsIn (if ofNumber then d else e) r)
    -- The numbers that were put in to count over break nothing either.
    guard (!rests.any fun (r, ofNumber) => ofNumber && fails r)
    return d
  -- Of what there is at most one, all that is told of it is told together; what is told against itself is not built.
  let one (r : Name) (u : Bool) := rules.any fun (_, ds) => ds.any fun (.mk q r' u' t) => r == r' && u == u' && b.isWord t && q.bounds.2 == some 1
  let sorted (told : List (List Target)) := told.flatMap fun ts =>
    let ts := ((ts.take many).map (Target.joined one)).filter fun t => !b.cannotBe (one · false) t
    (ts.foldl (fun out t => if out.any t.beq then out else out ++ [t]) []).take tries
  -- As it is built; or, where several numbers would do, with another one in one place. Each is built once.
  -- There is as much to choose as there are things that are told of: with a fixed number of steps a case of many things would never be built whole.
  let rec look (ts : List (Target × Bool)) (built : List PartialModel) : m (Option PartialModel) := match ts with
    | [] => pure (built.reverse.findSome? fun d => (broken d.later).orElse fun _ => 
      -- With one number moved, what did not hold before is what has to hold now.
      let e := d.numbered
      let bad := rests.filter fun (r, ofNumber) => sight.holdsIn (if ofNumber then d else e) r != some true
      (d.moved b).findSome? (broken · bad))
    | (t, fresh) :: ts => do
      if ← stop then return none
      match b.findModelBy roots [t] whole (branching := true) (fresh := fresh) (steps := 100 + 40 * t.things) with
      | none => look ts built
      | some d => match broken d with
        | some d => return some d
        | none => look ts (d :: built)
  let search (told : List (List Target)) := look ((sorted told).flatMap fun t => [(t, false), (t, true)]) []
  do
    if let some d ← search told then return some d
    search (more ())

def Book.without (b : Book) (rs : Array Record) (gone : Option Record) (s : Statement) (tries : Nat := 40) : Option PartialModel :=
  Id.run (b.withoutM (pure false) rs gone s tries)

end Cscl
