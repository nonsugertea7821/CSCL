import Lean

/-! The demand of uniqueness and the norm as one check inside Lean. `@[word]` accepts a definition only if
1. it is made of what Lean has on its own and of earlier words,
2. its content is not the content of an earlier word, also not with its places turned round, and
3. what must be known to understand it stays within fixed bounds.

Two contents are the same when they differ only by names of variables, by words written out, and by order and
repetition: of the parts of "and" and "or", of premises, of neighbouring "there is" and "for all", and of the two
sides of "=" and "↔". The rest is left to Lean's own equality. Statements that are equivalent only by a proof
are different contents. -/

set_option autoImplicit false

open Lean Meta

namespace Cscl

initialize words : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun a => a.foldl (· ++ ·) #[] }

/-! What is outside Lean: people, documents, events. Nothing is known of such a thing but what is said of it in CSCL, so
the `n`th kind and the `n`th link are left open. What is proved of them holds whatever they are. -/
opaque Outside : Type
opaque kindOf : Outside → Nat
/-- What can be spoken of: a thing outside, or a number, of which Lean knows all. -/
inductive Element where
  | outside (x : Outside)
  | number (n : Nat)
/-- Each thing outside is of one kind, so what is of one kind is of no other; a number is of none of them. -/
def objectOf : Element → Option Nat
  | .outside x => some (kindOf x)
  | .number _ => none
def object (n : Nat) (x : Element) : Prop := objectOf x = some n
def Number (x : Element) : Prop := objectOf x = none
/-- `y` is the number that comes next after `x`. -/
def Successor (x y : Element) : Prop := ∃ n, x = .number n ∧ y = .number (n + 1)
/-- `x` is a number that comes some steps before `y`. No sentence can say it with the one step alone, so it is given with it. -/
def Below (x y : Element) : Prop := ∃ m n, x = .number m ∧ y = .number n ∧ m < n
opaque morphism : Nat → Element → Element → Prop
/-- A sentence is a thing outside like others; what it says is its content. That it says so does not make it so. -/
def Sentence (x : Element) : Prop := object 0 x
opaque content : Element → Prop → Prop
/-- Every one of these is one of those. -/
def Every {α : Type} (a b : α → Prop) : Prop := ∀ x, a x → b x
/-- There are `n` of them. For few of them the notation names each one; many are taken as a list. -/
def Many (n : Nat) (p : Element → Prop) : Prop := ∃ l : List Element, l.length = n ∧ l.Nodup ∧ ∀ x ∈ l, p x
/-- What someone wants to hold. Nothing follows from it about what holds. -/
opaque ToHold : Prop → Prop

/-- What Lean has on its own: the constants of its core library, but no gap in a proof. -/
def given (env : Environment) (n : Name) : Bool :=
  [``Element, ``Element.number, ``Outside, ``kindOf, ``objectOf, ``object, ``Number, ``Successor, ``Below, ``morphism, ``ToHold, ``Sentence, ``content, ``Many].contains n || n != ``sorryAx && match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!.getRoot == `Init
  | none => false

/-- One step to the shape of a statement: words written out, `≠` as "not" and "=". -/
partial def shape (ws : Array Name) (e : Expr) : MetaM Expr := do
  let e := (← instantiateMVars e).headBeta.consumeMData
  match e.getAppFn with
  | .const n _ =>
    if ws.contains n || n == ``Ne || n.getPrefix == `Cscl.Said then
      match ← delta? e with
      | some e => shape ws e
      | none => return e
    else return e
  | _ => return e

/-- The parts under one connective, without its neutral element. -/
partial def parts (ws : Array Name) (op unit : Name) (e : Expr) : MetaM (Array Expr) := do
  let e ← shape ws e
  match e.getAppFnArgs with
  | (f, #[a, b]) => if f == op then return (← parts ws op unit a) ++ (← parts ws op unit b) else return #[e]
  | _ => return if e.isConstOf unit then #[] else #[e]

inductive Binder where | ex | all
  deriving BEq

/-- Take the neighbouring binders of one kind off, as variables in the context. -/
partial def openAll {α : Type} (ws : Array Name) (b : Binder) (e : Expr) (xs : Array Expr)
    (k : Array Expr → Expr → MetaM α) : MetaM α := do
  let e ← shape ws e
  match b, e.getAppFnArgs, e with
  | .ex, (``Exists, #[t, p]), _ => withLocalDeclD `x t fun x => openAll ws b (mkApp p x).headBeta (xs.push x) k
  | .all, _, .forallE _ t c _ =>
    if c.hasLooseBVars then withLocalDeclD `x t fun x => openAll ws b (c.instantiate1 x) (xs.push x) k else k xs e
  | _, _, _ => k xs e

/-- The premises and the conclusion of an implication. -/
partial def premises (ws : Array Name) (e : Expr) (hs : Array Expr) : MetaM (Array Expr × Expr) := do
  let e ← shape ws e
  match e with
  | .forallE _ h c _ => if c.hasLooseBVars then return (hs, e) else premises ws c (hs ++ (← parts ws ``And ``True h))
  | _ => return (hs, e)

partial def orders (xs : List Expr) : List (List Expr) :=
  match xs with
  | [] => [[]]
  | xs => (List.range xs.length).flatMap fun i => (orders (xs.eraseIdx i)).map (xs[i]! :: ·)

/-- Does some order of `xs` fit `ys` in its types and make `ok` true? -/
def someOrder (xs ys : Array Expr) (ok : Array Expr → MetaM Bool) : MetaM Bool := do
  if xs.size != ys.size then return false
  if xs.size > 6 then throwError "[FAIL] code:too_many_variables / count:{xs.size} / limit:6"
  (orders xs.toList).anyM fun zs => do
    let fits ← (zs.zip ys.toList).allM fun (x, y) => do isDefEq (← inferType x) (← inferType y)
    unless fits do return false
    ok zs.toArray

mutual
partial def sameSet (ws : Array Name) (xs ys : Array Expr) : MetaM Bool := do
  let covers (us vs : Array Expr) := us.allM fun u => vs.anyM fun v => same ws u v
  return (← covers xs ys) && (← covers ys xs)

/-- The same content, for statements. -/
partial def same (ws : Array Name) (a b : Expr) : MetaM Bool := do
  let xs ← parts ws ``And ``True a
  let ys ← parts ws ``And ``True b
  if xs.size != 1 || ys.size != 1 then return ← sameSet ws xs ys
  let (a, b) := (xs[0]!, ys[0]!)
  let xs ← parts ws ``Or ``False a
  let ys ← parts ws ``Or ``False b
  if xs.size != 1 || ys.size != 1 then return ← sameSet ws xs ys
  match a.getAppFnArgs, b.getAppFnArgs with
  | (``Not, #[a]), (``Not, #[b]) => same ws a b
  | (``Eq, #[t, a, a']), (``Eq, #[u, b, b']) =>
    unless ← isDefEq t u do return false
    return ((← sameTerm ws a b) && (← sameTerm ws a' b')) || ((← sameTerm ws a b') && (← sameTerm ws a' b))
  | (``Iff, #[a, a']), (``Iff, #[b, b']) =>
    return ((← same ws a b) && (← same ws a' b')) || ((← same ws a b') && (← same ws a' b))
  | (``Exists, _), (``Exists, _) => under .ex a b
  | _, _ =>
    -- A premise that is `True` is dropped, so `c` and `d` can be shorter without a premise left.
    let (hs, c) ← premises ws a #[]
    let (ks, d) ← premises ws b #[]
    if !hs.isEmpty || !ks.isEmpty then return (← sameSet ws hs ks) && (← same ws c d)
    if c.isForall && d.isForall then under .all c d
    else if a.isForall || b.isForall then if c.isForall || d.isForall then return false else same ws c d
    else sameTerm ws a b
where under (k : Binder) (a b : Expr) : MetaM Bool :=
  openAll ws k a #[] fun xs a' => openAll ws k b #[] fun ys b' =>
    someOrder xs ys fun zs => same ws (a'.replaceFVars zs ys) b'

/-- The same content, for things. -/
partial def sameTerm (ws : Array Name) (a b : Expr) : MetaM Bool := do
  let write (e : Expr) : MetaM Expr := deltaExpand e ws.contains
  isDefEq (← write a) (← write b)
end

/-- The same content, for changes: written out in full they are the same expression. Two programs that come to the same
by different steps are kept apart, for one concept may have several codes. -/
def sameChange (ws : Array Name) (a b : Expr) : MetaM Bool := do
  let write (e : Expr) : MetaM Expr := do Core.betaReduce (← deltaExpand e ws.contains)
  return (← write a) == (← write b)

/-- `some false`: the same content; `some true`: the same content with the places turned round. -/
def sameWord (ws : Array Name) (a b : Name) : MetaM (Option Bool) := do
  let ca ← getConstInfo a
  let cb ← getConstInfo b
  if ca.levelParams.length != cb.levelParams.length then return none
  let us := ca.levelParams.map mkLevelParam
  forallTelescope ca.type fun xs r => forallTelescope (cb.instantiateTypeLevelParams us) fun ys r' => do
    if xs.size != ys.size || !(← isDefEq r r') then return none
    let ws := ws.push a
    let eq (zs : Array Expr) : MetaM Bool :=
      let e := (mkAppN (mkConst a us) xs).replaceFVars zs ys
      let e' := mkAppN (mkConst b us) ys
      if r.isProp then same ws e e' else sameChange ws e e'
    let fits ← (xs.zip ys).allM fun (x, y) => do isDefEq (← inferType x) (← inferType y)
    if fits then if ← eq xs then return some false
    if xs.size > 1 then if ← someOrder xs ys eq then return some true
    return none

/-! ## The norm: how much one must know -/

/-- Earlier words a word is written with. -/
partial def uses (env : Environment) (ws : Array Name) (n : Name) : Array Name :=
  match env.find? n with
  | some i => (written i).foldl (fun a c => if ws.contains c && c != n && !a.contains c then a.push c else a) #[]
  | none => #[]
where
  /-- The constants in it. A sentence spoken of is folded in one: to understand the word its words have to be known too. -/
  written (i : ConstantInfo) : Array Name :=
    let (folded, plain) := (i.type.getUsedConstants ++ (i.value?.map (·.getUsedConstants)).getD #[]).partition (·.getPrefix == `Cscl.Said)
    folded.foldl (fun a c => match env.find? c with | some j => a ++ written j | none => a) plain

partial def reach (env : Environment) (ws : Array Name) (n : Name) (seen : NameSet := {}) : NameSet :=
  (uses env ws n).foldl (fun s c => if s.contains c then s else reach env ws c (s.insert c)) seen

/-- What has to be taken in at once to read a word: the words in it, and each sentence spoken of as one. What such a sentence
is made of is counted for the sentence. -/
def atOnce (env : Environment) (ws : Array Name) (n : Name) : Array Name :=
  match env.find? n with
  | some i => (i.type.getUsedConstants ++ (i.value?.map (·.getUsedConstants)).getD #[]).foldl
      (fun a c => if (ws.contains c || c.getPrefix == `Cscl.Said) && c != n && !a.contains c then a.push c else a) #[]
  | none => #[]

/-- The bounds of the norm in canon: fewer than 8 words used, fewer than 60 reached. -/
def usesLimit : Nat := 7
def reachLimit : Nat := 59

def aNumber : Nat := 2 ^ 32

/-- The open words a word comes down to, by their numbers. The same content has the same ones, for a link or a kind equals
no other, and so for the numbers that are named in it, which are counted on from `aNumber`. `none`: they cannot be read off, so nothing is
concluded from them. -/
partial def openWords (env : Environment) (n : Name) : Option (Array Nat) :=
  let rec go (todo : List Name) (seen : NameSet) (hit : Array Nat) : Option (Array Nat) :=
    match todo with
    | [] => some (hit.qsort (· < ·))
    | c :: todo =>
      if seen.contains c then go todo seen hit else
      let seen := seen.insert c
      if c == ``Sentence then go todo seen (if hit.contains 0 then hit else hit.push 0) else
      if c == ``Number then go todo seen (if hit.contains (aNumber - 1) then hit else hit.push (aNumber - 1)) else
      if (env.getModuleIdxFor? c).any (env.header.moduleNames[·.toNat]!.getRoot == `Init) then go todo seen hit else
      match (env.find? c).bind (·.value?) with
      | none => go todo seen hit
      | some v =>
        let apps := collect v #[]
        if apps.contains none then none else
        let hit := apps.foldl (fun h x => match x with | some k => if h.contains k then h else h.push k | none => h) hit
        go ((v.getUsedConstants.toList.filter fun c => c != ``object && c != ``morphism) ++ todo) seen hit
  go [n] {} #[]
where
  /-- The numbers put to `kind` and `link`. -/
  collect (e : Expr) (r : Array (Option Nat)) : Array (Option Nat) :=
    match e with
    | .app .. =>
      let f := e.getAppFn
      let args := e.getAppArgs
      let r := args.foldl (fun r a => collect a r) (if f.isConst then r else collect f r)
      if f.isConstOf ``Element.number then match (args[0]?).bind (·.nat?) with | some k => r.push (some (aNumber + k)) | none => r else
      if f.isConstOf ``object || f.isConstOf ``morphism then r.push ((args[0]?).bind (·.nat?)) else
      if f.isConstOf ``objectOf then r.push none else r
    | .const n _ => if n == ``object || n == ``morphism || n == ``objectOf then r.push none else r
    | .lam _ t b _ | .forallE _ t b _ => collect b (collect t r)
    | .letE _ t v b _ => collect b (collect v (collect t r))
    | .mdata _ b | .proj _ _ b => collect b r
    | _ => r

/-- What was read off already, by the word and what it stands for: a name can be given again after a word was refused. -/
initialize readOff : IO.Ref (Std.HashMap (Name × UInt64) (Option (Array Nat))) ← IO.mkRef {}

def openWordsOf (env : Environment) (n : Name) : BaseIO (Option (Array Nat)) := do
  let key := (n, (((env.find? n).bind (·.value?)).map (·.hash)).getD 0)
  if let some r := (← readOff.get)[key]? then return r
  let r := openWords env n
  readOff.modify (·.insert key r)
  return r

/-- What the form of a word comes down to, for words made of forms only. Two of them have the same content just when these agree. -/
initialize digests : SimplePersistentEnvExtension (Name × UInt64) (Std.HashMap Name UInt64) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (n, d) => m.insert n d
    addImportedFn := fun a => a.foldl (fun m l => l.foldl (fun m (n, d) => m.insert n d) m) {} }

initialize registerBuiltinAttribute {
  name := `word
  descr := "a word of CSCL"
  applicationTime := .afterTypeChecking
  add := fun n _ _ => do
    let env ← getEnv
    let .defnInfo d := ← getConstInfo n | throwError "[FAIL] word:{n} / code:not_a_definition"
    unless d.safety == .safe do throwError "[FAIL] word:{n} / code:not_safe"
    let ws := words.getState env
    -- A sentence spoken of stands folded in a constant: what is in it is held to the same rule.
    let own := d.type.getUsedConstants ++ d.value.getUsedConstants
    let (folded, plain) := own.partition fun c => c.getPrefix == `Cscl.Said
    let mut todo := folded.toList
    let mut all := plain
    while !todo.isEmpty do
      let c := todo.head!
      todo := todo.tail!
      let cs := (((env.find? c).bind (·.value?)).map (·.getUsedConstants)).getD #[]
      let (f, p) := cs.partition fun c => c.getPrefix == `Cscl.Said
      todo := f.toList ++ todo
      all := all ++ p
    for c in all do
      if given env c || ws.contains c then continue
      -- How to decide a statement has no part in what it says: `Decidable p` has at most one element.
      if (← getConstInfo c).type.getForallBody.isAppOfArity ``Decidable 1 then continue
      throwError "[FAIL] word:{n} / code:not_given / used:{c}"
    for c in #[n] ++ folded do
      let u := (atOnce env ws c).size
      if u > usesLimit then throwError "[FAIL] word:{n} / code:uses_too_many / count:{u} / limit:{usesLimit}"
    let r := (reach env ws n).size
    if r > reachLimit then throwError "[FAIL] word:{n} / code:reaches_too_many / count:{r} / limit:{reachLimit}"
    let form := (digests.getState env)[n]?
    let mine ← openWordsOf env n
    MetaM.run' do
      for w in ws do
        if let (some a, some b) := (form, (digests.getState env)[w]?) then
          if a != b then continue
        if let some a := mine then
          if let some b := ← openWordsOf env w then
            if a != b then continue
        match ← sameWord ws n w with
        | some false => throwError "[FAIL] word:{n} / code:same_content / as:{w}"
        | some true => throwError "[FAIL] word:{n} / code:turned_content / as:{w}"
        | none => pure ()
    modifyEnv (words.addEntry · n) }

end Cscl
