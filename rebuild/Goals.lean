import Lean
import Order
import Law
import Transition

/-! What the core must satisfy. `goals.txt` holds a fingerprint of each statement together with every
definition it uses, so neither can change unnoticed. The proofs may change freely. -/

set_option autoImplicit false

namespace Cscl.Goal

/-- Two written terms give the same concept exactly when they have the same content. -/
def one_content_one_concept : Prop :=
  ∀ (S : Type) [Roles.Alphabet S] [DecidableEq S] (s t : Roles.Term S),
    Roles.Concept.ofTerm s = Roles.Concept.ofTerm t ↔ Roles.Term.Same s t

/-- A concept is its set of differentiae. -/
def concept_is_its_differentiae : Prop :=
  ∀ (S : Type) [Roles.Alphabet S] [DecidableEq S] (c d : Roles.Concept S),
    c = d ↔ ∀ x, x ∈ c.val.diffs ↔ x ∈ d.val.diffs

/-- The same content has the same instances in every model. -/
def content_fixes_meaning : Prop :=
  ∀ (S : Type) [Roles.Alphabet S] [DecidableEq S] (c d : Roles.Term S), Roles.Term.Same c d →
    ∀ (M : Roles.Model S) (x : M.Dom), c.Holds M x ↔ d.Holds M x

/-- A narrower concept has only instances of the wider one. -/
def narrower_has_fewer : Prop :=
  ∀ (S : Type) (c d : Roles.Term S), Roles.Term.Under c d → ∀ (M : Roles.Model S) (x : M.Dom), c.Holds M x → d.Holds M x

/-- A concept that contradicts itself has no instance. -/
def contradiction_is_empty : Prop :=
  ∀ (S : Type) (c : Roles.Term S), Roles.Term.Contra c → ∀ (M : Roles.Model S) (x : M.Dom), ¬ c.Holds M x

/-- The evaluator gives exactly the facts that the laws make true. -/
def evaluator_is_exact : Prop :=
  ∀ (Ps : List (List Law.Rule)) (L : List Law.Fact), Law.safe Ps = true →
    ∀ f, f ∈ Law.eval Ps L ↔ Law.Model Ps (· ∈ L) f

/-- The checker is silent exactly when the requirement is met. -/
def checker_is_exact : Prop :=
  ∀ (L : List Law.Fact) (c : Law.Check), c.safe = true → (c.violations L = [] ↔ c.Met (· ∈ L))

/-- Running rules in sequence is composition. -/
def running_composes : Prop :=
  ∀ (α : Type) (xs ys : List (Transition.Rule α)) (s : Transition.State α),
    Transition.run (xs ++ ys) s = Transition.run ys (Transition.run xs s)

/-- A step keeps the order of states. -/
def step_keeps_order : Prop :=
  ∀ (α : Type) (r : Transition.Rule α) (s t : Transition.State α), Transition.Sub s t →
    Transition.Sub (Transition.step r s) (Transition.step r t)

end Cscl.Goal

namespace Cscl.Proved

theorem one_content_one_concept : Goal.one_content_one_concept := fun _ _ _ => Roles.Concept.ofTerm_eq_iff
theorem concept_is_its_differentiae : Goal.concept_is_its_differentiae := fun _ _ _ _ _ => Roles.Concept.ext
theorem content_fixes_meaning : Goal.content_fixes_meaning := fun _ _ _ _ _ h M x => Roles.Term.same_holds h M x
theorem narrower_has_fewer : Goal.narrower_has_fewer := fun _ _ _ h M x => Roles.Term.under_holds h M x
theorem contradiction_is_empty : Goal.contradiction_is_empty := fun _ _ h M x => Roles.Term.contra_empty h M x
theorem evaluator_is_exact : Goal.evaluator_is_exact := fun Ps L h => Law.eval_iff Ps L h
theorem checker_is_exact : Goal.checker_is_exact := fun _ _ h => Law.violations_iff h
theorem running_composes : Goal.running_composes := fun _ => Transition.run_append
theorem step_keeps_order : Goal.step_keeps_order := fun _ r _ _ => Transition.step_mono r

end Cscl.Proved

open Lean

/-- The definitions of this project that `n` rests on, with a hash of what each says. -/
partial def rests (env : Environment) (n : Name) (seen : NameMap UInt64) : NameMap UInt64 := Id.run do
  if seen.contains n || !(`Cscl).isPrefixOf (privateToUserName n) then return seen
  let some c := env.find? n | return seen
  let parts : List Expr := match c with
    | .defnInfo d => [d.type, d.value]
    | .inductInfo i => i.type :: i.ctors.filterMap fun k => (env.find? k).map (·.type)
    | _ => [c.type]
  let mut out := seen.insert n (parts.foldl (fun h e => mixHash h e.hash) 7)
  for e in parts do
    for m in e.getUsedConstants do out := rests env m out
  return out

run_cmd do
  let env ← getEnv
  let goals := env.constants.map₂.toList.filterMap fun (n, _) =>
    if n.getPrefix == `Cscl.Goal && !n.isInternal then some n else none
  for g in goals.toArray.qsort (toString · < toString ·) do
    let p := `Cscl.Proved ++ g.replacePrefix `Cscl.Goal .anonymous
    let some proof := env.find? p | throwError "unproved goal {g}"
    unless proof.type == .const g [] do throwError "{p} proves something else"
    let axioms ← Elab.Command.liftCoreM (collectAxioms p)
    for a in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "{p} assumes {a}"
    let used := rests env g {}
    let print := used.toList.foldl (fun h (n, k) => mixHash h (mixHash (hash (toString n)) k)) (7 : UInt64)
    IO.println s!"{g.replacePrefix `Cscl.Goal .anonymous} {used.size} {print}"
