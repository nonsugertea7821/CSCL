/-! Laws as data: rules over finite relations, their stratified least fixed point, and a proved evaluator.
Check: `lean Law.lean`. Other files import it: `lean -o DIR/Law.olean Law.lean`, then `LEAN_PATH=DIR lean Laws.lean`. -/

set_option autoImplicit false

namespace Cscl.Law

/-! ## Syntax -/

inductive Term where
  | var (n : Nat)
  | const (s : String)
  deriving DecidableEq, Repr

structure Atom where
  rel : String
  args : List Term
  deriving DecidableEq, Repr

structure Fact where
  rel : String
  args : List String
  deriving DecidableEq, Repr

/-- `atLeast n a`: at least `n` distinct facts match `a`. -/
inductive Lit where
  | pos (a : Atom)
  | neg (a : Atom)
  | eq (s t : Term)
  | ne (s t : Term)
  | atLeast (n : Nat) (a : Atom)
  deriving DecidableEq, Repr

/-- One law of the YAML: `derive` adds facts, `require` must hold whenever the body holds. -/
structure Law where
  name : String
  body : List Lit
  derive : List Atom := []
  require : List Lit := []
  deriving DecidableEq, Repr

structure Rule where
  body : List Lit
  head : Atom
  deriving DecidableEq, Repr

structure Check where
  body : List Lit
  head : Lit
  deriving DecidableEq, Repr

def Law.rules (l : Law) : List Rule := l.derive.map fun a => ⟨l.body, a⟩
def Law.checks (l : Law) : List Check := l.require.map fun q => ⟨l.body, q⟩

def Term.vars : Term → List Nat
  | var n => [n]
  | const _ => []

def argVars : List Term → List Nat
  | [] => []
  | t :: ts => t.vars ++ argVars ts

def Atom.vars (a : Atom) : List Nat := argVars a.args

def Lit.vars : Lit → List Nat
  | pos a | neg a | atLeast _ a => a.vars
  | eq s t | ne s t => s.vars ++ t.vars

/-- Variables bound by the positive atoms. Any other variable of a literal is local to it. -/
def bvars : List Lit → List Nat
  | [] => []
  | .pos a :: ls => a.vars ++ bvars ls
  | _ :: ls => bvars ls

/-! ## Semantics -/

abbrev Sub := Nat → String
abbrev Interp := Fact → Prop

def Term.inst (σ : Sub) : Term → String
  | var n => σ n
  | const s => s

def Atom.inst (σ : Sub) (a : Atom) : Fact := ⟨a.rel, a.args.map (Term.inst σ)⟩

def AgreeOn (B : List Nat) (σ τ : Sub) : Prop := ∀ n ∈ B, σ n = τ n

/-- Truth of a literal other than a positive atom, read in a fixed interpretation `N`. -/
def Lit.Static (N : Interp) (B : List Nat) (σ : Sub) : Lit → Prop
  | pos _ => True
  | neg a => ¬ ∃ τ, AgreeOn B σ τ ∧ N (a.inst τ)
  | eq s t => s.inst σ = t.inst σ
  | ne s t => s.inst σ ≠ t.inst σ
  | atLeast n a => ∃ D : List Fact, D.length = n ∧ D.Nodup ∧
      ∀ f ∈ D, N f ∧ ∃ τ, AgreeOn B σ τ ∧ a.inst τ = f

/-- The body holds: positive atoms in `M`, the other literals in `N`. -/
def BodyHolds (M N : Interp) (body : List Lit) (σ : Sub) : Prop :=
  (∀ a, Lit.pos a ∈ body → M (a.inst σ)) ∧ ∀ l ∈ body, l.Static N (bvars body) σ

/-- Least fixed point of one layer over the facts `E`, with negation and counting read in `N`. -/
inductive Derives (P : List Rule) (E N : Interp) : Interp where
  | base {f} : E f → Derives P E N f
  | step {r : Rule} (hr : r ∈ P) (σ : Sub)
      (hp : ∀ a, Lit.pos a ∈ r.body → Derives P E N (a.inst σ))
      (hs : ∀ l ∈ r.body, l.Static N (bvars r.body) σ) : Derives P E N (r.head.inst σ)

/-- `M` contains `E` and is closed under the rules. -/
def Closed (P : List Rule) (E N M : Interp) : Prop :=
  (∀ f, E f → M f) ∧ ∀ r ∈ P, ∀ σ, BodyHolds M N r.body σ → M (r.head.inst σ)

theorem derives_closed (P : List Rule) (E N : Interp) : Closed P E N (Derives P E N) :=
  ⟨fun _ h => .base h, fun _ hr σ hb => .step hr σ hb.1 hb.2⟩

/-- `Derives` is the least closed interpretation. -/
theorem derives_least {P : List Rule} {E N M : Interp} (h : Closed P E N M) :
    ∀ f, Derives P E N f → M f := by
  intro f hf
  induction hf with
  | base he => exact h.1 _ he
  | step hr σ _ hs ih => exact h.2 _ hr σ ⟨ih, hs⟩

/-- Stratified meaning: each layer reads negation in the finished layers below it. -/
def Model : List (List Rule) → Interp → Interp
  | [], E => E
  | P :: Ps, E => Model Ps (Derives P E E)

/-- A check is met: every instance of the body gives the head. -/
def Check.Met (M : Interp) (c : Check) : Prop :=
  ∀ σ, BodyHolds M M c.body σ →
    match c.head with
    | .pos a => M (a.inst σ)
    | l => l.Static M (bvars c.body) σ

/-! ## Evaluator -/

abbrev Env := List (Nat × String)

def matchTerm (t : Term) (c : String) (e : Env) : Option Env :=
  match t with
  | .const s => if s = c then some e else none
  | .var n =>
    match e.lookup n with
    | some d => if d = c then some e else none
    | none => some ((n, c) :: e)

def matchArgs : List Term → List String → Env → Option Env
  | [], [], e => some e
  | t :: ts, c :: cs, e =>
    match matchTerm t c e with
    | some e' => matchArgs ts cs e'
    | none => none
  | _, _, _ => none

def matchAtom (a : Atom) (f : Fact) (e : Env) : Option Env :=
  if a.rel = f.rel then matchArgs a.args f.args e else none

/-- Environments that send every positive atom into `L`. -/
def solve (L : List Fact) : List Lit → Env → List Env
  | [], e => [e]
  | .pos a :: ls, e =>
    L.flatMap fun f => match matchAtom a f e with
      | some e' => solve L ls e'
      | none => []
  | _ :: ls, e => solve L ls e

def Env.sub (e : Env) : Sub := fun n => (e.lookup n).getD ""

def dedup : List Fact → List Fact
  | [] => []
  | f :: fs => if f ∈ fs then dedup fs else f :: dedup fs

def Lit.ok (N : List Fact) (e : Env) : Lit → Bool
  | pos _ => true
  | neg a => N.all fun f => (matchAtom a f e).isNone
  | eq s t => decide (s.inst e.sub = t.inst e.sub)
  | ne s t => decide (s.inst e.sub ≠ t.inst e.sub)
  | atLeast n a => decide (n ≤ (dedup (N.filter fun f => (matchAtom a f e).isSome)).length)

def bindings (L N : List Fact) (body : List Lit) : List Env :=
  (solve L body []).filter fun e => body.all (Lit.ok N e)

def fire (L N : List Fact) (r : Rule) : List Fact :=
  (bindings L N r.body).map fun e => r.head.inst e.sub

def newFacts (P : List Rule) (L N : List Fact) : List Fact :=
  dedup ((P.flatMap (fire L N)).filter fun f => decide (f ∉ L))

def iterate (P : List Rule) (N : List Fact) : Nat → List Fact → List Fact
  | 0, L => L
  | k + 1, L =>
    match newFacts P L N with
    | [] => L
    | new => iterate P N k (new ++ L)

/-- Constants that can appear in a derived fact. -/
def constants (P : List Rule) (L : List Fact) : List String :=
  L.flatMap Fact.args ++ P.flatMap fun r => r.head.args.filterMap fun t =>
    match t with | .const s => some s | .var _ => none

def bound (P : List Rule) (L : List Fact) : Nat :=
  (P.map fun r => (constants P L).length ^ r.head.args.length).sum

def evalLayer (P : List Rule) (L : List Fact) : List Fact := iterate P L (bound P L) L

def eval : List (List Rule) → List Fact → List Fact
  | [], L => L
  | P :: Ps, L => eval Ps (evalLayer P L)

/-- Environments that break a check. -/
def Check.violations (L : List Fact) (c : Check) : List Env :=
  (bindings L L c.body).filter fun e =>
    match c.head with
    | .pos a => decide (a.inst e.sub ∉ L)
    | l => !l.ok L e

/-! Safety: variables of equalities and of heads are bound by positive atoms. -/

def Lit.safe (B : List Nat) : Lit → Bool
  | eq s t | ne s t => (s.vars ++ t.vars).all fun n => decide (n ∈ B)
  | _ => true

def bodySafe (body : List Lit) : Bool := body.all (Lit.safe (bvars body))

def Rule.safe (r : Rule) : Bool :=
  bodySafe r.body && r.head.vars.all fun n => decide (n ∈ bvars r.body)

def Check.safe (c : Check) : Bool :=
  bodySafe c.body && c.head.vars.all fun n => decide (n ∈ bvars c.body)

/-! ## Matching is exact -/

def Agree (e : Env) (σ : Sub) : Prop := ∀ n c, e.lookup n = some c → σ n = c
def Bound (e : Env) (n : Nat) : Prop := ∃ c, e.lookup n = some c

theorem agree_sub (e : Env) : Agree e e.sub := by
  intro n c h; simp [Env.sub, h]

theorem lookup_cons_ne {n m : Nat} {c : String} {e : Env} (h : m ≠ n) :
    List.lookup m ((n, c) :: e) = List.lookup m e := by
  have : (m == n) = false := by simpa using h
  simp [List.lookup, this]

theorem lookup_cons_eq {n : Nat} {c : String} {e : Env} :
    List.lookup n ((n, c) :: e) = some c := by simp [List.lookup]

theorem matchTerm_some {t : Term} {c : String} {e e' : Env} (h : matchTerm t c e = some e') :
    (∀ σ, Agree e' σ ↔ Agree e σ ∧ t.inst σ = c) ∧ ∀ n, Bound e' n ↔ Bound e n ∨ n ∈ t.vars := by
  cases t with
  | const s =>
    simp only [matchTerm] at h
    split at h
    · cases h; simp_all [Term.inst, Term.vars]
    · cases h
  | var n =>
    simp only [matchTerm] at h
    split at h
    · next d hd =>
      split at h
      · next hdc =>
        cases h; subst hdc
        refine ⟨fun σ => ⟨fun ha => ⟨ha, ha _ _ hd⟩, fun ha => ha.1⟩, fun m => ⟨Or.inl, ?_⟩⟩
        rintro (hm | hm)
        · exact hm
        · simp [Term.vars] at hm; subst hm; exact ⟨_, hd⟩
      · cases h
    · next hn =>
      cases h
      refine ⟨fun σ => ⟨fun ha => ⟨?_, ha _ _ lookup_cons_eq⟩, ?_⟩, fun m => ?_⟩
      · intro m d hm
        have hne : m ≠ n := by rintro rfl; simp [hn] at hm
        exact ha _ _ (by rw [lookup_cons_ne hne]; exact hm)
      · rintro ⟨ha, hc⟩ m d hm
        by_cases hne : m = n
        · subst hne; rw [lookup_cons_eq] at hm; cases hm; exact hc
        · rw [lookup_cons_ne hne] at hm; exact ha _ _ hm
      · by_cases hne : m = n
        · subst hne; simp [Bound, Term.vars]
        · simp [Bound, lookup_cons_ne hne, Term.vars, hne]

theorem matchTerm_none {t : Term} {c : String} {e : Env} (h : matchTerm t c e = none) :
    ∀ σ, Agree e σ → t.inst σ ≠ c := by
  intro σ ha
  cases t with
  | const s => simp only [matchTerm] at h; split at h <;> simp_all [Term.inst]
  | var n =>
    simp only [matchTerm] at h
    split at h
    · next d hd =>
      split at h
      · cases h
      · next hdc => simp only [Term.inst, ha _ _ hd]; exact hdc
    · cases h

theorem matchArgs_some {ts : List Term} : ∀ {cs : List String} {e e' : Env},
    matchArgs ts cs e = some e' →
    (∀ σ, Agree e' σ ↔ Agree e σ ∧ ts.map (Term.inst σ) = cs) ∧
      ∀ n, Bound e' n ↔ Bound e n ∨ n ∈ argVars ts := by
  induction ts with
  | nil =>
    intro cs e e' h
    cases cs <;> simp [matchArgs] at h
    subst h; simp [argVars]
  | cons t ts ih =>
    intro cs e e' h
    cases cs with
    | nil => simp [matchArgs] at h
    | cons c cs =>
      simp only [matchArgs] at h
      split at h
      · next e1 h1 =>
        have a := matchTerm_some h1
        have b := ih h
        refine ⟨fun σ => ?_, fun n => ?_⟩
        · rw [b.1, a.1]; simp [and_assoc]
        · rw [b.2, a.2]; simp [argVars, or_assoc]
      · cases h

theorem matchArgs_none {ts : List Term} : ∀ {cs : List String} {e : Env},
    matchArgs ts cs e = none → ∀ σ, Agree e σ → ts.map (Term.inst σ) ≠ cs := by
  induction ts with
  | nil => intro cs e h; cases cs <;> simp [matchArgs] at h ⊢
  | cons t ts ih =>
    intro cs e h σ ha
    cases cs with
    | nil => simp
    | cons c cs =>
      simp only [matchArgs] at h
      intro heq
      simp only [List.map_cons, List.cons.injEq] at heq
      split at h
      · next e1 h1 => exact ih h σ (((matchTerm_some h1).1 σ).2 ⟨ha, heq.1⟩) heq.2
      · next h1 => exact matchTerm_none h1 σ ha heq.1

theorem matchAtom_some {a : Atom} {f : Fact} {e e' : Env} (h : matchAtom a f e = some e') :
    (∀ σ, Agree e' σ ↔ Agree e σ ∧ a.inst σ = f) ∧ ∀ n, Bound e' n ↔ Bound e n ∨ n ∈ a.vars := by
  simp only [matchAtom] at h
  split at h
  · next hr =>
    have m := matchArgs_some h
    refine ⟨fun σ => ?_, m.2⟩
    rw [m.1]; cases f; simp_all [Atom.inst]
  · cases h

theorem matchAtom_none {a : Atom} {f : Fact} {e : Env} (h : matchAtom a f e = none) :
    ∀ σ, Agree e σ → a.inst σ ≠ f := by
  intro σ ha heq
  subst heq
  simp only [matchAtom, Atom.inst, ite_true] at h
  exact matchArgs_none h σ ha rfl

theorem matchAtom_isSome {a : Atom} {f : Fact} {e : Env} :
    (matchAtom a f e).isSome = true ↔ ∃ τ, Agree e τ ∧ a.inst τ = f := by
  constructor
  · intro h
    obtain ⟨e', he⟩ := Option.isSome_iff_exists.1 h
    exact ⟨e'.sub, ((matchAtom_some he).1 _).1 (agree_sub e')⟩
  · rintro ⟨τ, ha, hf⟩
    cases h : matchAtom a f e with
    | some _ => rfl
    | none => exact absurd hf (matchAtom_none h τ ha)

theorem solve_sound {L : List Fact} {ls : List Lit} : ∀ {e e' : Env}, e' ∈ solve L ls e →
    (∀ σ, Agree e' σ → Agree e σ ∧ ∀ a, Lit.pos a ∈ ls → a.inst σ ∈ L) ∧
      ∀ n, Bound e' n ↔ Bound e n ∨ n ∈ bvars ls := by
  induction ls with
  | nil => intro e e' h; simp [solve] at h; subst h; simp [bvars]
  | cons l ls ih =>
    intro e e' h
    cases l with
    | pos a =>
      simp only [solve, List.mem_flatMap] at h
      obtain ⟨f, hf, h⟩ := h
      split at h
      · next e1 h1 =>
        have m := matchAtom_some h1
        have i := ih h
        refine ⟨fun σ hσ => ?_, fun n => ?_⟩
        · obtain ⟨h2, h3⟩ := i.1 σ hσ
          obtain ⟨h4, h5⟩ := (m.1 σ).1 h2
          refine ⟨h4, fun b hb => ?_⟩
          rcases List.mem_cons.1 hb with hb | hb
          · cases hb; rw [h5]; exact hf
          · exact h3 b hb
        · rw [i.2, m.2]; simp [bvars, or_assoc]
      · cases h
    | _ =>
      simp only [solve] at h
      have i := ih h
      simpa [bvars] using i

theorem solve_complete {L : List Fact} {σ : Sub} {ls : List Lit} : ∀ {e : Env}, Agree e σ →
    (∀ a, Lit.pos a ∈ ls → a.inst σ ∈ L) → ∃ e' ∈ solve L ls e, Agree e' σ := by
  induction ls with
  | nil => intro e h _; exact ⟨e, by simp [solve], h⟩
  | cons l ls ih =>
    intro e h hp
    have hp' : ∀ a, Lit.pos a ∈ ls → a.inst σ ∈ L := fun a ha => hp a (List.mem_cons_of_mem _ ha)
    cases l with
    | pos a =>
      cases hm : matchAtom a (a.inst σ) e with
      | none => exact absurd rfl (matchAtom_none hm σ h)
      | some e1 =>
        obtain ⟨e', he, ha⟩ := ih (((matchAtom_some hm).1 σ).2 ⟨h, rfl⟩) hp'
        refine ⟨e', ?_, ha⟩
        simp only [solve, List.mem_flatMap]
        exact ⟨a.inst σ, hp a (List.mem_cons_self ..), by rw [hm]; exact he⟩
    | _ => simpa only [solve] using ih h hp'

/-! ## The other literals are exact -/

theorem mem_dedup {l : List Fact} {f : Fact} : f ∈ dedup l ↔ f ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons a l ih =>
    simp only [dedup]
    split
    · next h =>
      rw [ih]; constructor
      · exact List.mem_cons_of_mem _
      · intro hf; rcases List.mem_cons.1 hf with rfl | hf <;> assumption
    · simp [ih]

theorem nodup_dedup (l : List Fact) : (dedup l).Nodup := by
  induction l with
  | nil => simp [dedup]
  | cons a l ih =>
    simp only [dedup]
    split
    · exact ih
    · next h => exact List.nodup_cons.2 ⟨fun hm => h (mem_dedup.1 hm), ih⟩

theorem nodup_length_le {D : List Fact} : ∀ {M : List Fact}, D.Nodup → (∀ f ∈ D, f ∈ M) →
    D.length ≤ M.length := by
  induction D with
  | nil => intros; simp
  | cons a D ih =>
    intro M hd hs
    obtain ⟨hna, hd⟩ := List.nodup_cons.1 hd
    have ham : a ∈ M := hs a (List.mem_cons_self ..)
    have : D.length ≤ (M.erase a).length := ih hd fun f hf => by
      have hne : f ≠ a := by rintro rfl; exact hna hf
      exact (List.mem_erase_of_ne hne).2 (hs f (List.mem_cons_of_mem _ hf))
    have hl := List.length_erase_of_mem ham
    have hp := List.length_pos_of_mem ham
    simp only [List.length_cons]; omega

theorem inst_congr {t : Term} {σ τ : Sub} (h : ∀ n ∈ t.vars, σ n = τ n) : t.inst σ = t.inst τ := by
  cases t with
  | const s => rfl
  | var n => exact h n (by simp [Term.vars])

theorem args_congr {ts : List Term} {σ τ : Sub} (h : ∀ n ∈ argVars ts, σ n = τ n) :
    ts.map (Term.inst σ) = ts.map (Term.inst τ) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons]
    rw [inst_congr fun n hn => h n (by simp [argVars, hn]), ih fun n hn => h n (by simp [argVars, hn])]

theorem atom_congr {a : Atom} {σ τ : Sub} (h : ∀ n ∈ a.vars, σ n = τ n) : a.inst σ = a.inst τ := by
  simp only [Atom.inst, args_congr h]

theorem agree_of_bound {e : Env} {σ τ : Sub} (hσ : Agree e σ) (hτ : Agree e τ) {n : Nat}
    (h : Bound e n) : σ n = τ n := by
  obtain ⟨c, hc⟩ := h; rw [hσ _ _ hc, hτ _ _ hc]

theorem agreeOn_iff {e : Env} {B : List Nat} {σ τ : Sub} (hB : ∀ n, Bound e n ↔ n ∈ B)
    (hσ : Agree e σ) : AgreeOn B σ τ ↔ Agree e τ := by
  constructor
  · intro h n c hc
    rw [← h n ((hB n).1 ⟨c, hc⟩)]; exact hσ _ _ hc
  · intro h n hn; exact agree_of_bound hσ h ((hB n).2 hn)

theorem ok_iff {N : List Fact} {e : Env} {B : List Nat} {σ : Sub} (hB : ∀ n, Bound e n ↔ n ∈ B)
    (hσ : Agree e σ) {l : Lit} (hs : l.safe B = true) :
    l.ok N e = true ↔ l.Static (· ∈ N) B σ := by
  cases l with
  | pos a => simp [Lit.ok, Lit.Static]
  | neg a =>
    simp only [Lit.ok, Lit.Static, List.all_eq_true]
    constructor
    · rintro h ⟨τ, ht, hm⟩
      have := (matchAtom_isSome (a := a) (f := a.inst τ)).2 ⟨τ, (agreeOn_iff hB hσ).1 ht, rfl⟩
      have h2 := h _ hm
      cases hh : matchAtom a (a.inst τ) e <;> simp_all
    · intro h f hf
      cases hm : matchAtom a f e with
      | none => rfl
      | some e' =>
        obtain ⟨τ, ht, hi⟩ := matchAtom_isSome.1 (by rw [hm]; rfl)
        exact absurd ⟨τ, (agreeOn_iff hB hσ).2 ht, by rw [hi]; exact hf⟩ h
  | eq s t | ne s t =>
    simp only [Lit.safe, List.all_eq_true, decide_eq_true_eq, List.mem_append] at hs
    have h1 : s.inst e.sub = s.inst σ := inst_congr fun n hn =>
      agree_of_bound (agree_sub e) hσ ((hB n).2 (hs n (Or.inl hn)))
    have h2 : t.inst e.sub = t.inst σ := inst_congr fun n hn =>
      agree_of_bound (agree_sub e) hσ ((hB n).2 (hs n (Or.inr hn)))
    simp [Lit.ok, Lit.Static, h1, h2]
  | atLeast n a =>
    simp only [Lit.ok, Lit.Static, decide_eq_true_eq]
    constructor
    · intro h
      refine ⟨(dedup (N.filter fun f => (matchAtom a f e).isSome)).take n, ?_, (nodup_dedup _).sublist (List.take_sublist ..), fun f hf => ?_⟩
      · rw [List.length_take]; exact Nat.min_eq_left h
      · have := mem_dedup.1 (List.mem_of_mem_take hf)
        obtain ⟨hf1, hf2⟩ := List.mem_filter.1 this
        obtain ⟨τ, ht, hi⟩ := matchAtom_isSome.1 hf2
        exact ⟨hf1, τ, (agreeOn_iff hB hσ).2 ht, hi⟩
    · rintro ⟨D, rfl, hd, hD⟩
      refine nodup_length_le hd fun f hf => mem_dedup.2 (List.mem_filter.2 ?_)
      obtain ⟨h1, τ, ht, hi⟩ := hD f hf
      exact ⟨h1, matchAtom_isSome.2 ⟨τ, (agreeOn_iff hB hσ).1 ht, hi⟩⟩

theorem not_bound_nil (n : Nat) : ¬ Bound [] n := by rintro ⟨c, h⟩; simp at h

theorem bindings_sound {L N : List Fact} {body : List Lit} (hs : bodySafe body = true) {e : Env}
    (h : e ∈ bindings L N body) :
    (∀ n, Bound e n ↔ n ∈ bvars body) ∧
      ∀ σ, Agree e σ → BodyHolds (· ∈ L) (· ∈ N) body σ := by
  obtain ⟨h1, h2⟩ := List.mem_filter.1 h
  have s := solve_sound h1
  have hB : ∀ n, Bound e n ↔ n ∈ bvars body := fun n => by simpa [not_bound_nil] using s.2 n
  refine ⟨hB, fun σ hσ => ⟨(s.1 σ hσ).2, fun l hl => ?_⟩⟩
  exact (ok_iff hB hσ (List.all_eq_true.1 hs l hl)).1 (List.all_eq_true.1 h2 l hl)

theorem bindings_complete {L N : List Fact} {body : List Lit} (hs : bodySafe body = true) {σ : Sub}
    (h : BodyHolds (· ∈ L) (· ∈ N) body σ) : ∃ e ∈ bindings L N body, Agree e σ := by
  obtain ⟨e, he, ha⟩ := solve_complete (e := []) (σ := σ) (by intro n c h; simp at h) h.1
  have s := solve_sound he
  have hB : ∀ n, Bound e n ↔ n ∈ bvars body := fun n => by simpa [not_bound_nil] using s.2 n
  refine ⟨e, List.mem_filter.2 ⟨he, List.all_eq_true.2 fun l hl => ?_⟩, ha⟩
  exact (ok_iff hB ha (List.all_eq_true.1 hs l hl)).2 (h.2 l hl)

theorem mem_fire {L N : List Fact} {r : Rule} (hs : r.safe = true) {f : Fact} :
    f ∈ fire L N r ↔ ∃ σ, BodyHolds (· ∈ L) (· ∈ N) r.body σ ∧ r.head.inst σ = f := by
  simp only [Rule.safe, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
  constructor
  · intro h
    obtain ⟨e, he, hf⟩ := List.mem_map.1 h
    exact ⟨e.sub, (bindings_sound hs.1 he).2 _ (agree_sub e), hf⟩
  · rintro ⟨σ, hb, rfl⟩
    obtain ⟨e, he, ha⟩ := bindings_complete hs.1 hb
    refine List.mem_map.2 ⟨e, he, atom_congr fun n hn => ?_⟩
    exact agree_of_bound (agree_sub e) ha (((bindings_sound hs.1 he).1 n).2 (hs.2 n hn))

/-! ## One layer: sound, complete, and the bound on rounds suffices -/

def layerSafe (P : List Rule) : Bool := P.all Rule.safe

theorem mem_newFacts {P : List Rule} {L N : List Fact} {f : Fact} :
    f ∈ newFacts P L N ↔ (∃ r ∈ P, f ∈ fire L N r) ∧ f ∉ L := by
  simp [newFacts, mem_dedup, List.mem_filter, List.mem_flatMap]

/-- Soundness needs no bound: every round yields derivable facts only. -/
theorem iterate_sound {P : List Rule} {N : List Fact} (hs : layerSafe P = true) (E : Interp) (k : Nat) :
    ∀ L : List Fact, (∀ f ∈ L, Derives P E (· ∈ N) f) →
      ∀ f ∈ iterate P N k L, Derives P E (· ∈ N) f := by
  induction k with
  | zero => intro L h; exact h
  | succ k ih =>
    intro L h
    simp only [iterate]
    split
    · exact h
    · refine ih _ fun f hf => ?_
      rcases List.mem_append.1 hf with hf | hf
      · obtain ⟨⟨r, hr, hf⟩, _⟩ := mem_newFacts.1 hf
        obtain ⟨σ, hb, rfl⟩ := (mem_fire (List.all_eq_true.1 hs r hr)).1 hf
        exact .step hr σ (fun a ha => h _ (hb.1 a ha)) hb.2
      · exact h f hf

theorem mem_iterate {P : List Rule} {N : List Fact} (k : Nat) : ∀ {L : List Fact} {f : Fact},
    f ∈ L → f ∈ iterate P N k L := by
  induction k with
  | zero => intro L f h; exact h
  | succ k ih =>
    intro L f h
    simp only [iterate]
    split
    · exact h
    · exact ih (List.mem_append.2 (Or.inr h))

theorem complete_of_done {P : List Rule} {N L : List Fact} (hs : layerSafe P = true) {E : Interp}
    (hE : ∀ f, E f → f ∈ L) (hd : newFacts P L N = []) :
    ∀ f, Derives P E (· ∈ N) f → f ∈ L := by
  refine derives_least ⟨hE, fun r hr σ hb => ?_⟩
  refine Classical.byContradiction fun hn => ?_
  have : r.head.inst σ ∈ newFacts P L N :=
    mem_newFacts.2 ⟨⟨r, hr, (mem_fire (List.all_eq_true.1 hs r hr)).2 ⟨σ, hb, rfl⟩⟩, hn⟩
  rw [hd] at this; cases this

/-- Tuples of length `n` over `C`. -/
def tuples (C : List String) : Nat → List (List String)
  | 0 => [[]]
  | n + 1 => C.flatMap fun c => (tuples C n).map (c :: ·)

theorem mem_tuples {C : List String} : ∀ {xs : List String}, (∀ x ∈ xs, x ∈ C) →
    xs ∈ tuples C xs.length
  | [], _ => by simp [tuples]
  | x :: xs, h => by
    simp only [tuples, List.length_cons, List.mem_flatMap, List.mem_map]
    exact ⟨x, h x (List.mem_cons_self ..), xs, mem_tuples fun y hy => h y (List.mem_cons_of_mem _ hy), rfl⟩

theorem length_flatMap_const {α β : Type} (g : α → List β) (m : Nat) (h : ∀ a, (g a).length = m) :
    ∀ C : List α, (C.flatMap g).length = C.length * m
  | [] => by simp
  | c :: C => by
    rw [List.flatMap_cons, List.length_append, h, length_flatMap_const g m h C, List.length_cons,
      Nat.succ_mul, Nat.add_comm]

theorem length_tuples (C : List String) : ∀ n, (tuples C n).length = C.length ^ n
  | 0 => by simp [tuples]
  | n + 1 => by
    rw [tuples, length_flatMap_const _ (C.length ^ n) (by intro a; simp [length_tuples C n]),
      Nat.pow_succ, Nat.mul_comm]

/-- All facts that the heads of `P` can take over `C`. -/
def space (P : List Rule) (C : List String) : List Fact :=
  P.flatMap fun r => (tuples C r.head.args.length).map (Fact.mk r.head.rel)

theorem length_space (P : List Rule) (C : List String) :
    (space P C).length = (P.map fun r => C.length ^ r.head.args.length).sum := by
  induction P with
  | nil => rfl
  | cons r P ih =>
    simp only [space, List.flatMap_cons, List.length_append, List.length_map, length_tuples,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]

theorem fire_args {P : List Rule} {L L0 N : List Fact} (hs : layerSafe P = true)
    (hL : ∀ f ∈ L, ∀ x ∈ f.args, x ∈ constants P L0) {r : Rule} (hr : r ∈ P) {f : Fact}
    (hf : f ∈ fire L N r) : (∀ x ∈ f.args, x ∈ constants P L0) ∧ f ∈ space P (constants P L0) := by
  have hsr := List.all_eq_true.1 hs r hr
  obtain ⟨σ, hb, rfl⟩ := (mem_fire hsr).1 hf
  simp only [Rule.safe, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hsr
  have hv : ∀ ls : List Lit, (∀ a, Lit.pos a ∈ ls → a.inst σ ∈ L) →
      ∀ n ∈ bvars ls, σ n ∈ constants P L0 := by
    intro ls
    induction ls with
    | nil => intro _ n hn; simp [bvars] at hn
    | cons l ls ih =>
      intro hp n hn
      have ih := ih fun a ha => hp a (List.mem_cons_of_mem _ ha)
      cases l with
      | pos a =>
        rcases List.mem_append.1 hn with hn | hn
        · refine hL _ (hp a (List.mem_cons_self ..)) _ ?_
          have : ∀ ts : List Term, n ∈ argVars ts → σ n ∈ ts.map (Term.inst σ) := by
            intro ts
            induction ts with
            | nil => intro h; simp [argVars] at h
            | cons t ts iht =>
              intro h
              rcases List.mem_append.1 h with h | h
              · cases t with
                | const s => simp [Term.vars] at h
                | var m => simp [Term.vars] at h; subst h; simp [Term.inst]
              · exact List.mem_cons_of_mem _ (iht h)
          exact this _ hn
        · exact ih n hn
      | _ => exact ih n hn
  have hargs : ∀ x ∈ (r.head.inst σ).args, x ∈ constants P L0 := by
    intro x hx
    simp only [Atom.inst, List.mem_map] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    cases t with
    | const s =>
      refine List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨r, hr, List.mem_filterMap.2 ⟨_, ht, rfl⟩⟩))
    | var n =>
      refine hv r.body hb.1 n (hsr.2 n ?_)
      have : ∀ ts : List Term, Term.var n ∈ ts → n ∈ argVars ts := by
        intro ts
        induction ts with
        | nil => intro h; cases h
        | cons t ts iht =>
          intro h
          rcases List.mem_cons.1 h with h | h
          · subst h; simp [argVars, Term.vars]
          · exact List.mem_append.2 (Or.inr (iht h))
      exact this _ ht
  refine ⟨hargs, List.mem_flatMap.2 ⟨r, hr, List.mem_map.2 ⟨(r.head.inst σ).args, ?_, rfl⟩⟩⟩
  have := mem_tuples hargs
  simpa [Atom.inst] using this

theorem filter_lt {U : List Fact} {p q : Fact → Bool} (hpq : ∀ f, p f = true → q f = true) {g : Fact}
    (hg : g ∈ U) (hq : q g = true) (hp : p g = false) :
    (U.filter p).length < (U.filter q).length := by
  have hle : ∀ V : List Fact, (V.filter p).length ≤ (V.filter q).length := by
    intro V
    induction V with
    | nil => simp
    | cons a V ih =>
      by_cases h1 : p a = true
      · simp [h1, hpq a h1, ih]
      · by_cases h2 : q a = true <;> simp [h1, h2] <;> omega
  induction U with
  | nil => cases hg
  | cons a U ih =>
    rcases List.mem_cons.1 hg with rfl | hg
    · have := hle U; simp [hq, hp]; omega
    · have := ih hg
      by_cases h1 : p a = true
      · simp [h1, hpq a h1, this]
      · by_cases h2 : q a = true <;> simp [h1, h2] <;> omega

/-- Facts of the space still missing from `L`. -/
def missing (P : List Rule) (L0 L : List Fact) : Nat :=
  ((space P (constants P L0)).filter fun f => decide (f ∉ L)).length

theorem iterate_done {P : List Rule} {L0 N : List Fact} (hs : layerSafe P = true) (k : Nat) :
    ∀ L : List Fact, (∀ f ∈ L, ∀ x ∈ f.args, x ∈ constants P L0) → missing P L0 L ≤ k →
      newFacts P (iterate P N k L) N = [] := by
  induction k with
  | zero =>
    intro L hL hk
    simp only [iterate]
    refine List.eq_nil_iff_forall_not_mem.2 fun f hf => ?_
    obtain ⟨⟨r, hr, hf⟩, hn⟩ := mem_newFacts.1 hf
    have h0 := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hk)
    have : f ∈ (space P (constants P L0)).filter fun f => decide (f ∉ L) :=
      List.mem_filter.2 ⟨(fire_args hs hL hr hf).2, by simpa using hn⟩
    rw [h0] at this; cases this
  | succ k ih =>
    intro L hL hk
    simp only [iterate]
    split
    · next h => exact h
    · next hne =>
      refine ih _ ?_ ?_
      · intro f hf
        rcases List.mem_append.1 hf with hf | hf
        · obtain ⟨⟨r, hr, hf⟩, _⟩ := mem_newFacts.1 hf
          exact (fire_args hs hL hr hf).1
        · exact hL f hf
      · cases hn : newFacts P L N with
        | nil => exact absurd hn hne
        | cons g gs =>
          have hg : g ∈ newFacts P L N := by rw [hn]; exact List.mem_cons_self ..
          obtain ⟨⟨r, hr, hf⟩, hgl⟩ := mem_newFacts.1 hg
          have : missing P L0 (g :: gs ++ L) < missing P L0 L :=
            filter_lt (g := g) (by intro f; simp)
              (fire_args hs hL hr hf).2 (by simpa using hgl) (by simp)
          omega

/-- One layer computes its least fixed point exactly. -/
theorem evalLayer_iff {P : List Rule} {L : List Fact} (hs : layerSafe P = true) (f : Fact) :
    f ∈ evalLayer P L ↔ Derives P (· ∈ L) (· ∈ L) f := by
  constructor
  · exact iterate_sound hs _ _ L (fun f hf => .base hf) f
  · refine complete_of_done hs (fun f hf => mem_iterate _ hf) (iterate_done (L0 := L) hs _ L ?_ ?_) f
    · intro f hf x hx
      exact List.mem_append.2 (Or.inl (List.mem_flatMap.2 ⟨f, hf, hx⟩))
    · refine Nat.le_trans (List.length_filter_le ..) ?_
      rw [length_space]; exact Nat.le_refl _

/-! ## All layers, with negation and counting -/

def safe (Ps : List (List Rule)) : Bool := Ps.all layerSafe

/-- The evaluator is sound and complete for the stratified meaning. -/
theorem eval_iff (Ps : List (List Rule)) : ∀ L : List Fact, safe Ps = true →
    ∀ f, f ∈ eval Ps L ↔ Model Ps (· ∈ L) f := by
  induction Ps with
  | nil => intro L _ f; exact Iff.rfl
  | cons P Ps ih =>
    intro L hs f
    simp only [safe, List.all_cons, Bool.and_eq_true] at hs
    have h : (fun f => f ∈ evalLayer P L) = Derives P (· ∈ L) (· ∈ L) :=
      funext fun f => propext (evalLayer_iff hs.1 f)
    simp only [eval, Model]
    rw [ih _ hs.2 f, h]

/-- A check reports no violation exactly when it is met. -/
theorem violations_iff {L : List Fact} {c : Check} (hs : c.safe = true) :
    c.violations L = [] ↔ c.Met (· ∈ L) := by
  obtain ⟨body, head⟩ := c
  simp only [Check.safe, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
  have hh : ∀ {e : Env} {σ : Sub}, (∀ n, Bound e n ↔ n ∈ bvars body) → Agree e σ →
      ∀ n ∈ head.vars, e.sub n = σ n := fun hB ha n hn =>
    agree_of_bound (agree_sub _) ha ((hB n).2 (hs.2 n hn))
  have hls : head.safe (bvars body) = true := by
    cases head <;> simp_all [Lit.safe, Lit.vars]
  simp only [Check.violations, List.filter_eq_nil_iff, Check.Met]
  constructor
  · intro h σ hb
    obtain ⟨e, he, ha⟩ := bindings_complete hs.1 hb
    have hB := (bindings_sound hs.1 he).1
    have h := h e he
    cases head with
    | pos a =>
      simp only [decide_eq_true_eq, Classical.not_not] at h
      show a.inst σ ∈ L
      rw [← atom_congr (a := a) (hh hB ha)]; exact h
    | _ =>
      simp only [Bool.not_eq_true', Bool.not_eq_false] at h
      exact (ok_iff hB ha hls).1 h
  · intro h e he
    have hB := bindings_sound hs.1 he
    have h := h e.sub (hB.2 _ (agree_sub e))
    cases head with
    | pos a => simpa using h
    | _ =>
      simp only [Bool.not_eq_true', Bool.not_eq_false]
      exact (ok_iff hB.1 (agree_sub e) hls).2 h

/-! ## Layers in the right order: every law is read in the finished model -/

def Lit.staticRel : Lit → Option String
  | neg a | atLeast _ a => some a.rel
  | _ => none

def heads (P : List Rule) : List String := P.map fun r => r.head.rel

/-- Later layers never add to a relation that an earlier rule reads; negation reads strictly below. -/
def layered : List (List Rule) → Bool
  | [] => true
  | P :: Ps =>
    (P.all fun r => r.body.all fun l =>
      match l with
      | .pos a => decide (a.rel ∉ heads Ps.flatten)
      | l => match l.staticRel with
        | some n => decide (n ∉ heads (P ++ Ps.flatten))
        | none => true) && layered Ps

theorem derives_frame {P : List Rule} {E N : Interp} {f : Fact} (h : f.rel ∉ heads P) :
    Derives P E N f ↔ E f := by
  constructor
  · intro hd
    cases hd with
    | base he => exact he
    | step hr σ _ _ => exact absurd (List.mem_map.2 ⟨_, hr, rfl⟩) h
  · exact .base

theorem model_frame (Ps : List (List Rule)) : ∀ {E : Interp} {f : Fact}, f.rel ∉ heads Ps.flatten →
    (Model Ps E f ↔ E f) := by
  induction Ps with
  | nil => intros; exact Iff.rfl
  | cons P Ps ih =>
    intro E f h
    simp only [heads, List.flatten_cons, List.map_append, List.mem_append, not_or] at h
    simp only [Model]
    rw [ih h.2, derives_frame h.1]

theorem model_mono (Ps : List (List Rule)) : ∀ {E : Interp} {f : Fact}, E f → Model Ps E f := by
  induction Ps with
  | nil => intro E f h; exact h
  | cons P Ps ih => intro E f h; exact ih (.base h)

theorem static_congr {M N : Interp} {B : List Nat} {σ : Sub} {l : Lit}
    (h : ∀ n, l.staticRel = some n → ∀ f : Fact, f.rel = n → (M f ↔ N f)) :
    l.Static M B σ ↔ l.Static N B σ := by
  cases l with
  | pos a | eq s t | ne s t => exact Iff.rfl
  | neg a =>
    have h : ∀ τ, M (a.inst τ) ↔ N (a.inst τ) := fun τ => h a.rel rfl _ rfl
    simp only [Lit.Static, h]
  | atLeast n a =>
    simp only [Lit.Static]
    refine exists_congr fun D => and_congr_right fun _ => and_congr_right fun _ => ?_
    refine forall_congr' fun f => forall_congr' fun _ => ?_
    constructor
    · rintro ⟨h1, τ, h2, rfl⟩; exact ⟨(h a.rel rfl _ rfl).1 h1, τ, h2, rfl⟩
    · rintro ⟨h1, τ, h2, rfl⟩; exact ⟨(h a.rel rfl _ rfl).2 h1, τ, h2, rfl⟩

/-- With well-ordered layers, the final model satisfies every rule, negation included. -/
theorem model_is_model (Ps : List (List Rule)) : ∀ {E : Interp}, layered Ps = true →
    ∀ r ∈ Ps.flatten, ∀ σ, BodyHolds (Model Ps E) (Model Ps E) r.body σ → Model Ps E (r.head.inst σ) := by
  induction Ps with
  | nil => intro E _ r hr; simp at hr
  | cons P Ps ih =>
    intro E hl r hr σ hb
    simp only [layered, Bool.and_eq_true, List.all_eq_true] at hl
    rw [List.flatten_cons] at hr
    rcases List.mem_append.1 hr with hr | hr
    · simp only [Model] at hb ⊢
      refine model_mono Ps (.step hr σ (fun a ha => ?_) (fun l hl' => ?_))
      · have := hl.1 r hr _ ha
        simp only [decide_eq_true_eq] at this
        exact (model_frame Ps (by simpa [Atom.inst] using this)).1 (hb.1 a ha)
      · refine (static_congr ?_).1 (hb.2 l hl')
        intro n hn f hf
        have h1 := hl.1 r hr l hl'
        have h2 : n ∉ heads (P ++ Ps.flatten) := by
          cases l <;> simp_all [Lit.staticRel]
        simp only [heads, List.map_append, List.mem_append, not_or] at h2
        subst hf
        rw [model_frame Ps h2.2, derives_frame h2.1]
    · exact ih hl.2 r hr σ hb

/-- Counting to a fixed number is "there are" with "different": the case used by the laws. -/
theorem atLeast_three {N : Interp} {B : List Nat} {σ : Sub} {a : Atom} :
    (Lit.atLeast 3 a).Static N B σ ↔ ∃ τ₁ τ₂ τ₃, (AgreeOn B σ τ₁ ∧ AgreeOn B σ τ₂ ∧ AgreeOn B σ τ₃) ∧
      (N (a.inst τ₁) ∧ N (a.inst τ₂) ∧ N (a.inst τ₃)) ∧
      a.inst τ₁ ≠ a.inst τ₂ ∧ a.inst τ₁ ≠ a.inst τ₃ ∧ a.inst τ₂ ≠ a.inst τ₃ := by
  constructor
  · rintro ⟨D, hl, hd, h⟩
    match D, hl with
    | [f, g, k], _ =>
      obtain ⟨h1, τ₁, g1, rfl⟩ := h f (by simp)
      obtain ⟨h2, τ₂, g2, rfl⟩ := h g (by simp)
      obtain ⟨h3, τ₃, g3, rfl⟩ := h k (by simp)
      simp at hd
      exact ⟨τ₁, τ₂, τ₃, ⟨g1, g2, g3⟩, ⟨h1, h2, h3⟩, hd.1.1, hd.1.2, hd.2⟩
  · rintro ⟨τ₁, τ₂, τ₃, ⟨g1, g2, g3⟩, ⟨h1, h2, h3⟩, n1, n2, n3⟩
    refine ⟨[a.inst τ₁, a.inst τ₂, a.inst τ₃], rfl, by simp [n1, n2, n3], ?_⟩
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨h1, _, g1, rfl⟩
    · exact ⟨h2, _, g2, rfl⟩
    · exact ⟨h3, _, g3, rfl⟩

end Cscl.Law
