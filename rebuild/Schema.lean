import Laws
/-! Each schema of laws stated once: a verb is an argument, tables hold the rows, and every copy follows.
Check: `lean -o DIR/Law.olean Law.lean`, `LEAN_PATH=DIR lean -o DIR/Laws.olean Laws.lean`, `LEAN_PATH=DIR lean Schema.lean`.

The language of `Law.lean` is kept as it is. A statement `r(a, b)` is read as the fact `said(r, a, b)`, so a variable
can stand for the verb. Every other relation is a table: a finite list of rows given with the laws.

Result: the 359 laws become 44 schemas with 177 rows and 85 laws of their own (`merged`, `tables`, `rest`).
`world_iff`: the merged laws have one stable meaning. `world_eval`: the evaluator of `Law.lean` computes it.
`same_relations`, `same_violations`: it agrees with the YAML laws on every fact set, given an order for the counters. -/

set_option autoImplicit false

namespace Cscl.Schema
open Cscl.Law

/-! ## Stable meaning: least fixed point with negation and counting read in the result itself -/

def Stable (P : List Rule) (E M : Interp) : Prop := ∀ f, M f ↔ Derives P E M f

theorem derives_mono_rules {P Q : List Rule} {E N : Interp} (h : ∀ r ∈ P, r ∈ Q) {f : Fact}
    (hf : Derives P E N f) : Derives Q E N f := by
  induction hf with
  | base he => exact .base he
  | step hr σ _ hs ih => exact .step (h _ hr) σ ih hs

/-- A layered program has one stable meaning, its layered one. -/
theorem stable_unique (Ps : List (List Rule)) : ∀ {E M : Interp}, layered Ps = true → Stable Ps.flatten E M →
    ∀ f, M f ↔ Model Ps E f := by
  induction Ps with
  | nil =>
    intro E M _ h f
    rw [h f]; exact derives_frame (by simp [heads])
  | cons P Ps ih =>
    intro E M hl h
    simp only [layered, Bool.and_eq_true, List.all_eq_true] at hl
    have hst : ∀ r ∈ P, ∀ l ∈ r.body, ∀ σ : Sub, l.Static E (bvars r.body) σ ↔ l.Static M (bvars r.body) σ := by
      intro r hr l hl' σ
      refine static_congr fun n hn g hg => ?_
      have h1 := hl.1 r hr l hl'
      have h2 : n ∉ heads (P ++ Ps.flatten) := by cases l <;> simp_all [Lit.staticRel]
      rw [h g]; exact (derives_frame (by rw [hg]; simpa using h2)).symm
    refine ih hl.2 fun f => ?_
    rw [h f]
    constructor
    · refine derives_least ⟨fun g hg => .base (.base hg), fun r hr σ hb => ?_⟩ f
      rcases List.mem_append.1 (List.flatten_cons ▸ hr) with hr | hr
      · refine .base (.step hr σ (fun a ha => ?_) fun l hl' => (hst r hr l hl' σ).2 (hb.2 l hl'))
        have := hl.1 r hr _ ha
        simp only [decide_eq_true_eq] at this
        exact (derives_frame (by simpa [Atom.inst] using this)).1 (hb.1 a ha)
      · exact .step hr σ hb.1 hb.2
    · refine derives_least ⟨fun g hg => ?_, fun r hr σ hb => .step (by simp [hr]) σ hb.1 hb.2⟩ f
      induction hg with
      | base he => exact .base he
      | @step r hr σ _ hs ihp => exact .step (by simp [hr]) σ ihp fun l hl' => (hst r hr l hl' σ).1 (hs l hl')

theorem model_derives (Q : List Rule) (E0 N : Interp) (Ps : List (List Rule)) : ∀ {E : Interp},
    layered Ps = true → (∀ r ∈ Ps.flatten, r ∈ Q) → (∀ f, E f → Derives Q E0 N f) →
    (∀ f, Model Ps E f ↔ N f) → ∀ f, Model Ps E f → Derives Q E0 N f := by
  induction Ps with
  | nil => intro E _ _ h _; exact h
  | cons P Ps ih =>
    intro E hl hq hE hN
    have hl0 := hl
    simp only [layered, Bool.and_eq_true, List.all_eq_true] at hl
    refine ih hl.2 (fun r hr => hq r (by simp [hr])) (fun f hf => ?_) hN
    induction hf with
    | base he => exact hE _ he
    | @step r hr σ _ hst ihp =>
      refine .step (hq r (by simp [hr])) σ ihp fun l hl' => (static_congr ?_).1 (hst l hl')
      intro n hn g hg
      have h1 := hl.1 r hr l hl'
      have h2 : n ∉ heads (P ++ Ps.flatten) := by cases l <;> simp_all [Lit.staticRel]
      rw [← hN g]
      exact (model_frame (P :: Ps) (by rw [hg]; simpa using h2)).symm

/-- The layered meaning of `Law.lean` is the stable meaning of its rules. -/
theorem model_stable {Ps : List (List Rule)} (hl : layered Ps = true) (E : Interp) :
    Stable Ps.flatten E (Model Ps E) := fun f =>
  ⟨model_derives _ E _ Ps hl (fun _ h => h) (fun _ h => .base h) (fun _ => Iff.rfl) f,
    derives_least ⟨fun _ h => model_mono Ps h, model_is_model Ps hl⟩ f⟩

/-! ## Substitution in laws -/

def tsb (θ : Nat → Term) : Term → Term
  | .var n => θ n
  | .const s => .const s
def asb (θ : Nat → Term) (a : Atom) : Atom := ⟨a.rel, a.args.map (tsb θ)⟩
def lsb (θ : Nat → Term) : Lit → Lit
  | .pos a => .pos (asb θ a)
  | .neg a => .neg (asb θ a)
  | .eq s t => .eq (tsb θ s) (tsb θ t)
  | .ne s t => .ne (tsb θ s) (tsb θ t)
  | .atLeast n a => .atLeast n (asb θ a)

def after (θ : Nat → Term) (σ : Sub) : Sub := fun n => (θ n).inst σ

theorem tsb_inst (θ : Nat → Term) (σ : Sub) (t : Term) : (tsb θ t).inst σ = t.inst (after θ σ) := by
  cases t <;> rfl

theorem asb_inst (θ : Nat → Term) (σ : Sub) (a : Atom) : (asb θ a).inst σ = a.inst (after θ σ) := by
  simp only [Atom.inst, asb, List.map_map]
  congr 1
  exact List.map_congr_left fun t _ => tsb_inst θ σ t

theorem mem_argVars {ts : List Term} {n : Nat} : n ∈ argVars ts ↔ Term.var n ∈ ts := by
  induction ts with
  | nil => simp [argVars]
  | cons t ts ih => cases t <;> simp [argVars, Term.vars, ih]

theorem mem_bvars {ls : List Lit} {n : Nat} : n ∈ bvars ls ↔ ∃ a, Lit.pos a ∈ ls ∧ n ∈ a.vars := by
  induction ls with
  | nil => simp [bvars]
  | cons l ls ih =>
    cases l <;> simp only [bvars, List.mem_append, ih, List.mem_cons, reduceCtorEq, false_or, Lit.pos.injEq]
    constructor
    · rintro (h | ⟨a, h1, h2⟩)
      · exact ⟨_, .inl rfl, h⟩
      · exact ⟨a, .inr h1, h2⟩
    · rintro ⟨a, rfl | h1, h2⟩
      · exact .inl h2
      · exact .inr ⟨a, h1, h2⟩

theorem mem_asb_vars {θ : Nat → Term} {a : Atom} {n : Nat} :
    n ∈ (asb θ a).vars ↔ ∃ m ∈ a.vars, θ m = .var n := by
  simp only [Atom.vars, asb, mem_argVars, List.mem_map]
  constructor
  · rintro ⟨t, ht, he⟩
    cases t with
    | var m => exact ⟨m, ht, he⟩
    | const s => cases he
  · rintro ⟨m, hm, he⟩; exact ⟨_, hm, he⟩

/-- `θ` turns a law with bound variables `B'` into one with bound variables `B`; `g` names the variables back. -/
structure Fold (θ : Nat → Term) (g : Nat → Nat) (B' B : List Nat) (V : Nat → Prop) : Prop where
  key : ∀ m, V m → ∀ s, θ m = .const s → m ∈ B'
  back : ∀ m, V m → ∀ n, θ m = .var n → g n = m
  low : ∀ n ∈ B, g n ∈ B' ∧ θ (g n) = .var n
  up : ∀ m ∈ B', ∀ n, θ m = .var n → n ∈ B

theorem fold_atom {θ : Nat → Term} {g : Nat → Nat} {B' B : List Nat} {V : Nat → Prop} (F : Fold θ g B' B V)
    {a : Atom} (ha : ∀ n ∈ a.vars, V n) (σ : Sub) (f : Fact) :
    (∃ τ, AgreeOn B' (after θ σ) τ ∧ a.inst τ = f) ↔ ∃ τ, AgreeOn B σ τ ∧ (asb θ a).inst τ = f := by
  constructor
  · rintro ⟨τ, h, rfl⟩
    refine ⟨fun n => τ (g n), fun n hn => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := F.low n hn
      show σ n = τ (g n)
      rw [← h _ h1]; simp [after, h2, Term.inst]
    · rw [asb_inst]
      refine atom_congr fun m hm => ?_
      cases ht : θ m with
      | const s => rw [← h m (F.key m (ha m hm) s ht)]; simp [after, ht, Term.inst]
      | var n => simp [after, ht, Term.inst, F.back m (ha m hm) n ht]
  · rintro ⟨τ, h, rfl⟩
    refine ⟨after θ τ, fun m hm => ?_, (asb_inst ..).symm⟩
    cases ht : θ m with
    | const s => simp [after, ht, Term.inst]
    | var n => simpa [after, ht, Term.inst] using h n (F.up m hm n ht)

theorem fold_static {θ : Nat → Term} {g : Nat → Nat} {B' B : List Nat} {V : Nat → Prop} (F : Fold θ g B' B V)
    {l : Lit} (hl : ∀ n ∈ l.vars, V n) (N : Interp) (σ : Sub) :
    (lsb θ l).Static N B σ ↔ l.Static N B' (after θ σ) := by
  cases l with
  | pos a => exact Iff.rfl
  | eq s t | ne s t => simp only [lsb, Lit.Static, tsb_inst]
  | neg a =>
    simp only [lsb, Lit.Static]
    have h := fold_atom F (a := a) hl σ
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨τ, h1, h2⟩
      obtain ⟨τ', h3, h4⟩ := (h _).2 ⟨τ, h1, rfl⟩
      exact ⟨τ', h3, by rw [h4]; exact h2⟩
    · rintro ⟨τ, h1, h2⟩
      obtain ⟨τ', h3, h4⟩ := (h _).1 ⟨τ, h1, rfl⟩
      exact ⟨τ', h3, by rw [h4]; exact h2⟩
  | atLeast n a =>
    simp only [lsb, Lit.Static, fold_atom F (a := a) hl σ]

/-- Truth of the head of a check. -/
def HeadOk (M : Interp) (B : List Nat) (σ : Sub) : Lit → Prop
  | .pos a => M (a.inst σ)
  | l => l.Static M B σ

theorem met_iff {M : Interp} {c : Check} :
    c.Met M ↔ ∀ σ, BodyHolds M M c.body σ → HeadOk M (bvars c.body) σ c.head := by
  obtain ⟨b, h⟩ := c; cases h <;> exact Iff.rfl

theorem fold_head {θ : Nat → Term} {g : Nat → Nat} {B' B : List Nat} {V : Nat → Prop} (F : Fold θ g B' B V)
    {l : Lit} (hl : ∀ n ∈ l.vars, V n) (M : Interp) (σ : Sub) :
    HeadOk M B σ (lsb θ l) ↔ HeadOk M B' (after θ σ) l := by
  cases l with
  | pos a => simp only [lsb, HeadOk, asb_inst]
  | _ => exact fold_static F hl M σ

/-! ## Renaming: two laws that differ in variable names and in the order of premises -/

def look (ρ : List (Nat × Nat)) (n : Nat) : Nat := (ρ.lookup n).getD n
def ren (f : Nat → Nat) : Nat → Term := fun n => .var (f n)

def matchT : Term → Term → List (Nat × Nat) → Option (List (Nat × Nat))
  | .var m, .var n, ρ => match ρ.lookup m with
    | some k => if k = n then some ρ else none
    | none => some ((m, n) :: ρ)
  | .const s, .const t, ρ => if s = t then some ρ else none
  | _, _, _ => none

def matchTs : List Term → List Term → List (Nat × Nat) → Option (List (Nat × Nat))
  | [], [], ρ => some ρ
  | s :: ss, t :: ts, ρ => (matchT s t ρ).bind (matchTs ss ts)
  | _, _, _ => none

def matchL (l l' : Lit) (ρ : List (Nat × Nat)) : Option (List (Nat × Nat)) :=
  let atom := fun (a b : Atom) => if a.rel = b.rel then matchTs a.args b.args ρ else none
  match l, l' with
  | .pos a, .pos b | .neg a, .neg b => atom a b
  | .atLeast m a, .atLeast n b => if m = n then atom a b else none
  | .eq s t, .eq s' t' | .ne s t, .ne s' t' => matchTs [s, t] [s', t'] ρ
  | _, _ => none

def matchB (ls' : List Lit) : List Lit → List (Nat × Nat) → List (List (Nat × Nat))
  | [], ρ => [ρ]
  | l :: ls, ρ => ls'.flatMap fun l' => match matchL l l' ρ with
    | some ρ' => matchB ls' ls ρ'
    | none => []

def Check.vars (c : Check) : List Nat := c.body.flatMap Lit.vars ++ c.head.vars

/-- `ρ` renames `c` to `d`, with no two variables of `c` made one. -/
def renames (c d : Check) (ρ : List (Nat × Nat)) : Bool :=
  let inv := ρ.map fun x => (x.2, x.1)
  let body := c.body.map (lsb (ren (look ρ)))
  decide (lsb (ren (look ρ)) c.head = d.head) && body.all (fun l => decide (l ∈ d.body)) &&
    d.body.all (fun l => decide (l ∈ body)) && (Check.vars c).all fun n => decide (look inv (look ρ n) = n)

/-- The search is unproved; what it finds is checked by `renames`. -/
def alpha (c d : Check) : Bool :=
  match matchL c.head d.head [] with
  | some ρ => decide (c.body.length = d.body.length) && (matchB d.body c.body ρ).any (renames c d)
  | none => false

theorem alpha_sound {c d : Check} (h : alpha c d = true) : ∃ f : Nat → Nat, lsb (ren f) c.head = d.head ∧
    ∀ (M N : Interp) (σ : Sub), (BodyHolds M N d.body σ ↔ BodyHolds M N c.body (after (ren f) σ)) ∧
      (HeadOk M (bvars d.body) σ d.head ↔ HeadOk M (bvars c.body) (after (ren f) σ) c.head) := by
  simp only [alpha] at h
  split at h
  · simp only [Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨-, ρ, -, h⟩ := h
    simp only [renames, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    generalize look (ρ.map fun x => (x.2, x.1)) = g at h4
    generalize look ρ = f at h1 h2 h3 h4
    have hV : ∀ l ∈ c.body, ∀ n ∈ l.vars, n ∈ Check.vars c := fun l hl n hn =>
      List.mem_append.2 (.inl (List.mem_flatMap.2 ⟨l, hl, hn⟩))
    have F : Fold (ren f) g (bvars c.body) (bvars d.body) (· ∈ Check.vars c) := by
      refine ⟨fun m _ s hs => by simp [ren] at hs, fun m hm n hn => ?_, fun n hn => ?_, fun m hm n hn => ?_⟩
      · simp only [ren, Term.var.injEq] at hn; subst hn; exact h4 m hm
      · obtain ⟨a, ha, hn⟩ := mem_bvars.1 hn
        obtain ⟨l, hl, he⟩ := List.mem_map.1 (h3 _ ha)
        cases l <;> simp only [lsb, reduceCtorEq, Lit.pos.injEq] at he
        subst he
        obtain ⟨m, hm, he⟩ := mem_asb_vars.1 hn
        simp only [ren, Term.var.injEq] at he
        have := h4 m (hV _ hl m hm)
        subst he
        rw [this]; exact ⟨mem_bvars.2 ⟨_, hl, hm⟩, rfl⟩
      · obtain ⟨a, ha, hm⟩ := mem_bvars.1 hm
        exact mem_bvars.2 ⟨_, h2 _ (List.mem_map.2 ⟨_, ha, rfl⟩), mem_asb_vars.2 ⟨m, hm, hn⟩⟩
    refine ⟨f, h1, fun M N σ => ⟨⟨fun hb => ⟨fun a ha => ?_, fun l hl => ?_⟩, fun hb => ⟨fun a ha => ?_, fun l hl => ?_⟩⟩, ?_⟩⟩
    · rw [← asb_inst]; exact hb.1 _ (h2 _ (List.mem_map.2 ⟨_, ha, rfl⟩))
    · exact (fold_static F (hV l hl) N σ).1 (hb.2 _ (h2 _ (List.mem_map.2 ⟨_, hl, rfl⟩)))
    · obtain ⟨l, hl, he⟩ := List.mem_map.1 (h3 _ ha)
      cases l <;> simp only [lsb, reduceCtorEq, Lit.pos.injEq] at he
      subst he; rw [asb_inst]; exact hb.1 _ hl
    · obtain ⟨l', hl', rfl⟩ := List.mem_map.1 (h3 _ hl)
      exact (fold_static F (hV l' hl') N σ).2 (hb.2 _ hl')
    · rw [← h1]; exact fold_head F (fun n hn => List.mem_append.2 (.inr hn)) M σ
  · cases h

def clause (r : Rule) : Check := ⟨r.body, .pos r.head⟩

/-- Rules that all have a renamed copy in `Q` derive no more than `Q`. -/
theorem derives_alpha {P Q : List Rule}
    (h : ∀ r ∈ P, r ∈ Q ∨ ∃ q ∈ Q, alpha (clause q) (clause r) = true) {E N : Interp} :
    ∀ f, Derives P E N f → Derives Q E N f := by
  refine derives_least ⟨fun _ he => .base he, fun r hr σ hb => ?_⟩
  rcases h r hr with hq | ⟨q, hq, ha⟩
  · exact .step hq σ hb.1 hb.2
  obtain ⟨f, h1, h2⟩ := alpha_sound ha
  have hb' := ((h2 _ N σ).1).1 hb
  simp only [clause, lsb, Lit.pos.injEq] at h1
  rw [← h1, asb_inst]
  exact .step hq _ hb'.1 hb'.2

theorem met_alpha {c d : Check} (h : alpha c d = true) {M : Interp} (hc : c.Met M) : d.Met M := by
  obtain ⟨f, _, h2⟩ := alpha_sound h
  rw [met_iff] at hc ⊢
  exact fun σ hb => (h2 M M σ).2.2 (hc _ ((h2 M M σ).1.1 hb))

/-! ## Statements with the verb as an argument, and tables -/

def liftF (f : Fact) : Fact := ⟨"said", f.rel :: f.args⟩
def liftA (a : Atom) : Atom := ⟨"said", .const a.rel :: a.args⟩
def liftL : Lit → Lit
  | .pos a => .pos (liftA a)
  | .neg a => .neg (liftA a)
  | .atLeast n a => .atLeast n (liftA a)
  | l => l
def liftR (r : Rule) : Rule := ⟨r.body.map liftL, liftA r.head⟩
def liftC (c : Check) : Check := ⟨c.body.map liftL, liftL c.head⟩

/-- The world of a schema program: the rows of the tables, and `M` with each verb as an argument. -/
def liftI (T : List Fact) (M : Interp) : Interp := fun g => g ∈ T ∨ ∃ f, M f ∧ liftF f = g

def noSaid (T : List Fact) : Bool := T.all fun f => decide (f.rel ≠ "said")

theorem liftF_inj {f g : Fact} (h : liftF f = liftF g) : f = g := by
  cases f; cases g; simp_all [liftF]

theorem liftI_lift {T : List Fact} (hT : noSaid T = true) {M : Interp} {f : Fact} :
    liftI T M (liftF f) ↔ M f := by
  constructor
  · rintro (h | ⟨g, h, he⟩)
    · have := List.all_eq_true.1 hT _ h; simp [liftF] at this
    · rw [← liftF_inj he]; exact h
  · exact fun h => .inr ⟨f, h, rfl⟩

theorem liftI_tab {T : List Fact} {M : Interp} {f : Fact} (hf : f.rel ≠ "said") : liftI T M f ↔ f ∈ T := by
  constructor
  · rintro (h | ⟨g, _, rfl⟩)
    · exact h
    · exact absurd rfl hf
  · exact .inl

theorem liftA_inst (a : Atom) (σ : Sub) : (liftA a).inst σ = liftF (a.inst σ) := rfl

theorem liftA_vars (a : Atom) : (liftA a).vars = a.vars := by simp [liftA, Atom.vars, argVars, Term.vars]

theorem bvars_lift (ls : List Lit) : bvars (ls.map liftL) = bvars ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih => cases l <;> simp [bvars, liftL, ih, liftA_vars]

theorem lift_static {T : List Fact} (hT : noSaid T = true) {N : Interp} {B : List Nat} {σ : Sub} {l : Lit} :
    (liftL l).Static (liftI T N) B σ ↔ l.Static N B σ := by
  cases l with
  | pos a | eq s t | ne s t => exact Iff.rfl
  | neg a => simp only [liftL, Lit.Static, liftA_inst, liftI_lift hT]
  | atLeast n a =>
    simp only [liftL, Lit.Static, liftA_inst]
    constructor
    · rintro ⟨D, h1, h2, h3⟩
      have hD : ∃ D0 : List Fact, D = D0.map liftF := by
        clear h1 h2
        induction D with
        | nil => exact ⟨[], rfl⟩
        | cons d D ih =>
          obtain ⟨D0, rfl⟩ := ih fun f hf => h3 f (List.mem_cons_of_mem _ hf)
          obtain ⟨_, τ, _, rfl⟩ := h3 d (List.mem_cons_self ..)
          exact ⟨_ :: D0, rfl⟩
      obtain ⟨D0, rfl⟩ := hD
      refine ⟨D0, by simpa using h1, (List.pairwise_map.1 h2).imp fun h he => h (by rw [he]), fun f hf => ?_⟩
      obtain ⟨h4, τ, h5, h6⟩ := h3 _ (List.mem_map.2 ⟨f, hf, rfl⟩)
      exact ⟨(liftI_lift hT).1 h4, τ, h5, liftF_inj h6⟩
    · rintro ⟨D, h1, h2, h3⟩
      refine ⟨D.map liftF, by simpa using h1, List.pairwise_map.2 (h2.imp fun h he => h (liftF_inj he)), fun f hf => ?_⟩
      obtain ⟨f0, hf0, rfl⟩ := List.mem_map.1 hf
      obtain ⟨h4, τ, h5, rfl⟩ := h3 _ hf0
      exact ⟨(liftI_lift hT).2 h4, τ, h5, rfl⟩

theorem lift_body {T : List Fact} (hT : noSaid T = true) {M N : Interp} {ls : List Lit} {σ : Sub} :
    BodyHolds M (liftI T N) (ls.map liftL) σ ↔ BodyHolds (fun f => M (liftF f)) N ls σ := by
  constructor
  · refine fun h => ⟨fun a ha => h.1 _ (List.mem_map.2 ⟨_, ha, rfl⟩), fun l hl => ?_⟩
    have := h.2 _ (List.mem_map.2 ⟨_, hl, rfl⟩)
    rw [bvars_lift] at this
    exact (lift_static hT).1 this
  · refine fun h => ⟨fun a ha => ?_, fun l hl => ?_⟩
    · obtain ⟨l, hl, he⟩ := List.mem_map.1 ha
      cases l <;> simp only [liftL, reduceCtorEq, Lit.pos.injEq] at he
      subst he; exact h.1 _ hl
    · obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
      rw [bvars_lift]; exact (lift_static hT).2 (h.2 _ hl0)

theorem lift_body_self {T : List Fact} (hT : noSaid T = true) {M N : Interp} {ls : List Lit} {σ : Sub} :
    BodyHolds (liftI T M) (liftI T N) (ls.map liftL) σ ↔ BodyHolds M N ls σ := by
  rw [lift_body hT, show (fun f => liftI T M (liftF f)) = M from funext fun f => propext (liftI_lift hT)]

theorem lift_head {T : List Fact} (hT : noSaid T = true) {M : Interp} {B : List Nat} {σ : Sub} {l : Lit} :
    HeadOk (liftI T M) B σ (liftL l) ↔ HeadOk M B σ l := by
  cases l with
  | pos a => simp only [liftL, HeadOk, liftA_inst, liftI_lift hT]
  | neg a => exact lift_static hT (l := .neg a)
  | atLeast n a => exact lift_static hT (l := .atLeast n a)
  | eq s t | ne s t => exact Iff.rfl

/-! ## Copies: fill the table variables of a schema with each row -/

def isTab : Lit → Bool
  | .pos a => decide (a.rel ≠ "said")
  | _ => false

def row (e : Env) : Nat → Term := fun n => match e.lookup n with
  | some s => .const s
  | none => .var n

def rows (T : List Fact) (body : List Lit) : List Env := solve T (body.filter isTab) []
def fill (e : Env) (body : List Lit) : List Lit := (body.filter fun l => !isTab l).map (lsb (row e))

theorem row_agree {e : Env} {σ : Sub} (h : Agree e σ) : after (row e) σ = σ := by
  funext n
  simp only [after, row]
  split
  · next s hs => exact (h n s hs).symm
  · rfl

theorem agree_row (e : Env) (σ : Sub) : Agree e (after (row e) σ) := by
  intro n s h; simp [after, row, h, Term.inst]

theorem row_fold {T : List Fact} {body : List Lit} {e : Env} (he : e ∈ rows T body) :
    Fold (row e) id (bvars body) (bvars (fill e body)) (fun _ => True) := by
  have hB : ∀ n, Bound e n ↔ n ∈ bvars (body.filter isTab) := fun n => by
    simpa [not_bound_nil] using (solve_sound he).2 n
  have hv : ∀ m n, row e m = .var n → m = n ∧ e.lookup m = none := by
    intro m n h; simp only [row] at h; split at h
    · cases h
    · next hn => cases h; exact ⟨rfl, hn⟩
  refine ⟨fun m _ s hs => ?_, fun m _ n h => (hv m n h).1.symm, fun n hn => ?_, fun m hm n h => ?_⟩
  · have : m ∈ bvars (body.filter isTab) := (hB m).1 (by
      simp only [row] at hs; split at hs
      · next c hc => exact ⟨c, hc⟩
      · cases hs)
    obtain ⟨a, ha, hm⟩ := mem_bvars.1 this
    exact mem_bvars.2 ⟨a, (List.mem_filter.1 ha).1, hm⟩
  · obtain ⟨a, ha, hn⟩ := mem_bvars.1 hn
    obtain ⟨l, hl, hle⟩ := List.mem_map.1 ha
    cases l <;> simp only [lsb, reduceCtorEq, Lit.pos.injEq] at hle
    subst hle
    obtain ⟨m, hm, h⟩ := mem_asb_vars.1 hn
    obtain ⟨rfl, _⟩ := hv m n h
    exact ⟨mem_bvars.2 ⟨_, (List.mem_filter.1 hl).1, hm⟩, h⟩
  · obtain ⟨rfl, hn⟩ := hv m n h
    obtain ⟨a, ha, hm⟩ := mem_bvars.1 hm
    cases ht : isTab (.pos a) with
    | true =>
      obtain ⟨c, hc⟩ := (hB m).2 (mem_bvars.2 ⟨a, List.mem_filter.2 ⟨ha, ht⟩, hm⟩)
      rw [hn] at hc; cases hc
    | false =>
      exact mem_bvars.2 ⟨_, List.mem_map.2 ⟨_, List.mem_filter.2 ⟨ha, by simp [ht]⟩, rfl⟩,
        mem_asb_vars.2 ⟨m, hm, h⟩⟩

theorem fill_body {T : List Fact} {body : List Lit} {e : Env} (he : e ∈ rows T body) {M N : Interp}
    (hT : ∀ f ∈ T, M f) (σ : Sub) :
    BodyHolds M N (fill e body) σ ↔ BodyHolds M N body (after (row e) σ) := by
  have F := row_fold he
  constructor
  · refine fun h => ⟨fun a ha => ?_, fun l hl => ?_⟩
    · cases ht : isTab (.pos a) with
      | true => exact hT _ (((solve_sound he).1 _ (agree_row e σ)).2 a (List.mem_filter.2 ⟨ha, ht⟩))
      | false =>
        rw [← asb_inst]
        exact h.1 _ (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨ha, by simp [ht]⟩, rfl⟩)
    · cases ht : isTab l with
      | true => cases l <;> first | trivial | cases ht
      | false =>
        exact (fold_static F (fun _ _ => trivial) N σ).1
          (h.2 _ (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hl, by simp [ht]⟩, rfl⟩))
  · refine fun h => ⟨fun a ha => ?_, fun l hl => ?_⟩
    · obtain ⟨l, hl, hle⟩ := List.mem_map.1 ha
      cases l <;> simp only [lsb, reduceCtorEq, Lit.pos.injEq] at hle
      subst hle; rw [asb_inst]; exact h.1 _ (List.mem_filter.1 hl).1
    · obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
      exact (fold_static F (fun _ _ => trivial) N σ).2 (h.2 _ (List.mem_filter.1 hl0).1)

/-- When the body holds in a world whose tables are `T`, some row was used. -/
theorem row_of_body {T : List Fact} {body : List Lit} {M N : Interp} (hT : ∀ f, f.rel ≠ "said" → M f → f ∈ T)
    {σ : Sub} (h : BodyHolds M N body σ) : ∃ e ∈ rows T body, Agree e σ := by
  refine solve_complete (by intro n c hc; simp at hc) fun a ha => ?_
  obtain ⟨h1, h2⟩ := List.mem_filter.1 ha
  exact hT _ (by simpa [isTab, Atom.inst] using h2) (h.1 a h1)

/-! ## Compiling a schema to laws of `Law.lean`, whose evaluator then runs them -/

def backA (a : Atom) : Atom := match a.args with
  | .const k :: ts => ⟨k, ts⟩
  | _ => a
def backL : Lit → Lit
  | .pos a => .pos (backA a)
  | .neg a => .neg (backA a)
  | .atLeast n a => .atLeast n (backA a)
  | l => l

def copiesC (T : List Fact) (c : Check) : List Check :=
  (rows T c.body).map fun e => ⟨fill e c.body, lsb (row e) c.head⟩
def compileC (T : List Fact) (c : Check) : List Check :=
  (copiesC T c).map fun x => ⟨x.body.map backL, backL x.head⟩
def copiesR (T : List Fact) (r : Rule) : List Rule :=
  (rows T r.body).map fun e => ⟨fill e r.body, asb (row e) r.head⟩
def compileR (T : List Fact) (r : Rule) : List Rule :=
  (copiesR T r).map fun x => ⟨x.body.map backL, backA x.head⟩

/-- The one safety condition of schemas: after filling, every verb is a constant. -/
def verbsBound (T : List Fact) (P : List Rule) (Q : List Check) : Bool :=
  P.all (fun r => (copiesR T r).all fun x => decide (liftR ⟨x.body.map backL, backA x.head⟩ = x)) &&
    Q.all fun c => (copiesC T c).all fun x => decide (liftC ⟨x.body.map backL, backL x.head⟩ = x)

theorem derives_schema {T : List Fact} {P : List Rule} (hT : noSaid T = true) (hv : verbsBound T P [] = true)
    {E N : Interp} (g : Fact) :
    Derives P (liftI T E) (liftI T N) g ↔ liftI T (Derives (P.flatMap (compileR T)) E N) g := by
  simp only [verbsBound, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
  constructor
  · refine derives_least (M := liftI T (Derives (P.flatMap (compileR T)) E N)) ⟨?_, fun r hr σ hb => ?_⟩ g
    · rintro f (h | ⟨f, h, rfl⟩)
      · exact .inl h
      · exact .inr ⟨f, .base h, rfl⟩
    · obtain ⟨e, he, ha⟩ := row_of_body (fun f hf h => (liftI_tab hf).1 h) hb
      have h1 := (fill_body he (fun f hf => Or.inl hf) σ).2 (by rw [row_agree ha]; exact hb)
      have hx : (⟨fill e r.body, asb (row e) r.head⟩ : Rule) ∈ copiesR T r := List.mem_map.2 ⟨e, he, rfl⟩
      have h2 := hv.1 r hr _ hx
      simp only [liftR, Rule.mk.injEq] at h2
      rw [← h2.1] at h1
      replace h1 := (lift_body_self hT).1 h1
      have h3 : liftI T (Derives (P.flatMap (compileR T)) E N) ((asb (row e) r.head).inst σ) := by
        rw [← h2.2, liftA_inst]
        exact .inr ⟨_, .step (List.mem_flatMap.2 ⟨r, hr, List.mem_map.2 ⟨_, hx, rfl⟩⟩) σ h1.1 h1.2, rfl⟩
      rwa [asb_inst, row_agree ha] at h3
  · rintro (h | ⟨f, h, rfl⟩)
    · exact .base (.inl h)
    · revert f h
      refine derives_least (M := fun f => Derives P (liftI T E) (liftI T N) (liftF f)) ⟨fun f h => .base (.inr ⟨f, h, rfl⟩), fun q hq σ hb => ?_⟩
      obtain ⟨r, hr, hq⟩ := List.mem_flatMap.1 hq
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
      have h2 := hv.1 r hr _ hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      simp only [liftR, Rule.mk.injEq] at h2
      have h1 := (lift_body hT).2 hb
      rw [h2.1, fill_body he (fun f hf => .base (.inl hf))] at h1
      show Derives P (liftI T E) (liftI T N) ((liftA (backA (asb (row e) r.head))).inst σ)
      rw [h2.2, asb_inst]
      exact .step hr _ h1.1 h1.2

/-- The stable meanings of a schema program are the stable meanings of its copies. -/
theorem stable_schema {T : List Fact} {P : List Rule} (hT : noSaid T = true) (hv : verbsBound T P [] = true)
    {E W : Interp} : Stable P (liftI T E) W ↔ ∃ M, Stable (P.flatMap (compileR T)) E M ∧ W = liftI T M := by
  constructor
  · intro h
    have hform : ∀ g, Derives P (liftI T E) W g → g ∈ T ∨ ∃ f, liftF f = g := by
      refine derives_least ⟨?_, fun r hr σ hb => ?_⟩
      · rintro g (h | ⟨f, _, h⟩)
        · exact .inl h
        · exact .inr ⟨f, h⟩
      · obtain ⟨e, he, ha⟩ := row_of_body (T := T) (fun f hf h => by
          rcases h with h | ⟨f, rfl⟩
          · exact h
          · exact absurd rfl hf) hb
        simp only [verbsBound, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
        have h2 := hv.1 r hr _ (List.mem_map.2 ⟨e, he, rfl⟩)
        simp only [liftR, Rule.mk.injEq] at h2
        refine .inr ⟨(backA (asb (row e) r.head)).inst σ, ?_⟩
        rw [← liftA_inst, h2.2, asb_inst, row_agree ha]
    have hW : W = liftI T fun f => W (liftF f) := by
      funext g; apply propext
      constructor
      · intro hg
        rcases hform g ((h g).1 hg) with h1 | ⟨f, rfl⟩
        · exact .inl h1
        · exact .inr ⟨f, hg, rfl⟩
      · rintro (h1 | ⟨f, h1, rfl⟩)
        · exact (h g).2 (.base (.inl h1))
        · exact h1
    refine ⟨_, fun f => ?_, hW⟩
    have h1 := derives_schema hT hv (E := E) (N := fun f => W (liftF f)) (liftF f)
    rw [← hW, liftI_lift hT] at h1
    exact (h _).trans h1
  · rintro ⟨M, h, rfl⟩ g
    rw [derives_schema hT hv, ← funext fun f => propext (h f)]

/-- A schema check is met exactly when all its copies are met. -/
theorem met_schema {T : List Fact} {Q : List Check} (hT : noSaid T = true) (hv : verbsBound T [] Q = true)
    {M : Interp} {c : Check} (hc : c ∈ Q) : c.Met (liftI T M) ↔ ∀ d ∈ compileC T c, d.Met M := by
  simp only [verbsBound, List.all_nil, Bool.true_and, List.all_eq_true, decide_eq_true_eq] at hv
  have hx : ∀ e, e ∈ rows T c.body → ∀ σ,
      ((BodyHolds M M ((fill e c.body).map backL) σ ↔
        BodyHolds (liftI T M) (liftI T M) c.body (after (row e) σ)) ∧
      (HeadOk M (bvars ((fill e c.body).map backL)) σ (backL (lsb (row e) c.head)) ↔
        HeadOk (liftI T M) (bvars c.body) (after (row e) σ) c.head)) := by
    intro e he σ
    have h2 := hv c hc _ (List.mem_map.2 ⟨e, he, rfl⟩)
    simp only [liftC, Check.mk.injEq] at h2
    rw [← fill_body he (M := liftI T M) (fun f hf => Or.inl hf), ← fold_head (row_fold he) (fun _ _ => trivial)]
    constructor
    · conv => rhs; rw [← h2.1]
      exact (lift_body_self hT).symm
    · have h3 := lift_head hT (M := M) (B := bvars ((fill e c.body).map backL)) (σ := σ) (l := backL (lsb (row e) c.head))
      rw [h2.2, ← bvars_lift, h2.1] at h3
      rw [← bvars_lift, h2.1]; exact h3.symm
  constructor
  · intro h d hd
    obtain ⟨x, hx1, rfl⟩ := List.mem_map.1 hd
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx1
    rw [met_iff] at h ⊢
    exact fun σ hb => (hx e he σ).2.2 (h _ ((hx e he σ).1.1 hb))
  · intro h
    rw [met_iff]
    intro σ hb
    obtain ⟨e, he, ha⟩ := row_of_body (fun f hf h => (liftI_tab hf).1 h) hb
    have h3 := met_iff.1 (h _ (List.mem_map.2 ⟨_, List.mem_map.2 ⟨e, he, rfl⟩, rfl⟩)) σ
    have h4 := hx e he σ
    rw [row_agree ha] at h4
    exact h4.2.1 (h3 (h4.1.2 hb))

/-- A law written without tables is its own only copy. -/
theorem compileR_lift (T : List Fact) (r : Rule) : compileR T (liftR r) = [r] := by
  have hid : row [] = Term.var := rfl
  have ht : ∀ ts : List Term, ts.map (tsb Term.var) = ts := fun ts => by
    conv => rhs; rw [← List.map_id ts]
    exact List.map_congr_left fun t _ => by cases t <;> rfl
  have ha : ∀ a : Atom, backA (asb Term.var (liftA a)) = a := fun a => by
    simp [asb, liftA, backA, ht]
  have hl : ∀ l : Lit, backL (lsb Term.var (liftL l)) = l := fun l => by
    cases l with
    | eq s t | ne s t => cases s <;> cases t <;> rfl
    | _ => simp [liftL, lsb, backL, ha]
  have htab : ∀ l : Lit, isTab (liftL l) = false := fun l => by cases l <;> simp [liftL, isTab, liftA]
  have h1 : (r.body.map liftL).filter isTab = [] := by simp [List.filter_eq_nil_iff, htab]
  have h2 : (r.body.map liftL).filter (fun l => !isTab l) = r.body.map liftL := by
    simp [List.filter_eq_self, htab]
  simp only [compileR, copiesR, liftR, rows, h1, solve, fill, h2, List.map_cons, List.map_nil, hid, ha, List.map_map]
  congr 2
  conv => rhs; rw [← List.map_id r.body]
  exact List.map_congr_left fun l _ => hl l

/-! ## The laws, each schema once -/

open Cscl.Laws (v c laws safeLaws)

/-- `s r [a, b]`: the statement `r(a, b)`, that is `said(r, a, b)`; `r` may be a variable. -/
abbrev s (r : Term) (a : List Term) : Lit := .pos ⟨"said", r :: a⟩
abbrev no (r : Term) (a : List Term) : Lit := .neg ⟨"said", r :: a⟩
abbrev t (r : String) (a : List Term) : Lit := .pos ⟨r, a⟩
abbrev d (r : Term) (a : List Term) : Atom := ⟨"said", r :: a⟩
instance : Coe String Term := ⟨Term.const⟩
abbrev x := v 1
abbrev y := v 2
abbrev z := v 3
abbrev w := v 4
abbrev u := v 5
/-- Variables for verbs and other schema arguments. -/
abbrev R := v 11
abbrev S := v 12
abbrev Q := v 13
/-- The head that never holds: "body ⇒ false". -/
def false_ : Lit := .ne (c "") (c "")

def tables : List (String × List (List String)) := [
  -- R ⊆ S
  ("sub", [["extends", "r_parent"], ["r_parent", "r_ancestor"], ["r_parent", "r_kind_up"], ["r_ancestor", "above"],
    ["from", "r_end_from"], ["to", "r_end_to"], ["new_kind", "r_end_new_kind"], ["r_below", "r_overlap"],
    ["mod", "r_limit"], ["val", "r_limit"], ["cmp", "r_limit"], ["r_limit", "r_own"], ["from", "r_own"], ["to", "r_own"],
    ["new_kind", "r_own"], ["r_own", "r_acc"], ["r_acc", "r_has"], ["r_near", "r_pair"], ["r_mod_lacks", "r_mod_differ"],
    ["r_lacks", "r_differ"], ["v_use", "r_visible"], ["r_mod_part", "r_mod_part_up"], ["r_mod_whole", "r_mod_whole_up"],
    ["is", "r_kind"], ["is", "r_ind_kind"], ["of", "r_op_of"], ["x_r_in", "x_r_holds"], ["refer", "n_r_reach"],
    ["int_r_named_by", "int_r_interp"], ["int_r_named_by", "ok_r_interp"]]),
  -- converse of R ⊆ S
  ("conv", [["r_below", "r_overlap"], ["r_mod_lacks", "r_mod_differ"], ["r_lacks", "r_differ"], ["r_near", "r_pair"],
    ["r_def_neg", "r_def_back"]]),
  -- R then S ⊆ Q; a row R, R, R says "R is transitive", rows sub(R, Q) and comp(R, Q, Q) say "Q is the closure of R"
  ("comp", [["part", "part", "part"], ["after", "after", "after"], ["r_kpart", "r_kpart", "r_kpart"],
    ["r_kdep", "r_kdep", "r_kdep"], ["r_visible", "r_visible", "r_visible"], ["r_parent", "r_ancestor", "r_ancestor"],
    ["refer", "n_r_reach", "n_r_reach"], ["r_parent", "r_mod_part_up", "r_mod_part_up"],
    ["r_parent", "r_mod_whole_up", "r_mod_whole_up"], ["r_ancestor", "r_kpart", "r_kpart"],
    ["r_ancestor", "r_kdep", "r_kdep"], ["r_ancestor", "r_in", "r_in"], ["r_ancestor", "r_defined", "r_defined"],
    ["is", "r_below", "r_below"], ["r_kind_up", "r_below", "r_below"], ["r_entail", "axis", "r_entail"],
    ["r_ancestor", "r_own", "r_acc"], ["r_acc", "r_entail", "r_has"], ["of", "r_ancestor", "r_op_of"],
    ["is", "r_ancestor", "r_ind_kind"], ["r_kind", "r_mod_part_up", "r_kmp"], ["r_kind", "r_mod_whole_up", "r_kmw"],
    ["r_in", "r_closed_op", "r_in_op"], ["int_r_named_by", "int_r_obs", "int_r_interp"],
    ["int_r_named_by", "ok_r_obs", "ok_r_interp"]]),
  -- R(a, _) ⇒ S(a)
  ("first", [["holds", "r_verb"], ["pre", "r_verb"], ["neg", "r_qualified"], ["quant", "r_qualified"], ["at", "r_qualified"],
    ["with", "r_with"], ["r_end_new_kind", "r_ternary"], ["r_closed_op", "r_closed"]]),
  -- R(_, a) ⇒ S(a)
  ("second", [["x_r_before", "x_r_has_next"], ["mod_content", "r_named_content"], ["int_r_interp", "int_r_named"],
    ["r_closed_op", "r_closed_verb"]]),
  ("sub1", [["r_root", "r_placed"], ["r_t_part", "r_t_role"], ["r_t_whole", "r_t_role"]]),
  ("reflexive", [["same"], ["r_below"], ["r_kind"], ["int_r_obs"]]),
  ("reflexive_on", [["domain", "r_named"], ["is", "int_r_obs"]]),
  -- R(a, k), R(b, k) ⇒ S(a, b)
  ("same_value", [["sig_class", "int_r_obs"], ["sig_class_r2", "ok_r_obs"]]),
  ("two_ended", [["r_two_ends"], ["r_isverb"]]),
  -- a stated fact of the verb R is S
  ("stated", [["exec.v_x_before", "x_r_before"], ["exec.v_x_after", "x_r_after"], ["exec.v_x_by", "x_r_by"],
    ["exec.v_x_pre", "x_r_pre"], ["exec.v_x_pos", "x_r_pos"], ["exec.v_x_neg", "x_r_neg"], ["exec.v_x_in", "x_r_in"],
    ["exec.v_x_want", "x_r_want"], ["syntax.v_refer", "mem_r_reach"], ["syntax.v_refer", "mem_r_ref"],
    ["syntax.v_measure", "mem_r_do_measure"], ["ontology.v_express", "mem_r_do_express"],
    ["memory.v_externalize", "mem_r_do_externalize"], ["ontology.v_design", "mem_r_do_design"],
    ["ontology.v_come_after", "mem_r_do_after"]]),
  ("stated_kind", [["ontology.v_compose", "r_kpart"], ["ontology.v_depend", "r_kdep"], ["ontology.v_above", "above"]]),
  ("mod_forward", [["ontology.v_compose", "from", "r_kpart"], ["std.v_sum", "from", "r_kpart"],
    ["ontology.v_depend", "from", "r_kdep"]]),
  ("mod_backward", [["ontology.v_compose", "to", "r_kpart"], ["std.v_sum", "new", "r_kpart"],
    ["std.v_sum", "from", "r_kdep"]]),
  ("term", [["from"], ["to"]]),
  ("fact_place", [["from"], ["to"], ["new"]]),
  -- own end, end with inheritance
  ("inherited", [["from", "r_end_from"], ["to", "r_end_to"], ["new_kind", "r_end_new_kind"]]),
  -- the end that a position names
  ("end_at", [["from", "r_end_from"], ["to", "r_end_to"], ["new", "r_end_new_kind"]]),
  -- a position, its end, the opposite end
  ("opposite", [["from", "r_end_from", "r_end_to"], ["to", "r_end_to", "r_end_from"]]),
  ("verb_part", [["from", "to", "r_vpart_ft"], ["to", "from", "r_vpart_tf"], ["from", "new", "r_vpart_fn"],
    ["to", "new", "r_vpart_tn"], ["new", "from", "r_vpart_nf"], ["new", "to", "r_vpart_nt"]]),
  ("role", [["from", "r_vpart_ft", "r_t_part"], ["to", "r_vpart_tf", "r_t_part"], ["from", "r_vpart_tf", "r_t_whole"],
    ["to", "r_vpart_ft", "r_t_whole"]]),
  ("role_new", [["from", "r_vpart_fn", "r_t_part"], ["to", "r_vpart_tn", "r_t_part"], ["from", "r_vpart_nf", "r_t_whole"],
    ["to", "r_vpart_nt", "r_t_whole"]]),
  ("role_mod", [["r_t_part", "r_mod_part"], ["r_t_whole", "r_mod_whole"]]),
  ("slot", [["with"], ["neg"], ["quant"], ["at"], ["extends"], ["mod"]]),
  ("exempt", [["memory.m_record"], ["syntax.word"]]),
  ("compared", [["mem_r_ref"], ["mem_r_do_measure"], ["mem_r_do_express"], ["mem_r_do_externalize"], ["mem_r_do_design"],
    ["mem_r_do_after"]]),
  ("closer", [["memory.m_decision"], ["memory.m_measure"]]),
  ("function", [["r_written"], ["r_limit"], ["presume"], ["x_r_after"]]),
  ("one_to_one", [["x_r_before"], ["sig_class"], ["word_text"]]),
  ("antisymmetric", [["part"], ["r_kdep"], ["r_kpart"]]),
  ("asymmetric", [["after"], ["above"]]),
  ("must_sub", [["above", "r_ancestor"], ["r_candidate", "r_missing"], ["r_pair", "r_differ"], ["x_r_want", "x_r_holds"]]),
  ("must_sub1", [["r_closed_verb", "r_ternary"], ["exists", "int_r_named"]]),
  ("needs_end", [["depend"], ["involve"]]),
  ("closed_from", [["from", "to"], ["to", "from"], ["from", "new"]])]

def rowsT : List Fact := tables.flatMap fun k => k.2.map (Fact.mk k.1)

/-- One law for each schema. -/
def merged : List Law := [
  { name := "sub", body := [t "sub" [R, S], s R [x, y]], derive := [d S [x, y]] },
  { name := "converse", body := [t "conv" [R, S], s R [y, x]], derive := [d S [x, y]] },
  { name := "compose", body := [t "comp" [R, S, Q], s R [x, z], s S [z, y]], derive := [d Q [x, y]] },
  { name := "first", body := [t "first" [R, S], s R [x, y]], derive := [d S [x]] },
  { name := "second", body := [t "second" [R, S], s R [x, y]], derive := [d S [y]] },
  { name := "sub1", body := [t "sub1" [R, S], s R [x]], derive := [d S [x]] },
  { name := "reflexive", body := [t "reflexive" [R], s "exists" [x]], derive := [d R [x, x]] },
  { name := "reflexive_on", body := [t "reflexive_on" [R, S], s R [x, y]], derive := [d S [x, x]] },
  { name := "same_value", body := [t "same_value" [R, S], s R [x, z], s R [y, z]], derive := [d S [x, y]] },
  { name := "two_ended", body := [t "two_ended" [S], s "r_end_from" [x, y], s "r_end_to" [x, z]], derive := [d S [x]] },
  { name := "stated", body := [t "stated" [R, S], s "fact_verb" [z, R], s "fact_from" [z, x], s "fact_to" [z, y]],
    derive := [d S [x, y]] },
  { name := "stated_kind", body := [t "stated_kind" [R, S], s "of" [z, R], s "from" [z, x], s "to" [z, y]],
    derive := [d S [x, y]] },
  { name := "mod_forward", body := [t "mod_forward" [R, S, Q], s "mod" [x, y], s "of" [y, R], s "position" [y, S],
      s "with" [y, z], no "neg" [y, w]], derive := [d Q [x, z]] },
  { name := "mod_backward", body := [t "mod_backward" [R, S, Q], s "mod" [x, y], s "of" [y, R], s "position" [y, S],
      s "with" [y, z], no "neg" [y, w]], derive := [d Q [z, x]] },
  { name := "sum_fact", body := [t "term" [R], s "of" [x, "std.v_sum"], s R [x, y], s "new" [x, z]],
    derive := [d "r_kpart" [y, z], d "r_kdep" [z, y]] },
  { name := "defined_by_fact", body := [t "fact_place" [R], s "r_op_of" [x, y], s R [x, z]], derive := [d "r_defined" [z, y]] },
  { name := "defined_by_mod", body := [s "mod" [x, y], s "of" [y, z], s "with" [y, w], no "neg" [y, "true"]],
    derive := [d "r_defined" [x, z], d "r_defined" [w, z]] },
  { name := "inherit", body := [t "inherited" [R, S], s "extends" [x, z], s S [z, y], no R [x, w]], derive := [d S [x, y]] },
  { name := "kind_up_by_form", body := [t "end_at" [R, S], s "form" [x, z], s "position" [x, R], s S [z, y]],
    derive := [d "r_kind_up" [x, y]] },
  { name := "placed_by_mod", body := [t "end_at" [R, S], s "mod" [x, y], s "of" [y, z], s "position" [y, R],
      no "neg" [y, "true"], s S [z, w], s "r_placed" [w]], derive := [d "r_placed" [x]] },
  { name := "placed_by_mod_up", body := [t "end_at" [R, S], s "mod" [x, y], s "of" [y, z], s "position" [y, R],
      no "neg" [y, "true"], s "r_ancestor" [z, u], s S [u, w], s "r_placed" [w]], derive := [d "r_placed" [x]] },
  { name := "verb_part", body := [t "verb_part" [R, S, Q], s "part_of_verb" [x, y], s "part_from" [x, z],
      s "position" [z, R], s "part_to" [x, w], s "position" [w, S]], derive := [d Q [y]] },
  { name := "role", body := [t "role" [R, S, Q], s "of" [x, y], s "position" [x, R], no "r_end_new_kind" [y, z], s S [y]],
    derive := [d Q [x]] },
  { name := "role_new", body := [t "role_new" [R, S, Q], s "of" [x, y], s "position" [x, R], s "r_end_new_kind" [y, z],
      s S [y]], derive := [d Q [x]] },
  { name := "role_mod", body := [t "role_mod" [R, S], s "mod" [x, y], s "with" [y, z], no "neg" [y, "true"], s R [y]],
    derive := [d S [x, z]] },
  { name := "mod_lacks", body := [t "slot" [R], s "r_same_slot" [x, y], s R [y, z], no R [x, z]],
    derive := [d "r_mod_lacks" [x, y]] },
  { name := "exempt_self", body := [t "exempt" [R], s "exists" [x], .eq x R], derive := [d "int_r_exempt" [x]] },
  { name := "exempt_below", body := [t "exempt" [R], s "r_ancestor" [x, R]], derive := [d "int_r_exempt" [x]] },
  { name := "open_differ", body := [t "compared" [R], s "r_ind_kind" [x, "memory.m_open"], s "r_ind_kind" [y, "memory.m_open"],
      s R [x, z], no R [y, z]], derive := [d "mem_r_diff" [x, y], d "mem_r_diff" [y, x]] },
  { name := "closed_by", body := [t "closer" [R], s "r_ind_kind" [x, R], s "fact_verb" [z, "memory.v_close"],
      s "fact_from" [z, x], s "fact_to" [z, y]], derive := [d "mem_r_closed" [y]] },
  { name := "never", body := [s "refer" [x, y], .atLeast 8 (d "refer" [x, z])], derive := [d "n_r_never" [x]] },
  { name := "never_reach", body := [s "refer" [x, y], .atLeast 60 (d "n_r_reach" [x, z])], derive := [d "n_r_never" [x]] },
  { name := "function", body := [t "function" [R], s R [x, y], s R [x, z]], require := [.eq y z] },
  { name := "one_to_one", body := [t "one_to_one" [R], s R [x, z], s R [y, z]], require := [.eq x y] },
  { name := "antisymmetric", body := [t "antisymmetric" [R], s R [x, y], s R [y, x]], require := [.eq x y] },
  { name := "asymmetric", body := [t "asymmetric" [R], s R [x, y]], require := [no R [y, x]] },
  { name := "must_sub", body := [t "must_sub" [R, S], s R [x, y]], require := [s S [x, y]] },
  { name := "must_sub1", body := [t "must_sub1" [R, S], s R [x]], require := [s S [x]] },
  { name := "end_exists", body := [t "needs_end" [R], s "exists" [x], s R [x, y]], require := [s "exists" [y]] },
  { name := "verb_ref_with_verb", body := [t "opposite" [R, S, Q], s "mod" [x, y], s "of" [y, z], s "position" [y, R],
      s "with" [y, w], s Q [z, u], s "r_below" [u, "ontology.verb_ref"]], require := [s "r_two_ends" [w]] },
  { name := "mod_fits", body := [t "opposite" [R, S, Q], s "mod" [x, y], s "of" [y, z], s "position" [y, R],
      s "extends" [x, w], s S [z, u]], require := [s "r_overlap" [w, u]] },
  { name := "mod_with_fits", body := [t "opposite" [R, S, Q], s "mod" [x, y], s "of" [y, z], s "position" [y, R],
      s "with" [y, w], s Q [z, u], no "r_below" [u, "ontology.kind"]], require := [s "r_overlap" [w, u]] },
  { name := "narrow", body := [t "opposite" [R, S, Q], s R [x, y], s "extends" [x, z], s S [z, w], s Q [z, u]],
    require := [s "r_below" [y, w]] },
  { name := "closed_under", body := [t "closed_from" [R, S], s "r_op_of" [x, y], s R [x, w], s "r_in" [w, z],
      s "r_closed_op" [z, y], s S [x, u]], require := [s "r_in" [u, z]] }]

/-- Laws that stay as they are: each states a shape of its own. -/
def restNames : List String := ["parent_by_is", "acyclic", "kind_up_by_form_new_any", "below_any", "mod_new_no_with",
  "is_from_with_concept", "named_any", "mod_with_named", "own_by_axis", "adds", "concept_kind", "root_kind",
  "verb_inherit", "placed_by_form", "placed_by_parent", "placed_deduced", "monotone", "deny_below_same",
  "deny_above_same", "deny_below_with", "deny_below_all", "deny_above_with", "deny_above_all", "parents_unordered",
  "sees", "sibling", "lacks", "one_mod", "one_form", "specific_candidate", "same_slot", "entail_by_axis", "at_axis",
  "deep_end", "shallow_ends", "deep_end_ind", "shallow_ends_ind", "above_transitive", "has_by_depth", "entail_by_with",
  "specific_missing", "visible_self", "layered", "truth_two", "truth_only", "named_mod_use", "named_mod_share",
  "part_fact", "part_dir_part", "part_dir_whole", "world_rule", "def_by_extends", "def_by_with", "def_by_mod",
  "def_neg_with", "def_neg_mod", "def_back_step", "stratified_rule", "collection_level", "in_by_collect",
  "collected_kind", "closed_under_some", "closed_under_mod", "closed_under_mod_back", "closed_under_mod_some",
  "closed_has_op", "op_defined", "closed_op_by_mod", "x_post", "x_frame", "x_halt", "x_step", "n_nothing_never",
  "mem_reach_step", "mem_turn_refs_canon", "mem_decision_reaches_root", "mem_open_distinct", "hb_verified_pre",
  "hb_shared_guard", "ok_ext", "ok_syn", "int_named_by", "int_no_polysemy", "int_no_synonym", "int_total_ind"]

/-- The unrolled counters: `nm k (a, b)` says "`b` is the last of `k` targets of `a` in the order `n_r_lt`". -/
def cf (k : Nat) : String := "n_c_f" ++ toString k
def cr (k : Nat) : String := "n_c_r" ++ toString k
def ctrNames : List String := ["n_lt_direct", "n_lt_step"] ++
  (List.range 8).map (fun k => "n_f_c" ++ toString (k + 1)) ++ ["n_f_limit"] ++
  (List.range 60).map (fun k => "n_r_c" ++ toString (k + 1)) ++ ["n_r_limit"]

/-- The laws of `ls` named in `ns`, both in the same order; and the others. -/
def pick : List String → List Law → List Law
  | n :: ns, l :: ls => if l.name = n then l :: pick ns ls else pick (n :: ns) ls
  | _, _ => []
def omit_ : List String → List Law → List Law
  | n :: ns, l :: ls => if l.name = n then omit_ ns ls else l :: omit_ (n :: ns) ls
  | _, ls => ls

def dropped : List Law := pick ("self_same_exists" :: ctrNames) laws
def keep : List Law := omit_ ("self_same_exists" :: ctrNames) laws
def rest : List Law := pick restNames keep
def others : List Law := omit_ restNames keep

/-- Requirements that can only fail, written as the denial they are. -/
def denial (k : Check) : Check := match k.head with
  | .ne a b => if a = b then ⟨k.body, false_⟩ else k
  | .neg a => if .pos a ∈ k.body then ⟨k.body, false_⟩ else k
  | .pos a => if a.rel = "n_r_ok" then ⟨k.body, false_⟩ else k
  | _ => k

/-- The whole law set, with the verb as an argument. -/
def rules : List Rule := merged.flatMap Law.rules ++ (rest.flatMap Law.rules).map liftR
def checks : List Check := merged.flatMap Law.checks ++ (rest.flatMap Law.checks).map fun k => liftC (denial k)

#guard laws.length = 359 && ctrNames.length = 72 && others.length = 201
#guard merged.length = 44 && rest.length = 85 && tables.length = 35 && rowsT.length = 177
#guard ((rest.flatMap Law.checks).filter fun k => decide ((denial k).head = false_)).length = 6

/-! ## The copies -/

def copies : List Rule := merged.flatMap fun l => l.rules.flatMap (compileR rowsT)
def flat : List Rule := copies ++ rest.flatMap Law.rules
def lev (n : String) : Nat := if n = "n_r_never" then 1 else (Cscl.Laws.levels.lookup n).getD 0
def layers : List (List Rule) := (List.range 3).map fun k => flat.filter fun r => decide (lev r.head.rel = k)

def never8 : Rule := ⟨[.pos ⟨"refer", [x, y]⟩, .atLeast 8 ⟨"refer", [x, z]⟩], ⟨"n_r_never", [x]⟩⟩
def never60 : Rule := ⟨[.pos ⟨"refer", [x, y]⟩, .atLeast 60 ⟨"n_r_reach", [x, z]⟩], ⟨"n_r_never", [x]⟩⟩
def keepRules : List Rule := keep.flatMap Law.rules

theorem rowsT_noSaid : noSaid rowsT = true := by decide +kernel
theorem rules_bound : verbsBound rowsT rules [] = true := by decide +kernel
theorem checks_bound : verbsBound rowsT [] checks = true := by decide +kernel
/-- What is checked by computing on the laws. One statement, so that the copies are computed once. -/
theorem flat_facts : (∀ r ∈ flat, lev r.head.rel < 3) ∧ layered layers = true ∧ safe layers = true ∧
    (∀ r ∈ copies, (r = never8 ∨ r = never60) ∨ (keepRules.any fun q => alpha (clause q) (clause r)) = true) ∧
    (∀ l ∈ others, ∀ r ∈ l.rules, (copies.any fun q => alpha (clause q) (clause r)) = true) ∧
    never8 ∈ copies ∧ never60 ∈ copies := by decide +kernel
theorem flat_levels : ∀ r ∈ flat, lev r.head.rel < 3 := flat_facts.1
theorem layers_layered : layered layers = true := flat_facts.2.1
theorem layers_safe : safe layers = true := flat_facts.2.2.1
/-- Every copy of a schema is a law of the YAML, apart from the two counts. -/
theorem copies_old : ∀ r ∈ copies, (r = never8 ∨ r = never60) ∨
    (keepRules.any fun q => alpha (clause q) (clause r)) = true := flat_facts.2.2.2.1
/-- Every law of the YAML outside `rest` and the counters is a copy of a schema. -/
theorem old_copies : ∀ l ∈ others, ∀ r ∈ l.rules, (copies.any fun q => alpha (clause q) (clause r)) = true :=
  flat_facts.2.2.2.2.1
theorem never_copies : never8 ∈ copies ∧ never60 ∈ copies := flat_facts.2.2.2.2.2

/-! ## The counters: a chain of `n` in a strict total order is "at least `n` distinct" -/

section Count
variable {base lt : String → String → Prop} {C : Nat → String → String → Prop} {n : Nat}

theorem count_down (h1 : ∀ a b, C 1 a b → base a b)
    (hs : ∀ k a c, 1 ≤ k → k < n → C (k + 1) a c → ∃ b, C k a b ∧ lt b c ∧ base a c)
    (irr : ∀ a, ¬ lt a a) (tr : ∀ a b c, lt a b → lt b c → lt a c) :
    ∀ k a b, k + 1 ≤ n → C (k + 1) a b → ∃ D : List String, D.length = k + 1 ∧ D.Nodup ∧ (∀ d ∈ D, base a d) ∧
      ∀ d ∈ D, d = b ∨ lt d b := by
  intro k
  induction k with
  | zero => intro a b _ h; exact ⟨[b], rfl, by simp, by simpa using h1 a b h, by simp⟩
  | succ k ih =>
    intro a c hk h
    obtain ⟨b, hb, hlt, hbase⟩ := hs (k + 1) a c (by omega) (by omega) h
    obtain ⟨D, h2, h3, h4, h5⟩ := ih a b (by omega) hb
    have h6 : ∀ d ∈ D, lt d c := fun d hd => by
      rcases h5 d hd with rfl | h
      · exact hlt
      · exact tr _ _ _ h hlt
    refine ⟨c :: D, by simp [h2], List.nodup_cons.2 ⟨fun hc => irr c (h6 c hc), h3⟩, ?_, ?_⟩
    · intro d hd; rcases List.mem_cons.1 hd with rfl | hd
      · exact hbase
      · exact h4 d hd
    · intro d hd; rcases List.mem_cons.1 hd with rfl | hd
      · exact .inl rfl
      · exact .inr (h6 d hd)

theorem last_exists {a : String} (tot : ∀ x y, base a x → base a y → x ≠ y → lt x y ∨ lt y x)
    (tr : ∀ a b c, lt a b → lt b c → lt a c) : ∀ D : List String, D ≠ [] → (∀ d ∈ D, base a d) →
    ∃ m ∈ D, ∀ d ∈ D, d = m ∨ lt d m := by
  intro D
  induction D with
  | nil => intro h; exact absurd rfl h
  | cons e D ih =>
    intro _ hb
    by_cases hD : D = []
    · subst hD; exact ⟨e, by simp, by simp⟩
    · obtain ⟨m, hm, h⟩ := ih hD fun d hd => hb d (List.mem_cons_of_mem _ hd)
      by_cases he : e = m
      · subst he
        exact ⟨e, by simp, fun d hd => (List.mem_cons.1 hd).elim .inl (h d)⟩
      · rcases tot e m (hb e (by simp)) (hb m (by simp [hm])) he with h1 | h1
        · exact ⟨m, by simp [hm], fun d hd => (List.mem_cons.1 hd).elim (fun h2 => .inr (h2 ▸ h1)) (h d)⟩
        · refine ⟨e, by simp, fun d hd => (List.mem_cons.1 hd).elim .inl fun hd => .inr ?_⟩
          rcases h d hd with rfl | h2
          · exact h1
          · exact tr _ _ _ h2 h1

theorem count_up {a : String} (h1 : ∀ b, base a b → C 1 a b)
    (hs : ∀ k b c, 1 ≤ k → k < n → C k a b → lt b c → base a c → C (k + 1) a c)
    (tot : ∀ x y, base a x → base a y → x ≠ y → lt x y ∨ lt y x) (tr : ∀ a b c, lt a b → lt b c → lt a c) :
    ∀ k, k + 1 ≤ n → ∀ D : List String, D.length = k + 1 → D.Nodup → (∀ d ∈ D, base a d) → ∃ b ∈ D, C (k + 1) a b := by
  intro k
  induction k with
  | zero =>
    intro _ D hl _ hb
    match D, hl with
    | [d], _ => exact ⟨d, by simp, h1 d (hb d (by simp))⟩
  | succ k ih =>
    intro hk D hl hn hb
    obtain ⟨m, hm, h⟩ := last_exists tot tr D (by intro h; simp [h] at hl) hb
    obtain ⟨b, hbD, hC⟩ := ih (by omega) (D.erase m) (by rw [List.length_erase_of_mem hm]; omega)
      (hn.sublist List.erase_sublist) fun d hd => hb d (List.mem_of_mem_erase hd)
    obtain ⟨hne, hbD⟩ := (List.Nodup.mem_erase_iff hn).1 hbD
    exact ⟨m, hm, hs _ b m (by omega) (by omega) hC ((h b hbD).resolve_left hne) (hb m hm)⟩

end Count

/-- `a` comes before `b` by one or more steps of `S`. -/
inductive Before (S : String → String → Prop) : String → String → Prop where
  | one {a b} : S a b → Before S a b
  | more {a b c} : S a b → Before S b c → Before S a c

theorem Before.trans {S : String → String → Prop} {a b c : String} (h : Before S a b) (h' : Before S b c) :
    Before S a c := by
  induction h with
  | one h => exact .more h h'
  | more h _ ih => exact .more h (ih h')

def isCtr (n : String) : Bool := decide (n = "n_r_lt") || "n_c_".toList.isPrefixOf n.toList

/-- What the counters need from the given facts: `n_succ` orders all targets of `refer`, and nobody states
what only the laws should derive. -/
structure Ordered (E : Interp) : Prop where
  irrefl : ∀ a, ¬ Before (fun a b => E ⟨"n_succ", [a, b]⟩) a a
  total : ∀ a b x y, E ⟨"refer", [a, x]⟩ → E ⟨"refer", [b, y]⟩ → x ≠ y →
    Before (fun a b => E ⟨"n_succ", [a, b]⟩) x y ∨ Before (fun a b => E ⟨"n_succ", [a, b]⟩) y x
  fresh : ∀ f, E f → isCtr f.rel = false ∧ f.rel ≠ "n_r_reach"

/-- The checker's `n_succ` satisfies this: neighbours in a list without repetition that holds every target. -/
theorem ordered_of_list {E : Interp} (l : List String) (hl : l.Nodup)
    (hs : ∀ a b, E ⟨"n_succ", [a, b]⟩ ↔ ∃ i, l[i]? = some a ∧ l[i + 1]? = some b)
    (ht : ∀ a b, E ⟨"refer", [a, b]⟩ → b ∈ l) (hf : ∀ f, E f → isCtr f.rel = false ∧ f.rel ≠ "n_r_reach") :
    Ordered E := by
  have h1 : ∀ a b, Before (fun a b => E ⟨"n_succ", [a, b]⟩) a b → ∃ i j : Nat, i < j ∧ l[i]? = some a ∧ l[j]? = some b := by
    intro a b h
    induction h with
    | one h => obtain ⟨i, h1, h2⟩ := (hs ..).1 h; exact ⟨i, i + 1, by omega, h1, h2⟩
    | more h _ ih =>
      obtain ⟨i, h1, h2⟩ := (hs ..).1 h
      obtain ⟨i', j, h3, h4, h5⟩ := ih
      have : i + 1 = i' := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.1 h2).1 hl).1 (h2.trans h4.symm)
      exact ⟨i, j, by omega, h1, h5⟩
  have h2 : ∀ k i a b, l[i]? = some a → l[i + k + 1]? = some b → Before (fun a b => E ⟨"n_succ", [a, b]⟩) a b := by
    intro k
    induction k with
    | zero => intro i a b ha hb; exact .one ((hs ..).2 ⟨i, ha, hb⟩)
    | succ k ih =>
      intro i a b ha hb
      have hlt := (List.getElem?_eq_some_iff.1 hb).1
      have hc : l[i + 1]? = some (l[i + 1]'(by omega)) := List.getElem?_eq_getElem _
      exact .more ((hs ..).2 ⟨i, ha, hc⟩) (ih (i + 1) _ b hc (by rw [← hb]; congr 1; omega))
  refine ⟨fun a h => ?_, fun a b x y hx hy hne => ?_, hf⟩
  · obtain ⟨i, j, hij, hi, hj⟩ := h1 a a h
    have := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.1 hi).1 hl).1 (hi.trans hj.symm)
    omega
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (ht a x hx)
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (ht b y hy)
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact .inl (h2 (j - i - 1) i x y hi (by rw [← hj]; congr 1; omega))
    · subst h; rw [hi] at hj; cases hj; exact absurd rfl hne
    · exact .inr (h2 (i - j - 1) j y x hj (by rw [← hi]; congr 1; omega))

/-! ### The unrolled rules -/

abbrev st (r : String) (a b : String) : Fact := ⟨r, [a, b]⟩
abbrev at2 (r : String) (a b : Term) : Atom := ⟨r, [a, b]⟩
def r1 (nm : Nat → String) (b : String) : Rule := ⟨[.pos (at2 b x y)], at2 (nm 1) x y⟩
def rs (nm : Nat → String) (b : String) (k : Nat) : Rule :=
  ⟨[.pos (at2 (nm k) x y), .pos (at2 "n_r_lt" y z), .pos (at2 b x z)], at2 (nm (k + 1)) x z⟩
def rl (nm : Nat → String) (n : Nat) : Rule := ⟨[.pos (at2 (nm n) x y)], ⟨"n_r_never", [x]⟩⟩
def lt1 : Rule := ⟨[.pos (at2 "n_succ" x y)], at2 "n_r_lt" x y⟩
def lt2 : Rule := ⟨[.pos (at2 "n_succ" x y), .pos (at2 "n_r_lt" y z)], at2 "n_r_lt" x z⟩
def re1 : Rule := ⟨[.pos (at2 "refer" x y)], at2 "n_r_reach" x y⟩
def re2 : Rule := ⟨[.pos (at2 "refer" x y), .pos (at2 "n_r_reach" y z)], at2 "n_r_reach" x z⟩
def ctrRules : List Rule := [lt1, lt2] ++ (r1 cf "refer" :: (List.range 7).map (fun k => rs cf "refer" (k + 1))) ++
  [rl cf 8] ++ (r1 cr "n_r_reach" :: (List.range 59).map (fun k => rs cr "n_r_reach" (k + 1))) ++ [rl cr 60]

def litRel : Lit → Option String
  | .pos a | .neg a | .atLeast _ a => some a.rel
  | _ => none
/-- Every relation read is outside the counters. -/
def clear (ls : List Lit) : Bool := ls.all fun l => (litRel l).all fun n => !isCtr n

theorem unsafe_names : Cscl.Laws.unsafeLaws = ["self_same_exists"] := by decide +kernel
theorem dropped_names : dropped.map (·.name) = "self_same_exists" :: ctrNames := by decide +kernel
theorem keep_names : ∀ l ∈ keep, l.name ≠ "self_same_exists" := by decide +kernel
theorem ctr_names : "self_same_exists" ∉ ctrNames := by decide +kernel
theorem dropped_rules : dropped.tail.flatMap Law.rules = ctrRules ∧ dropped.tail.flatMap Law.checks = [] := by
  decide +kernel
theorem keep_clear : ∀ r ∈ keepRules, clear (.pos r.head :: r.body) = true := by decide +kernel
theorem given : ∀ r ∈ keepRules ++ ctrRules, r.head.rel ∉ ["n_succ", "refer", "n_r_ok"] := by decide +kernel
theorem reach_rules : ∀ r ∈ keepRules, r.head.rel = "n_r_reach" → r = re1 ∨ r = re2 := by decide +kernel
theorem reach_mem : re1 ∈ keepRules ∧ re2 ∈ keepRules := by decide +kernel
theorem ctr_heads : ∀ r ∈ ctrRules, isCtr r.head.rel = true ∨ r = rl cf 8 ∨ r = rl cr 60 := by decide +kernel
theorem ctr_noreach : ∀ r ∈ ctrRules, r.head.rel ≠ "n_r_reach" := by decide +kernel
theorem old_levels : ∀ r ∈ keepRules ++ ctrRules, (Cscl.Laws.levels.lookup r.head.rel).getD 0 < 3 := by decide +kernel
theorem lt_rules : ∀ r ∈ ctrRules, r.head.rel = "n_r_lt" → r = lt1 ∨ r = lt2 := by decide +kernel
theorem cf_rules : ∀ k, k < 8 → ∀ r ∈ ctrRules, r.head.rel = cf (k + 1) →
    r = if k = 0 then r1 cf "refer" else rs cf "refer" k := by decide +kernel
theorem cr_rules : ∀ k, k < 60 → ∀ r ∈ ctrRules, r.head.rel = cr (k + 1) →
    r = if k = 0 then r1 cr "n_r_reach" else rs cr "n_r_reach" k := by decide +kernel

theorem isCtr_cf (k : Nat) : isCtr (cf k) = true := by simp [isCtr, cf, String.toList_append]
theorem isCtr_cr (k : Nat) : isCtr (cr k) = true := by simp [isCtr, cr, String.toList_append]

/-! ### The YAML's rules, sorted into kept ones and counters -/

theorem mem_split (ns : List String) (ls : List Law) (l : Law) : l ∈ ls ↔ l ∈ pick ns ls ∨ l ∈ omit_ ns ls := by
  induction ls generalizing ns with
  | nil => cases ns <;> simp [pick, omit_]
  | cons a ls ih =>
    cases ns with
    | nil => simp [pick, omit_]
    | cons n ns =>
      simp only [pick, omit_]
      split
      · rw [List.mem_cons, List.mem_cons, ih ns, or_assoc]
      · rw [List.mem_cons, List.mem_cons, ih (n :: ns)]
        constructor
        · rintro (h | h | h)
          · exact .inr (.inl h)
          · exact .inl h
          · exact .inr (.inr h)
        · rintro (h | h | h)
          · exact .inr (.inl h)
          · exact .inl h
          · exact .inr (.inr h)

theorem mem_safe {l : Law} : l ∈ safeLaws ↔ l ∈ dropped.tail ∨ l ∈ keep := by
  have hs : l ∈ safeLaws ↔ l ∈ laws ∧ l.name ≠ "self_same_exists" := by
    simp only [safeLaws, List.mem_filter, unsafe_names, List.mem_singleton, decide_eq_true_eq]
  have hn := dropped_names
  rw [hs, mem_split ("self_same_exists" :: ctrNames)]
  show (l ∈ dropped ∨ l ∈ keep) ∧ _ ↔ _
  cases hd : dropped with
  | nil => rw [hd] at hn; simp at hn
  | cons a as =>
    rw [hd] at hn
    simp only [List.map_cons, List.cons.injEq] at hn
    simp only [List.tail_cons, List.mem_cons]
    constructor
    · rintro ⟨(rfl | h) | h, h'⟩
      · exact absurd hn.1 h'
      · exact .inl h
      · exact .inr h
    · rintro (h | h)
      · exact ⟨.inl (.inr h), fun he => ctr_names (by rw [← he, ← hn.2]; exact List.mem_map.2 ⟨l, h, rfl⟩)⟩
      · exact ⟨.inr h, keep_names l h⟩

def oldRules : List Rule := keepRules ++ ctrRules
/-- The requirements of the YAML. -/
def oldChecks : List Check := safeLaws.flatMap Law.checks

theorem mem_flatten_old {r : Rule} : r ∈ (Cscl.Laws.layersOf safeLaws).flatten ↔ r ∈ oldRules := by
  have h1 : r ∈ safeLaws.flatMap Law.rules ↔ r ∈ oldRules := by
    simp only [oldRules, keepRules, ← dropped_rules.1, List.mem_append, List.mem_flatMap, mem_safe]
    constructor
    · rintro ⟨l, h | h, hr⟩
      · exact .inr ⟨l, h, hr⟩
      · exact .inl ⟨l, h, hr⟩
    · rintro (⟨l, h, hr⟩ | ⟨l, h, hr⟩)
      · exact ⟨l, .inr h, hr⟩
      · exact ⟨l, .inl h, hr⟩
  rw [← h1]
  simp only [Cscl.Laws.layersOf, List.mem_flatten, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨k, _, rfl⟩, h⟩; exact (List.mem_filter.1 h).1
  · intro h
    exact ⟨_, ⟨_, old_levels r (h1.1 h), rfl⟩, List.mem_filter.2 ⟨h, by simp⟩⟩

theorem derives_congr {P Q : List Rule} (h : ∀ r, r ∈ P ↔ r ∈ Q) {E N : Interp} (f : Fact) :
    Derives P E N f ↔ Derives Q E N f :=
  ⟨derives_mono_rules fun r hr => (h r).1 hr, derives_mono_rules fun r hr => (h r).2 hr⟩

theorem only_pos {M : Interp} {a : Atom} {σ : Sub} (h : M (a.inst σ)) : ∀ q, Lit.pos q ∈ [Lit.pos a] → M (q.inst σ) := by
  simpa using h

section Counters
variable {E M : Interp} (hM : Stable oldRules E M) (hE : Ordered E)

/-- An assignment of the first three variables. -/
def sub3 (a b c : String) : Sub := fun n => if n = 1 then a else if n = 2 then b else c

include hM in
theorem given_iff {f : Fact} (hf : f.rel ∈ ["n_succ", "refer", "n_r_ok"]) : M f ↔ E f := by
  rw [hM f]
  refine derives_frame fun h => ?_
  obtain ⟨r, hr, he⟩ := List.mem_map.1 h
  exact given r hr (by rw [he]; exact hf)

include hM in
theorem use {r : Rule} (hr : r ∈ oldRules) (σ : Sub) (hp : ∀ a, Lit.pos a ∈ r.body → M (a.inst σ))
    (hs : ∀ l ∈ r.body, l.Static M (bvars r.body) σ) : M (r.head.inst σ) :=
  (hM _).2 (.step hr σ (fun a ha => (hM _).1 (hp a ha)) hs)

theorem mem_ctr {r : Rule} (h : r ∈ ctrRules) : r ∈ oldRules := List.mem_append.2 (.inr h)
theorem mem_kept {r : Rule} (h : r ∈ keepRules) : r ∈ oldRules := List.mem_append.2 (.inl h)

abbrev Bef (E : Interp) := Before fun a b => E ⟨"n_succ", [a, b]⟩

include hM hE in
theorem lt_iff (a b : String) : M (st "n_r_lt" a b) ↔ Bef E a b := by
  constructor
  · intro h
    have : ∀ f, Derives oldRules E M f → f.rel = "n_r_lt" → ∃ a b, f = st "n_r_lt" a b ∧ Bef E a b := by
      intro f hf
      induction hf with
      | base he => intro hr; have := (hE.fresh _ he).1; rw [hr] at this; exact absurd this (by decide)
      | @step r hr σ hp _ ih =>
        intro hrel
        have hr : r ∈ ctrRules := by
          rcases List.mem_append.1 hr with hr | hr
          · have := (List.all_eq_true.1 (keep_clear r hr)) _ (List.mem_cons_self ..)
            simp only [litRel, Option.all_some, Bool.not_eq_true'] at this
            rw [show r.head.rel = "n_r_lt" from hrel] at this; exact absurd this (by decide)
          · exact hr
        have hg : ∀ a b, Derives oldRules E M (st "n_succ" a b) → E (st "n_succ" a b) := fun a b h =>
          (given_iff hM (by simp)).1 ((hM _).2 h)
        rcases lt_rules r hr hrel with rfl | rfl
        · exact ⟨_, _, rfl, .one (hg _ _ (hp (at2 "n_succ" x y) (by simp [lt1])))⟩
        · obtain ⟨a, b, h1, h2⟩ := ih (at2 "n_r_lt" y z) (by simp [lt2]) rfl
          simp only [Atom.inst, List.map_cons, List.map_nil, Fact.mk.injEq, List.cons.injEq, and_true, true_and] at h1
          refine ⟨_, _, rfl, .more (hg _ _ (hp (at2 "n_succ" x y) (by simp [lt2]))) ?_⟩
          rw [h1.1, h1.2]; exact h2
    obtain ⟨a', b', h1, h2⟩ := this _ ((hM _).1 h) rfl
    cases h1; exact h2
  · intro h
    induction h with
    | @one a b h =>
      exact use hM (r := lt1) (mem_ctr (by simp [ctrRules])) (sub3 a b b)
        (only_pos (show M (st "n_succ" a b) from (given_iff hM (by simp)).2 h)) (by simp [lt1, Lit.Static])
    | @more a b c h _ ih =>
      refine use hM (r := lt2) (mem_ctr (by simp [ctrRules])) (sub3 a b c) ?_ (by simp [lt2, Lit.Static])
      simp only [lt2, List.mem_cons, Lit.pos.injEq, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl)
      · exact (given_iff hM (by simp [Atom.inst])).2 h
      · exact ih

include hM hE in
/-- Both ends of `n_r_reach` are ends of `refer`. -/
theorem reach_ends {a b : String} (h : M (st "n_r_reach" a b)) :
    (∃ c, E (st "refer" c b)) ∧ ∃ c, E (st "refer" a c) := by
  have : ∀ f, Derives oldRules E M f → f.rel = "n_r_reach" → ∃ a b, f = st "n_r_reach" a b ∧
      (∃ c, E (st "refer" c b)) ∧ ∃ c, E (st "refer" a c) := by
    intro f hf
    induction hf with
    | base he => intro hr; exact absurd hr (hE.fresh _ he).2
    | @step r hr σ hp _ ih =>
      intro hrel
      have hr : r ∈ keepRules := (List.mem_append.1 hr).resolve_right fun hr => ctr_noreach r hr hrel
      have hg : ∀ a b, Derives oldRules E M (st "refer" a b) → E (st "refer" a b) := fun a b h =>
        (given_iff hM (by simp)).1 ((hM _).2 h)
      rcases reach_rules r hr hrel with rfl | rfl
      · have := hg _ _ (hp (at2 "refer" x y) (by simp [re1]))
        exact ⟨_, _, rfl, ⟨_, this⟩, ⟨_, this⟩⟩
      · obtain ⟨a, b, h1, h2, _⟩ := ih (at2 "n_r_reach" y z) (by simp [re2]) rfl
        simp only [Atom.inst, List.map_cons, List.map_nil, Fact.mk.injEq, List.cons.injEq, and_true, true_and] at h1
        refine ⟨_, _, rfl, ?_, ⟨_, hg _ _ (hp (at2 "refer" x y) (by simp [re2]))⟩⟩
        rw [h1.2]; exact h2
  obtain ⟨a', b', h1, h2⟩ := this _ ((hM _).1 h) rfl
  cases h1; exact h2

include hM hE in
/-- The chain of unrolled rules reaches `n` exactly when there are `n` distinct targets. -/
theorem chain_iff {nm : Nat → String} {b : String} {m : Nat} (hnm : ∀ k, isCtr (nm k) = true)
    (h1 : r1 nm b ∈ ctrRules) (hs : ∀ k, k < m → rs nm b (k + 1) ∈ ctrRules)
    (hr : ∀ k, k < m + 1 → ∀ r ∈ ctrRules, r.head.rel = nm (k + 1) → r = if k = 0 then r1 nm b else rs nm b k)
    (ht : ∀ a d, M (st b a d) → ∃ c, E (st "refer" c d)) (a : String) :
    (∃ d, M (st (nm (m + 1)) a d)) ↔ ∃ D : List String, D.length = m + 1 ∧ D.Nodup ∧ ∀ d ∈ D, M (st b a d) := by
  have inv : ∀ k, k < m + 1 → ∀ a d, M (st (nm (k + 1)) a d) →
      ∃ σ : Sub, ∃ r, r = (if k = 0 then r1 nm b else rs nm b k) ∧ r.head.inst σ = st (nm (k + 1)) a d ∧
        ∀ q, Lit.pos q ∈ r.body → M (q.inst σ) := by
    intro k hk a d h
    have := (hM _).1 h
    generalize hf : st (nm (k + 1)) a d = f at this
    cases this with
    | base he => have := (hE.fresh _ he).1; rw [← hf, hnm] at this; cases this
    | @step r hr' σ hp _ =>
      have hrel : r.head.rel = nm (k + 1) := (congrArg Fact.rel hf).symm
      refine ⟨σ, r, hr k hk r ?_ hrel, rfl, fun q hq => (hM _).2 (hp q hq)⟩
      refine (List.mem_append.1 hr').resolve_left fun h => ?_
      have := (List.all_eq_true.1 (keep_clear r h)) _ (List.mem_cons_self ..)
      simp only [litRel, Option.all_some, Bool.not_eq_true', hrel, hnm] at this
      cases this
  have tr : ∀ a b c, M (st "n_r_lt" a b) → M (st "n_r_lt" b c) → M (st "n_r_lt" a c) := by
    simp only [lt_iff hM hE]; exact fun a b c => Before.trans
  constructor
  · rintro ⟨d, h⟩
    suffices h : ∃ D : List String, D.length = m + 1 ∧ D.Nodup ∧ (∀ d ∈ D, M (st b a d)) ∧
        ∀ e ∈ D, e = d ∨ M (st "n_r_lt" e d) from let ⟨D, h2, h3, h4, _⟩ := h; ⟨D, h2, h3, h4⟩
    refine count_down (base := fun a d => M (st b a d)) (lt := fun a d => M (st "n_r_lt" a d))
      (C := fun k a d => M (st (nm k) a d)) (n := m + 1) ?_ ?_ ?_ tr m a d (Nat.le_refl _) h
    · intro a d h
      obtain ⟨σ, r, rfl, hh, hp⟩ := inv 0 (by omega) a d h
      have := hp (at2 b x y) (by simp [r1])
      simp only [ite_true, r1, Atom.inst, List.map_cons, List.map_nil, Fact.mk.injEq, List.cons.injEq, and_true, true_and] at hh this
      rwa [hh.1, hh.2] at this
    · intro k a d hk1 hk h
      obtain ⟨σ, r, rfl, hh, hp⟩ := inv k (by omega) a d h
      have hk0 : ¬ k = 0 := by omega
      simp only [hk0, ite_false] at hh hp
      have p1 := hp (at2 (nm k) x y) (by simp [rs])
      have p2 := hp (at2 "n_r_lt" y z) (by simp [rs])
      have p3 := hp (at2 b x z) (by simp [rs])
      simp only [rs, Atom.inst, List.map_cons, List.map_nil, Fact.mk.injEq, List.cons.injEq, and_true, true_and] at hh p1 p2 p3
      rw [hh.1] at p1 p3; rw [hh.2] at p2 p3
      exact ⟨_, p1, p2, p3⟩
    · intro a h; exact hE.irrefl a ((lt_iff hM hE a a).1 h)
  · rintro ⟨D, h2, h3, h4⟩
    suffices h : ∃ d ∈ D, M (st (nm (m + 1)) a d) from let ⟨d, _, h⟩ := h; ⟨d, h⟩
    refine count_up (a := a) (base := fun a d => M (st b a d)) (lt := fun a d => M (st "n_r_lt" a d))
      (C := fun k a d => M (st (nm k) a d)) (n := m + 1) ?_ ?_ ?_ tr m (Nat.le_refl _) D h2 h3 h4
    · intro d h
      exact use hM (mem_ctr h1) (sub3 a d d) (only_pos h) (by simp [r1, Lit.Static])
    · intro k d e hk1 hk p1 p2 p3
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      refine use hM (mem_ctr (hs j (by omega))) (sub3 a d e) ?_ (by simp [rs, Lit.Static])
      simp only [rs, List.mem_cons, Lit.pos.injEq, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl | rfl)
      · exact p1
      · exact p2
      · exact p3
    · intro d e hd he hne
      obtain ⟨c, hc⟩ := ht _ _ hd
      obtain ⟨c', hc'⟩ := ht _ _ he
      simp only [lt_iff hM hE]
      exact hE.total _ _ _ _ hc hc' hne

/-- The count of the law language, read on names. -/
theorem atLeast_names {N : Interp} {b : String} {n : Nat} {σ : Sub} :
    (Lit.atLeast n (at2 b x z)).Static N [1, 2] σ ↔
      ∃ D : List String, D.length = n ∧ D.Nodup ∧ ∀ d ∈ D, N (st b (σ 1) d) := by
  simp only [Lit.Static]
  constructor
  · rintro ⟨D, h1, h2, h3⟩
    have : ∃ D0 : List String, D = D0.map (st b (σ 1)) := by
      clear h1 h2
      induction D with
      | nil => exact ⟨[], rfl⟩
      | cons f D ih =>
        obtain ⟨D0, rfl⟩ := ih fun f hf => h3 f (List.mem_cons_of_mem _ hf)
        obtain ⟨_, τ, h, rfl⟩ := h3 f (List.mem_cons_self ..)
        exact ⟨τ 3 :: D0, by simp [Atom.inst, Term.inst, h 1 (by simp)]⟩
    obtain ⟨D0, rfl⟩ := this
    exact ⟨D0, by simpa using h1, (List.pairwise_map.1 h2).imp fun h he => h (by rw [he]),
      fun d hd => (h3 _ (List.mem_map.2 ⟨d, hd, rfl⟩)).1⟩
  · rintro ⟨D, h1, h2, h3⟩
    refine ⟨D.map (st b (σ 1)), by simpa using h1,
      List.pairwise_map.2 (h2.imp fun h he => h (by simpa using he)), fun f hf => ?_⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hf
    refine ⟨h3 d hd, fun n => if n = 3 then d else σ n, ?_, rfl⟩
    intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl <;> rfl

theorem clear8 : isCtr "refer" = false := by decide
theorem clear60 : isCtr "n_r_reach" = false := by decide
theorem clear_never : isCtr "n_r_never" = false := by decide

/-- `M` without the counters. -/
def core (M : Interp) : Interp := fun f => M f ∧ isCtr f.rel = false

theorem core_static {ls : List Lit} (h : clear ls = true) {l : Lit} (hl : l ∈ ls) {M : Interp} {B : List Nat} {σ : Sub} :
    l.Static (core M) B σ ↔ l.Static M B σ := by
  refine static_congr fun n hn f hf => ⟨And.left, fun h' => ⟨h', ?_⟩⟩
  have := List.all_eq_true.1 h l hl
  cases l <;> simp_all [Lit.staticRel, litRel]

theorem clear_pos {ls : List Lit} (h : clear ls = true) {a : Atom} (ha : Lit.pos a ∈ ls) : isCtr a.rel = false := by
  simpa [litRel] using List.all_eq_true.1 h _ ha

include hM hE in
theorem never_iff (a : String) : (∃ d, M (st (cf 8) a d)) ∨ (∃ d, M (st (cr 60) a d)) ↔
    (∃ D : List String, D.length = 8 ∧ D.Nodup ∧ ∀ d ∈ D, M (st "refer" a d)) ∨
    (∃ D : List String, D.length = 60 ∧ D.Nodup ∧ ∀ d ∈ D, M (st "n_r_reach" a d)) := by
  refine or_congr ?_ ?_
  · refine chain_iff hM hE (m := 7) isCtr_cf ?_ ?_ cf_rules
      (fun a d h => ⟨a, (given_iff hM (by simp)).1 h⟩) a
    · simp [ctrRules]
    · intro k hk
      exact List.mem_append.2 (.inl (List.mem_append.2 (.inl (List.mem_append.2 (.inl (List.mem_append.2
        (.inr (List.mem_cons_of_mem _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)))))))))
  · refine chain_iff hM hE (m := 59) isCtr_cr ?_ ?_ cr_rules (fun a d h => (reach_ends hM hE h).1) a
    · exact List.mem_append.2 (.inl (List.mem_append.2 (.inr (List.mem_cons_self ..))))
    · intro k hk
      exact List.mem_append.2 (.inl (List.mem_append.2
        (.inr (List.mem_cons_of_mem _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)))))

include hM hE in
/-- Two counting rules in place of the 72 unrolled ones leave every other relation as it was. -/
theorem core_stable : Stable (keepRules ++ [never8, never60]) E (core M) := by
  intro f
  have rl8 : rl cf 8 ∈ ctrRules := by simp [ctrRules]
  have rl60 : rl cr 60 ∈ ctrRules := by simp [ctrRules]
  constructor
  · rintro ⟨h0, hc⟩
    have h := (hM f).1 h0
    clear h0
    induction h with
    | base he => exact .base he
    | @step r hr σ hp hs ih =>
      rcases List.mem_append.1 hr with hr | hr
      · have hk := keep_clear r hr
        have hk' : clear r.body = true := List.all_eq_true.2 fun l hl =>
          List.all_eq_true.1 hk l (List.mem_cons_of_mem _ hl)
        exact .step (List.mem_append.2 (.inl hr)) σ (fun a ha => ih a ha (clear_pos hk' ha))
          fun l hl => (core_static hk' hl).2 (hs l hl)
      · have hn : ((∃ d, M (st (cf 8) (σ 1) d)) ∨ ∃ d, M (st (cr 60) (σ 1) d)) ∧ r.head.inst σ = ⟨"n_r_never", [σ 1]⟩ := by
          rcases ctr_heads r hr with h | rfl | rfl
          · rw [show (r.head.inst σ).rel = r.head.rel from rfl, h] at hc; cases hc
          · exact ⟨.inl ⟨_, (hM _).2 (hp (at2 (cf 8) x y) (by simp [rl]))⟩, rfl⟩
          · exact ⟨.inr ⟨_, (hM _).2 (hp (at2 (cr 60) x y) (by simp [rl]))⟩, rfl⟩
        rw [hn.2]
        rcases (never_iff hM hE _).1 hn.1 with ⟨D, h1, h2, h3⟩ | ⟨D, h1, h2, h3⟩
        · obtain ⟨d, hd⟩ : ∃ d, d ∈ D := List.exists_mem_of_length_pos (by omega)
          refine .step (r := never8) (by simp) (sub3 (σ 1) d d) ?_ ?_
          · simp only [never8, List.mem_cons, Lit.pos.injEq, reduceCtorEq, List.not_mem_nil, or_false]
            rintro _ rfl
            exact .base ((given_iff hM (by simp [Atom.inst])).1 (h3 d hd))
          · simp only [never8, List.mem_cons, List.not_mem_nil, or_false]
            rintro _ (rfl | rfl)
            · trivial
            · exact atLeast_names.2 ⟨D, h1, h2, fun d hd => ⟨h3 d hd, clear8⟩⟩
        · obtain ⟨d, hd⟩ : ∃ d, d ∈ D := List.exists_mem_of_length_pos (by omega)
          obtain ⟨c, hc⟩ := (reach_ends hM hE (h3 d hd)).2
          refine .step (r := never60) (by simp) (sub3 (σ 1) c c) ?_ ?_
          · simp only [never60, List.mem_cons, Lit.pos.injEq, reduceCtorEq, List.not_mem_nil, or_false]
            rintro _ rfl
            exact .base hc
          · simp only [never60, List.mem_cons, List.not_mem_nil, or_false]
            rintro _ (rfl | rfl)
            · trivial
            · exact atLeast_names.2 ⟨D, h1, h2, fun d hd => ⟨h3 d hd, clear60⟩⟩
  · refine derives_least ⟨fun g hg => ⟨(hM g).2 (.base hg), (hE.fresh g hg).1⟩, fun r hr σ hb => ?_⟩ f
    have fin : ∀ a, ((∃ d, M (st (cf 8) a d)) ∨ ∃ d, M (st (cr 60) a d)) → core M ⟨"n_r_never", [a]⟩ := by
      rintro a (⟨d, h⟩ | ⟨d, h⟩)
      · exact ⟨use hM (mem_ctr rl8) (sub3 a d d) (only_pos h) (by simp [rl, Lit.Static]), clear_never⟩
      · exact ⟨use hM (mem_ctr rl60) (sub3 a d d) (only_pos h) (by simp [rl, Lit.Static]), clear_never⟩
    rcases List.mem_append.1 hr with hr | hr
    · have hk := keep_clear r hr
      have hk' : clear r.body = true := List.all_eq_true.2 fun l hl =>
        List.all_eq_true.1 hk l (List.mem_cons_of_mem _ hl)
      exact ⟨use hM (mem_kept hr) σ (fun a ha => (hb.1 a ha).1) fun l hl => (core_static hk' hl).1 (hb.2 l hl),
        clear_pos hk (List.mem_cons_self ..)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      refine hr.elim (fun h => ?_) fun h => ?_
      · subst h
        obtain ⟨D, h1, h2, h3⟩ := atLeast_names.1 (hb.2 (.atLeast 8 (at2 "refer" x z)) (by simp [never8]))
        exact fin _ ((never_iff hM hE _).2 (.inl ⟨D, h1, h2, fun d hd => (h3 d hd).1⟩))
      · subst h
        obtain ⟨D, h1, h2, h3⟩ := atLeast_names.1 (hb.2 (.atLeast 60 (at2 "n_r_reach" x z)) (by simp [never60]))
        exact fin _ ((never_iff hM hE _).2 (.inr ⟨D, h1, h2, fun d hd => (h3 d hd).1⟩))

end Counters

/-! ## The result: the merged laws say what the 359 laws say -/

/-! ## The result: the merged laws say what the 359 laws say -/

theorem compiled : rules.flatMap (compileR rowsT) = flat := by
  simp only [rules, flat, copies, List.flatMap_append, List.flatMap_assoc, List.flatMap_map, compileR_lift]
  congr 1

theorem mem_layers {r : Rule} : r ∈ layers.flatten ↔ r ∈ rules.flatMap (compileR rowsT) := by
  rw [compiled]
  simp only [layers, List.mem_flatten, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨k, _, rfl⟩, h⟩; exact (List.mem_filter.1 h).1
  · intro h; exact ⟨_, ⟨_, flat_levels r h, rfl⟩, List.mem_filter.2 ⟨h, by simp⟩⟩

theorem flat_kept (E N : Interp) (f : Fact) :
    Derives (keepRules ++ [never8, never60]) E N f ↔ Derives flat E N f := by
  constructor
  · refine derives_alpha (fun r hr => ?_) f
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨l, hl, hr⟩ := List.mem_flatMap.1 hr
      rcases (mem_split restNames keep l).1 hl with hl | hl
      · exact .inl (List.mem_append.2 (.inr (List.mem_flatMap.2 ⟨l, hl, hr⟩)))
      · obtain ⟨q, hq, h⟩ := List.any_eq_true.1 (old_copies l hl r hr)
        exact .inr ⟨q, List.mem_append.2 (.inl hq), h⟩
    · refine .inl (List.mem_append.2 (.inl ?_))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h <;> rw [h]
      · exact never_copies.1
      · exact never_copies.2
  · refine derives_alpha (fun r hr => ?_) f
    rcases List.mem_append.1 hr with hr | hr
    · rcases copies_old r hr with (h | h) | h
      · exact .inl (by simp [h])
      · exact .inl (by simp [h])
      · obtain ⟨q, hq, h⟩ := List.any_eq_true.1 h
        exact .inr ⟨q, List.mem_append.2 (.inl hq), h⟩
    · obtain ⟨l, hl, hr⟩ := List.mem_flatMap.1 hr
      exact .inl (List.mem_append.2 (.inl (List.mem_flatMap.2 ⟨l, (mem_split restNames keep l).2 (.inl hl), hr⟩)))

/-- The meaning of the 358 laws in the facts `E`. -/
def oldWorld (E : Interp) : Interp := Model (Cscl.Laws.layersOf safeLaws) E
/-- The meaning of the merged laws in the same facts, each with its verb as an argument. -/
def world (E : Interp) : Interp := liftI rowsT (Model layers E)

/-- The merged laws have exactly one stable meaning: `world`. -/
theorem world_iff (E W : Interp) : Stable rules (liftI rowsT E) W ↔ W = world E := by
  rw [stable_schema rowsT_noSaid rules_bound]
  have h1 : ∀ M, Stable (rules.flatMap (compileR rowsT)) E M ↔ Stable layers.flatten E M := fun M =>
    forall_congr' fun f => by rw [derives_congr fun r => mem_layers (r := r)]
  constructor
  · rintro ⟨M, h, rfl⟩
    rw [world, funext fun f => propext (stable_unique layers layers_layered ((h1 M).1 h) f)]
  · intro h
    exact ⟨_, (h1 _).2 (model_stable layers_layered E), h⟩

/-- The evaluator of `Law.lean`, run on the copies, computes that meaning. -/
theorem world_eval (L : List Fact) (f : Fact) : f ∈ eval layers L ↔ world (· ∈ L) (liftF f) := by
  rw [eval_iff _ L layers_safe, world, liftI_lift rowsT_noSaid]

theorem core_old {E : Interp} (hE : Ordered E) (f : Fact) : core (oldWorld E) f ↔ Model layers E f := by
  have hM : Stable oldRules E (oldWorld E) := fun f => by
    rw [← derives_congr fun r => mem_flatten_old (r := r)]
    exact model_stable Cscl.Laws.laws_layered E f
  refine stable_unique layers layers_layered (fun f => ?_) f
  rw [core_stable hM hE f, flat_kept, derives_congr fun r => mem_layers (r := r), compiled]

/-- The same derived relations: every statement outside the counters' own holds for both or for neither. -/
theorem same_relations {E : Interp} (hE : Ordered E) {f : Fact} (hf : isCtr f.rel = false) :
    world E (liftF f) ↔ oldWorld E f := by
  rw [world, liftI_lift rowsT_noSaid, ← core_old hE]
  exact ⟨And.left, fun h => ⟨h, hf⟩⟩

/-- The same, between the two evaluations. -/
theorem same_eval {L : List Fact} (hL : Ordered (· ∈ L)) {f : Fact} (hf : isCtr f.rel = false) :
    f ∈ eval layers L ↔ f ∈ eval (Cscl.Laws.layersOf safeLaws) L := by
  rw [world_eval, same_relations hL hf, oldWorld, Cscl.Laws.laws_eval]

/-! ### Requirements -/

/-- `k` is a copy of the merged requirement `q`: up to names of variables and the writing of a denial. -/
def copyOf (q k : Check) : Bool := (compileC rowsT q).any fun x => alpha (denial k) x && alpha x (denial k)

theorem checks_clear : ∀ k ∈ keep.flatMap Law.checks, clear (k.head :: k.body) = true := by decide +kernel
theorem check_facts :
    (∀ q ∈ checks, ∀ x ∈ compileC rowsT q,
    ((keep.flatMap Law.checks).any fun k => alpha (denial k) x && alpha x (denial k)) = true) ∧
    (∀ k ∈ keep.flatMap Law.checks, (checks.any fun q => copyOf q k) = true) ∧
    ∀ q ∈ checks, ∀ x ∈ compileC rowsT q, Check.safe x = true := by decide +kernel
theorem checks_old : ∀ q ∈ checks, ∀ x ∈ compileC rowsT q,
    ((keep.flatMap Law.checks).any fun k => alpha (denial k) x && alpha x (denial k)) = true := check_facts.1
theorem old_checks : ∀ k ∈ keep.flatMap Law.checks, (checks.any fun q => copyOf q k) = true := check_facts.2.1

theorem mem_oldChecks {k : Check} : k ∈ oldChecks ↔ k ∈ keep.flatMap Law.checks := by
  simp only [oldChecks, List.mem_flatMap, mem_safe]
  constructor
  · rintro ⟨l, h | h, hk⟩
    · have := dropped_rules.2 ▸ List.mem_flatMap.2 ⟨l, h, hk⟩
      cases this
    · exact ⟨l, h, hk⟩
  · rintro ⟨l, h, hk⟩; exact ⟨l, .inr h, hk⟩

theorem met_core {M : Interp} {k : Check} (hk : clear (k.head :: k.body) = true) : k.Met (core M) ↔ k.Met M := by
  have hb : clear k.body = true := List.all_eq_true.2 fun l hl => List.all_eq_true.1 hk l (List.mem_cons_of_mem _ hl)
  have h1 : ∀ σ, BodyHolds (core M) (core M) k.body σ ↔ BodyHolds M M k.body σ := fun σ =>
    ⟨fun h => ⟨fun a ha => (h.1 a ha).1, fun l hl => (core_static hb hl).1 (h.2 l hl)⟩,
      fun h => ⟨fun a ha => ⟨h.1 a ha, clear_pos hb ha⟩, fun l hl => (core_static hb hl).2 (h.2 l hl)⟩⟩
  have h2 : ∀ σ, HeadOk (core M) (bvars k.body) σ k.head ↔ HeadOk M (bvars k.body) σ k.head := by
    intro σ
    have hs := core_static hk (List.mem_cons_self ..) (M := M) (B := bvars k.body) (σ := σ)
    cases hh : k.head with
    | pos a => exact ⟨And.left, fun h => ⟨h, clear_pos hk (by simp [hh])⟩⟩
    | _ => rw [hh] at hs; exact hs
  rw [met_iff, met_iff]
  exact forall_congr' fun σ => by rw [h1, h2]

/-- A requirement that can only fail is a denial: "the body never holds". -/
theorem denial_met {M : Interp} (hM : ∀ a, ¬ M ⟨"n_r_ok", a⟩) (k : Check) : (denial k).Met M ↔ k.Met M := by
  obtain ⟨body, head⟩ := k
  have key : (∀ σ, BodyHolds M M body σ → ¬ HeadOk M (bvars body) σ head) →
      (Check.Met M ⟨body, false_⟩ ↔ Check.Met M ⟨body, head⟩) := fun h => by
    rw [met_iff, met_iff]
    exact forall_congr' fun σ => ⟨fun h1 hb => absurd rfl (h1 hb), fun h1 hb => absurd (h1 hb) (h σ hb)⟩
  cases head with
  | pos a =>
    simp only [denial]; split
    · next hr => exact key fun σ _ h => hM (a.args.map (Term.inst σ)) (hr ▸ h)
    · rfl
  | neg a =>
    simp only [denial]; split
    · next hr => exact key fun σ hb h => h ⟨σ, fun _ _ => rfl, hb.1 a hr⟩
    · rfl
  | ne s t =>
    simp only [denial]; split
    · next hr => exact key fun σ _ h => h (by rw [hr])
    · rfl
  | eq s t | atLeast n a => rfl

/-- The body never holds, said directly. -/
theorem met_false {M : Interp} {body : List Lit} : Check.Met M ⟨body, false_⟩ ↔ ∀ σ, ¬ BodyHolds M M body σ := by
  rw [met_iff]
  exact forall_congr' fun σ => ⟨fun h hb => absurd rfl (h hb), fun h hb => absurd hb h⟩

/-- The same violations: a merged requirement is met exactly when all of its copies are met. -/
theorem same_requirements {E : Interp} (hE : Ordered E) (hok : ∀ a, ¬ E ⟨"n_r_ok", a⟩) {q : Check} (hq : q ∈ checks) :
    q.Met (world E) ↔ ∀ k ∈ oldChecks, copyOf q k = true → k.Met (oldWorld E) := by
  have hM : ∀ a, ¬ oldWorld E ⟨"n_r_ok", a⟩ := fun a h => hok a <| by
    refine (model_frame _ fun h => ?_).1 h
    obtain ⟨r, hr, he⟩ := List.mem_map.1 h
    exact given r (mem_flatten_old.1 hr) (by rw [he]; simp)
  have hW : world E = liftI rowsT (core (oldWorld E)) := by
    rw [world, funext fun f => propext (core_old hE f)]
  have hk : ∀ k ∈ oldChecks, ((denial k).Met (core (oldWorld E)) ↔ k.Met (oldWorld E)) := fun k hk => by
    rw [denial_met (fun a h => hM a h.1), met_core (checks_clear k (mem_oldChecks.1 hk))]
  rw [hW, met_schema rowsT_noSaid checks_bound hq]
  constructor
  · intro h k hk' hc
    obtain ⟨x, hx, ha⟩ := List.any_eq_true.1 hc
    rw [Bool.and_eq_true] at ha
    exact (hk k hk').1 (met_alpha ha.2 (h x hx))
  · intro h x hx
    obtain ⟨k, hk', ha⟩ := List.any_eq_true.1 (checks_old q hq x hx)
    have hk' := mem_oldChecks.2 hk'
    have := (hk k hk').2 (h k hk' (List.any_eq_true.2 ⟨x, hx, ha⟩))
    rw [Bool.and_eq_true] at ha
    exact met_alpha ha.1 this

/-- Every requirement of the YAML is a copy of a merged one. -/
theorem all_requirements : ∀ k ∈ oldChecks, ∃ q ∈ checks, copyOf q k = true := fun k hk =>
  List.any_eq_true.1 (old_checks k (mem_oldChecks.1 hk))

/-- The same, between the two lists of violations. -/
theorem same_violations {L : List Fact} (hL : Ordered (· ∈ L)) (hok : ∀ a, ⟨"n_r_ok", a⟩ ∉ L) {q : Check} (hq : q ∈ checks) :
    (∀ x ∈ compileC rowsT q, x.violations (eval layers L) = []) ↔
      ∀ k ∈ oldChecks, copyOf q k = true → k.violations (eval (Cscl.Laws.layersOf safeLaws) L) = [] := by
  have h1 : (fun f => f ∈ eval layers L) = Model layers (· ∈ L) :=
    funext fun f => propext (eval_iff _ L layers_safe f)
  have h2 : (fun f => f ∈ eval (Cscl.Laws.layersOf safeLaws) L) = oldWorld (· ∈ L) :=
    funext fun f => propext (Cscl.Laws.laws_eval L f)
  have h3 : (∀ x ∈ compileC rowsT q, x.violations (eval layers L) = []) ↔ q.Met (world (· ∈ L)) := by
    rw [world, met_schema rowsT_noSaid checks_bound hq]
    exact forall_congr' fun x => forall_congr' fun hx => by
      rw [violations_iff (check_facts.2.2 q hq x hx), h1]
  rw [h3, same_requirements hL hok hq]
  exact forall_congr' fun k => forall_congr' fun hk => forall_congr' fun _ => by
    rw [Cscl.Laws.laws_checked _ k hk, h2]

/-! ## `self_same_exists`: read as written, "x = x ⇒ x exists" makes every name exist -/

theorem self_same_all {P : List Rule} (h : ⟨[.eq (v 1) (v 1)], ⟨"exists", [v 1]⟩⟩ ∈ P) (E N : Interp) (n : String) :
    Derives P E N ⟨"exists", [n]⟩ :=
  .step h (fun _ => n) (by simp) (by simp [Lit.Static])

/-! ## A run -/

/-- Eight targets in the order `n_succ`, and one with seven. -/
def sample (n : Nat) : List Fact :=
  let l := (List.range 9).map fun k => "t" ++ toString k
  (l.zip l.tail).map (fun q => st "n_succ" q.1 q.2) ++ (l.take n).map (st "refer" "a") ++
    [st "extends" "t0" "t1", st "extends" "t1" "t2"]

#guard ⟨"n_r_never", ["a"]⟩ ∈ eval layers (sample 8) && ⟨"n_r_never", ["a"]⟩ ∉ eval layers (sample 7)
#guard st "above" "t0" "t2" ∈ eval layers (sample 7)

#print axioms same_relations
#print axioms same_violations

end Cscl.Schema
