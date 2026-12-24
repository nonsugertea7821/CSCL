import Anchor

/-! From text to concept: when is the reading unique? The grammar is that of a Japanese modifier,
"what it is related to, relation, genus". Three places are looked at: cutting text into words,
putting words together, and judging one given sentence. -/

set_option autoImplicit false

namespace Cscl.Reading

open Roles.Term Anchor

inductive Tok where
  | thing
  | rel (s : Seen) (affirm : Bool)
  | opened | closed
  deriving DecidableEq

/-! ## Without a mark for the range of a modifier -/

def plain : Anchor.Concept → List Tok
  | .top => [.thing]
  | .narrow g s t a => plain t ++ .rel s a :: plain g

/-- One text, two concepts: "a thing with a part with a part" does not say which one has the second. -/
theorem plain_ambiguous : ∃ c d : Anchor.Concept, ¬ Same c d ∧ plain c = plain d :=
  ⟨narrow (narrow top .part top true) .part top true, narrow top .part (narrow top .part top true) true,
    by decide +kernel, rfl⟩

/-! ## With the mark -/

def say : Anchor.Concept → List Tok
  | .top => [.thing]
  | .narrow g s .top a => .thing :: .rel s a :: say g
  | .narrow g s (.narrow g' s' t' a') a => .opened :: say (.narrow g' s' t' a') ++ .closed :: .rel s a :: say g

def Free (r : List Tok) : Prop := ∀ s a l, r ≠ .rel s a :: l

theorem say_prefix (c : Anchor.Concept) : ∀ (d : Anchor.Concept) (r r' : List Tok), Free r → Free r' →
    say c ++ r = say d ++ r' → c = d ∧ r = r' := by
  induction c with
  | top =>
    intro d r r' fr _ h
    match d with
    | .top => exact ⟨rfl, by simpa [say] using h⟩
    | .narrow g s .top a => simp only [say, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h; exact (fr _ _ _ h).elim
    | .narrow g s (.narrow _ _ _ _) a => simp [say] at h
  | narrow g s t a ihg iht =>
    intro d r r' fr fr' h
    match t, d with
    | .top, .top => simp only [say, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h; exact (fr' _ _ _ h.symm).elim
    | .narrow _ _ _ _, .top => simp [say] at h
    | .top, .narrow g' s' .top a' =>
      simp only [say, List.cons_append, List.cons.injEq, true_and, Tok.rel.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, h3⟩ := h
      obtain ⟨rfl, h4⟩ := ihg g' _ _ fr fr' h3
      exact ⟨rfl, h4⟩
    | .top, .narrow g' s' (.narrow _ _ _ _) a' => simp [say] at h
    | .narrow _ _ _ _, .narrow g' s' .top a' => simp [say] at h
    | .narrow g1 s1 t1 a1, .narrow g' s' (.narrow g2 s2 t2 a2) a' =>
      simp only [say, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨e, h⟩ := iht (.narrow g2 s2 t2 a2) _ _ (by intro _ _ _ k; cases k) (by intro _ _ _ k; cases k) h
      simp only [List.cons.injEq, true_and, Tok.rel.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, h3⟩ := h
      obtain ⟨rfl, h4⟩ := ihg g' _ _ fr fr' h3
      exact ⟨by rw [e], h4⟩

/-- Every concept has a text, and a text has at most one concept. -/
theorem say_unique {c d : Anchor.Concept} (h : say c = say d) : c = d :=
  (say_prefix c d [] [] (by intro _ _ _ k; cases k) (by intro _ _ _ k; cases k) (by simpa using h)).1

/-! ## Judging one sentence of a free grammar: collect all readings, count contents -/

def splits (ts : List Tok) : List (List Tok × Seen × Bool × List Tok) :=
  (List.range ts.length).filterMap fun (i : Nat) => match ts[i]? with
    | some (Tok.rel s a) => some (ts.take i, s, a, ts.drop (i + 1))
    | _ => none

def readings : Nat → List Tok → List Anchor.Concept
  | 0, _ => []
  | _, [.thing] => [top]
  | n + 1, ts => (splits ts).flatMap fun (l, s, a, r) =>
      (readings n l).flatMap fun t => (readings n r).map fun g => narrow g s t a

/-- Readings with the same content count once. -/
def contents : List Anchor.Concept → List Anchor.Concept
  | [] => []
  | c :: cs => let ds := contents cs; if ds.any fun d => decide (Same c d) then ds else c :: ds

inductive Verdict where | unreadable | unique | ambiguous (n : Nat)
  deriving Repr, DecidableEq

def judge (ts : List Tok) : Verdict :=
  match (contents (readings ts.length ts)).length with
  | 0 => .unreadable | 1 => .unique | n => .ambiguous n

example : [judge [.thing, .rel .part true, .thing],
  judge [.thing, .rel .part true, .thing, .rel .part true, .thing],
  judge [.thing, .rel .part true, .thing, .rel .refer true, .thing, .rel .after true, .thing],
  judge [.thing, .thing]] =
  [.unique, .ambiguous 2, .ambiguous 5, .unreadable] := by decide +kernel

/-! ## Cutting text into the words of a dictionary -/

def cuts (words : List String) : Nat → List Char → List (List String)
  | _, [] => [[]]
  | 0, _ => []
  | n + 1, cs => words.flatMap fun w =>
      if w.toList.isPrefixOf cs && !w.isEmpty then (cuts words n (cs.drop w.length)).map (w :: ·) else []

def cut (words : List String) (s : String) : List (List String) := cuts words s.length s.toList

/-- info: [["ここ", "で", "はきもの", "を", "ぬぐ"], ["ここ", "では", "きもの", "を", "ぬぐ"]] -/
#guard_msgs in
#eval cut ["ここ", "で", "では", "はきもの", "きもの", "を", "ぬぐ"] "ここではきものをぬぐ"

end Cscl.Reading
