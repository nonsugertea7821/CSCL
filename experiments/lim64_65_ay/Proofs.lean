/- 限界の確認 #64・#65 の命題（証明）。 -/
namespace AY

/-- 原子: (リテラル, 参照の列) -/
abbrev Atom := Nat × List Nat

/-- 軸のノード。meaning は私が置いた意味づけ（true = 別名、false = 本物）。 -/
structure Ax where
  atom : Atom
  meaning : Bool

/-- 誤りがある: 原子が同じ軸の組がある（構造一致、one_structure などが落とす） -/
def err (w : List Ax) : Prop := ¬ w.Pairwise (fun x y => x.atom ≠ y.atom)

instance (w : List Ax) : Decidable (err w) := by unfold err; infer_instance

/-- 原子の形を π で粗くしたときの誤り -/
def errF {β : Type} (π : Atom → β) (w : List Ax) : Prop :=
  ¬ w.Pairwise (fun x y => π x.atom ≠ π y.atom)

-- #64
theorem err_iff_atoms_dup (w : List Ax) : err w ↔ ¬ (w.map Ax.atom).Nodup := by
  unfold err
  rw [List.Nodup, List.pairwise_map]

theorem err_ignores_meaning (w : List Ax) (f : Ax → Bool) :
    err (w.map (fun x => { x with meaning := f x })) ↔ err w := by
  unfold err
  rw [List.pairwise_map]

theorem err_decided_by_atoms (w1 w2 : List Ax) (h : w1.map Ax.atom = w2.map Ax.atom) :
    err w1 ↔ err w2 := by
  rw [err_iff_atoms_dup, err_iff_atoms_dup, h]

def yen : Ax := ⟨(1,[10]), false⟩
def dollar : Ax := ⟨(2,[20]), false⟩
def c0 : List Ax := [yen, dollar]
def c1 : List Ax := c0 ++ [⟨(1,[10]), true⟩]
def c2 : List Ax := c0 ++ [⟨(2,[20]), false⟩]
def c3 : List Ax := c0 ++ [⟨(4,[10]), true⟩]
def c4 : List Ax := c0 ++ [⟨(3,[20]), false⟩]
def c5 : List Ax := c0 ++ [⟨(4,[10]), true⟩, ⟨(5,[10]), true⟩]
def c6 : List Ax := c0 ++ [⟨(4,[10]), true⟩, ⟨(3,[20]), false⟩]

theorem variants_C0_to_C6 :
    ¬ err c0 ∧ err c1 ∧ err c2 ∧ ¬ err c3 ∧ ¬ err c4 ∧ ¬ err c5 ∧ ¬ err c6 := by
  unfold err c0 c1 c2 c3 c4 c5 c6 yen dollar
  decide

-- #65
theorem coarsen_adds_errors {β : Type} (π : Atom → β) (w : List Ax) :
    err w → errF π w := by
  unfold err errF
  intro h hp
  apply h
  exact hp.imp (fun {x y} hxy hEq => hxy (congrArg π hEq))

theorem literal_only_merges :
    ∃ w : List Ax, ¬ err w ∧ errF (fun a => a.1) w := by
  refine ⟨[⟨(1,[10]), false⟩, ⟨(1,[20]), false⟩], ?_, ?_⟩
  · unfold err; decide
  · unfold errF; decide

end AY
