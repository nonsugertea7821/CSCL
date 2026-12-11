/- 限界の確認 #64・#65 の命題（事前登録）。 -/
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
  sorry

theorem err_ignores_meaning (w : List Ax) (f : Ax → Bool) :
    err (w.map (fun x => { x with meaning := f x })) ↔ err w := by
  sorry

theorem err_decided_by_atoms (w1 w2 : List Ax) (h : w1.map Ax.atom = w2.map Ax.atom) :
    err w1 ↔ err w2 := by
  sorry

/-- 実験AY の C0〜C6。円 = (1,[10])、ドル = (2,[20])、ユーロ = (3,[20])、偽装 = (4,[10])、(5,[10])。 -/
def yen : Ax := ⟨(1,[10]), false⟩
def dollar : Ax := ⟨(2,[20]), false⟩
def c0 : List Ax := [yen, dollar]
def c1 : List Ax := c0 ++ [⟨(1,[10]), true⟩]          -- 円の別名（原子が同じ）
def c2 : List Ax := c0 ++ [⟨(2,[20]), false⟩]         -- ユーロ（原子が足りない）
def c3 : List Ax := c0 ++ [⟨(4,[10]), true⟩]          -- 別名（名前を偽装）
def c4 : List Ax := c0 ++ [⟨(3,[20]), false⟩]         -- ユーロ（原子が足りている）
def c5 : List Ax := c0 ++ [⟨(4,[10]), true⟩, ⟨(5,[10]), true⟩]
def c6 : List Ax := c0 ++ [⟨(4,[10]), true⟩, ⟨(3,[20]), false⟩]

theorem variants_C0_to_C6 :
    ¬ err c0 ∧ err c1 ∧ err c2 ∧ ¬ err c3 ∧ ¬ err c4 ∧ ¬ err c5 ∧ ¬ err c6 := by
  sorry

-- #65
theorem coarsen_adds_errors {β : Type} (π : Atom → β) (w : List Ax) :
    err w → errF π w := by
  sorry

theorem literal_only_merges :
    ∃ w : List Ax, ¬ err w ∧ errF (fun a => a.1) w := by
  sorry

end AY
