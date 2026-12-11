/- 限界の確認 #62・#63 の命題（証明）。 -/
namespace AX

/-- 軸の要素の形 -/
inductive Form | ind | node
  deriving DecidableEq

/-- 動詞の事実 {is: verb, from: ax, to: kind}。軸 ax と kind は番号、kind は個体。 -/
structure Fact where
  verb : Nat
  ax : Nat
  kind : Nat
  deriving DecidableEq

/-- 主語。軸が個体なら軸（inl）、ノードなら終点の kind の個体（inr）。 -/
def subj : Form → Fact → Sum Nat Nat
  | .ind, x => .inl x.ax
  | .node, x => .inr x.kind

/-- 主語 s・動詞 v の事実の数 -/
def count (f : Form) (F : List Fact) (s : Sum Nat Nat) (v : Nat) : Nat :=
  (F.filter (fun x => subj f x = s && x.verb == v)).length

/-- 「関係 … の事実が2つ以上ある」の誤りがあるか -/
def hasErr (f : Form) (F : List Fact) : Bool :=
  F.any (fun x => 2 ≤ count f F (subj f x) x.verb)

/-- kind の個体の定義の形 -/
inductive KindDef
  | magnitudeInd            -- 既存のノード magnitude の個体
  | inlineMod (c : Nat)     -- mod（中身 c）を持つ新しいノードの個体
  deriving DecidableEq

/-- named_mod_use の誤りの数。named は名前のある中身の集合。 -/
def defErr (named : List Nat) : KindDef → Nat
  | .magnitudeInd => 0
  | .inlineMod c => if c ∈ named then 1 else 0

/-- 定義の誤りの数 -/
def defErrors (named : List Nat) (ds : List KindDef) : Nat :=
  (ds.map (defErr named)).sum

/-- 事実の誤りの数（誤りになる事実の数） -/
def factErrors (f : Form) (F : List Fact) : Nat :=
  (F.filter (fun x => 2 ≤ count f F (subj f x) x.verb)).length

/-- 全体の誤りの数 -/
def errors (named : List Nat) (ds : List KindDef) (f : Form) (F : List Fact) : Nat :=
  defErrors named ds + factErrors f F

-- #62
theorem magnitude_def_no_error (named : List Nat) :
    defErr named .magnitudeInd = 0 := rfl

theorem inline_mod_def_error (named : List Nat) (c : Nat) (h : c ∈ named) :
    defErr named (.inlineMod c) = 1 := by
  simp [defErr, h]

theorem hasErr_false_factErrors (f : Form) (F : List Fact) (h : hasErr f F = false) :
    factErrors f F = 0 := by
  unfold hasErr at h
  unfold factErrors
  have : ∀ x ∈ F, ¬ (2 ≤ count f F (subj f x) x.verb) := by
    intro x hx hc
    have := List.any_eq_false.mp h x hx
    simp [hc] at this
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro x hx
  simpa using this x hx

theorem definition_errors_remain (named : List Nat) (c : Nat) (h : c ∈ named)
    (f : Form) (F : List Fact) (hF : hasErr f F = false) :
    errors named [.inlineMod c] f F = 1 := by
  unfold errors
  rw [hasErr_false_factErrors f F hF]
  simp [defErrors, defErr, h]

-- #63
theorem one_kind_per_axis_ok (F : List Fact)
    (h : ∀ x ∈ F, ∀ y ∈ F, x.verb = y.verb → x.ax = y.ax → x = y)
    (hn : F.Nodup) :
    hasErr .ind F = false := by
  unfold hasErr
  rw [List.any_eq_false]
  intro x hx
  have hlen : count .ind F (subj .ind x) x.verb ≤ 1 := by
    unfold count
    have hnd : (F.filter (fun y => subj .ind y = subj .ind x && y.verb == x.verb)).Nodup := hn.filter _
    have hall : ∀ y ∈ F.filter (fun y => subj .ind y = subj .ind x && y.verb == x.verb), y = x := by
      intro y hy
      rw [List.mem_filter] at hy
      obtain ⟨hy1, hy2⟩ := hy
      simp [subj] at hy2
      exact h y hy1 x hx hy2.2 hy2.1
    generalize F.filter (fun y => subj .ind y = subj .ind x && y.verb == x.verb) = l at hnd hall
    match l, hnd, hall with
    | [], _, _ => simp
    | [_], _, _ => simp
    | a :: b :: t, hnd, hall =>
      have ha := hall a (by simp)
      have hb := hall b (by simp)
      exact absurd (List.mem_cons.mpr (Or.inl (ha.trans hb.symm))) (List.nodup_cons.mp hnd).1
  have h2 : ¬ 2 ≤ count .ind F (subj .ind x) x.verb := by omega
  simpa using h2

theorem two_kinds_error (F : List Fact) (v a k1 k2 : Nat) :
    hasErr .ind (⟨v, a, k1⟩ :: ⟨v, a, k2⟩ :: F) = true := by
  unfold hasErr
  rw [List.any_eq_true]
  refine ⟨⟨v, a, k1⟩, by simp, ?_⟩
  simp [count, subj, List.filter_cons]

theorem node_form_error :
    ∃ F : List Fact, (∀ x ∈ F, ∀ y ∈ F, x.verb = y.verb → x.ax = y.ax → x = y) ∧
      hasErr .ind F = false ∧ hasErr .node F = true := by
  refine ⟨[⟨0,0,0⟩, ⟨0,1,0⟩], ?_, by decide, by decide⟩
  decide

end AX
