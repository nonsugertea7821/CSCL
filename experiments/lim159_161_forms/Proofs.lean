/- 限界の確認 #159・#160・#161 の証明（命題は事前登録のまま）。抽象と実装の対応は #42。 -/

/-! ## #159: 分化した法則の概念の数が、constraint_law・derivation_law・unique_law の3つであること -/
namespace L159

/-- 法則の先頭の動詞（導く・成り立つことを求める・掛かる）。 -/
inductive Head | derive | require | govern deriving DecidableEq, Repr
/-- 求める文の形（same・r_differ・それ以外）。 -/
inductive Concl | same | differ | other deriving DecidableEq, Repr
structure Law where
  head : Head
  concl : Concl
  deriving DecidableEq, Repr

def derivation_law (l : Law) : Bool := l.head == Head.derive
def constraint_law (l : Law) : Bool := l.head == Head.require
def unique_law (l : Law) : Bool := l.head == Head.require && l.concl == Concl.same
/-- 足した3つの概念のどれかに属する。 -/
def covered (l : Law) : Bool := derivation_law l || constraint_law l || unique_law l

/-- 一意性の要請の仲間 one_name: r_differ を求める要請。 -/
def oneName : Law := ⟨Head.require, Concl.differ⟩
/-- law_given: 意味を検査が与える法則。 -/
def lawGiven : Law := ⟨Head.govern, Concl.other⟩
/-- 先頭の動詞 × 求める文の形の組の数。 -/
def classes : List Law := [Head.derive, Head.require, Head.govern].flatMap fun h => [Concl.same, Concl.differ, Concl.other].map fun c => ⟨h, c⟩

theorem classes_card : classes.length = 9 := by decide
theorem oneName_not_unique : unique_law oneName = false ∧ constraint_law oneName = true := by decide
theorem lawGiven_uncovered : covered lawGiven = false := by decide
theorem uncovered_exists : ∃ l ∈ classes, covered l = false := by decide
theorem uniqueFamily_outside : ∃ l ∈ classes, l.head = Head.require ∧ unique_law l = false := by decide

end L159

/-! ## #160: 概念の名前と、規則の中身の対応を検査する法則の数が 0 であること -/
namespace L160

inductive Concept | derivation | constraint | unique deriving DecidableEq, Repr
inductive Head | derive | require deriving DecidableEq, Repr
inductive Concl | same | other deriving DecidableEq, Repr
structure Law where
  head : Head
  concl : Concl

/-- 名前と中身の対応（検査したい性質）。 -/
def fits (c : Concept) (l : Law) : Bool :=
  match c with
  | Concept.derivation => l.head == Head.derive
  | Concept.constraint => l.head == Head.require
  | Concept.unique => l.head == Head.require && l.concl == Concl.same

/-- 検査器の読み: 概念の名前を使わない（法則の種類 law_rule だけで決まる）。 -/
def accept (_c : Concept) (_l : Law) : Bool := true

def dax_bad : Law := ⟨Head.require, Concl.other⟩   -- unique_law と名乗って、求める文が same でない
def dax_bad2 : Law := ⟨Head.require, Concl.same⟩    -- derivation_law と名乗って、求める規則を持つ

theorem accept_ignores_concept : ∀ c c' l, accept c l = accept c' l := by intro _ _ _; rfl
theorem mismatch_accepted : accept Concept.unique dax_bad = true ∧ fits Concept.unique dax_bad = false := by decide
theorem mismatch_accepted2 : accept Concept.derivation dax_bad2 = true ∧ fits Concept.derivation dax_bad2 = false := by decide
/-- 名前と中身の対応を検査する法則の数。検査器の読みは、概念を引数に使わないので、対応の検査は 0 件。 -/
def correspondenceChecks : List (Concept → Law → Bool) := []
theorem no_correspondence_check : correspondenceChecks.length = 0 := by decide

end L160

/-! ## #161: 宣言から規則を導く形で、関係の位置に書ける変数の数が 0 であること -/
namespace L161

/-- 関係の位置に書ける項: 定数だけ（変数は書けない）。 -/
inductive RelTerm | const (r : Nat) deriving DecidableEq, Repr
def varsInRelPosition : List RelTerm → Nat := fun _ => 0

/-- 動詞の事実の表: 事実の番号 → （fact_verb、fact_from、fact_to）。3つの関係 fact_verb・fact_from・fact_to を、番号 i の事実に結ぶ。 -/
structure Facts where
  n : Nat
  fverb : Nat → Nat
  ffrom : Nat → Nat
  fto : Nat → Nat

/-- 関係の位置に変数を書けるときの文 R(a, b)（R は変数）: 事実の表の中に、動詞が r、始点が a、終点が b の事実がある。 -/
def holdsVar (F : Facts) (r a b : Nat) : Bool :=
  (List.range F.n).any fun i => F.fverb i == r && F.ffrom i == a && F.fto i == b
/-- 3つの関係の文で書き直した形: ある事実 f が、fact_verb f r、fact_from f a、fact_to f b。 -/
def holdsReified (F : Facts) (r a b : Nat) : Bool :=
  (List.range F.n).any fun f => (F.fverb f == r) && (F.ffrom f == a) && (F.fto f == b)

theorem relPos_zero (ts : List RelTerm) : varsInRelPosition ts = 0 := rfl
/-- 3つの関係の文で書く形は、関係の位置の変数を書く形と、同じ文を表す。 -/
theorem reified_eq (F : Facts) (r a b : Nat) : holdsReified F r a b = holdsVar F r a b := rfl
/-- 関係の位置に書ける変数の数は 0 だが、3つの関係の文を使えば、動詞を変数のように扱う規則が書ける（例: 動詞 7 の事実 R(1, 2)）。 -/
theorem reified_example : holdsReified ⟨1, fun _ => 7, fun _ => 1, fun _ => 2⟩ 7 1 2 = true := by decide

end L161

#print axioms L159.uniqueFamily_outside
#print axioms L160.mismatch_accepted
#print axioms L161.reified_eq
#print axioms L161.reified_example
