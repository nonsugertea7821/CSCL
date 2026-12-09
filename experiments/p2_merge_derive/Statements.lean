/- 実験 P2 事前登録: 証明する命題。証明はまだ書かない（sorry）。
   Base.lean（実験P6 のコピー）の定義の上に置く。Mathlib は使わない。
   結果を見たあとで命題の文を変えるときは、理由を commit のメッセージに書き、元の文は消さない。 -/

/-- 置換可能性: 同値な要素を、各引数で入れ替えても、関係が変わらない（実験Q と同じ）。 -/
def Subst {α : Type u} (s : Setoid α) (R : α → α → Prop) : Prop :=
  ∀ x x' y y', s.r x x' → s.r y y' → R x y → R x' y'

/-- 併合した世界: 要素を同値類にし、類の間の関係は、代表のどれかが関係すること（実験Q と同じ）。 -/
def quotModel {α : Type u} {ι : Type} (s : Setoid α) (M : Model α ι) : Model (Quotient s) ι :=
  fun r a b => ∃ x y, Quotient.mk s x = a ∧ Quotient.mk s y = b ∧ M r x y

/-- 併合した世界で導き直す: 規則はそのまま、最初の事実を併合した世界に移す。
    （意味づけの選択。規則の前提と頭は、併合した世界の要素について読む。） -/
def quotProg {α : Type u} {ι : Type} (s : Setoid α) (P : Prog α ι) : Prog (Quotient s) ι :=
  ⟨P.rules, quotModel s P.facts⟩

/-- P2a: 元の世界の完全モデルが置換可能なら、併合した世界で導き直した完全モデルは、
    元の完全モデルの商（quotModel）と一致する。 -/
theorem P2a_commute {α : Type u} {ι : Type} (s : Setoid α) (P : Prog α ι) (st : ι → Nat) (K : Nat)
    (hs : Strat P st) (hb : Bounded st K) (hsub : ∀ r, Subst s (lvl P st K r)) :
    lvl (quotProg s P) st K = quotModel s (lvl P st K) := by
  sorry

/-- P2b: 置換可能でないと、一致するとは限らない。反例: 連鎖の規則 R(x,y) ∧ S(y,z) → T(x,z)。
    要素 0,1,2 で 1 と 2 を併合し、R(0,1)、S(2,0) を最初の事実とする。 -/
theorem P2b_needs_subst :
    ∃ (s : Setoid (Fin 3)) (P : Prog (Fin 3) (Fin 3)) (st : Fin 3 → Nat) (K : Nat),
      Strat P st ∧ Bounded st K ∧
      lvl (quotProg s P) st K ≠ quotModel s (lvl P st K) := by
  sorry
