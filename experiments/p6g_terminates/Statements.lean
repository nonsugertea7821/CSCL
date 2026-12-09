/- 実験 P6g 事前登録: 証明する命題。証明はまだ書かない（sorry）。
   Base.lean（実験P6 のコピー）の定義の上に置く。Mathlib は使わない。
   結果を見たあとで命題の文を変えるときは、理由を commit のメッセージに書き、元の文は消さない。 -/

/-- P6g: 文の全体が有限（すべての文が、ある一覧 U に載っている）なら、評価器の1層の繰り返しは、
    有限回で変わらなくなり、極限 closeK はその段の集まりと一致する。 -/
theorem P6g_terminates {α : Type u} {ι : Type} (P : Prog α ι) (st : ι → Nat) (k : Nat)
    (F : Model α ι) (U : List (ι × α × α)) (hU : ∀ r a b, (r, a, b) ∈ U) :
    ∃ N, ∀ r a b, closeK P st k F r a b ↔ iter (stepK P st k) N F r a b := by
  sorry
