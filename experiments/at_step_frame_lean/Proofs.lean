/- 実験AT の命題（実行の法則 step・frame の形式化（runtime.py の `Machine.step`）。証明は Proofs.lean。
   結果を見たあとで命題の文を変えるときは、理由を commit のメッセージに書き、元の文は消さない。 -/

/-- 文: 関係の番号と、位置の並び（個体の番号）。 -/
abbrev Atom := Nat × List Nat

/-- 状態: 述べた文の真偽。述べていない文は none。 -/
abbrev St := Atom → Option Bool

/-- 文の読み方: 真である、偽である、述べられていない。 -/
inductive Rd | t | f | u

/-- 閉世界での読み。真である＝真と述べてある。偽である＝偽と述べてあるか、述べていない（閉世界は偽を与える）。述べられていない＝記録に無い。 -/
def holds (s : St) : Rd → Atom → Prop
  | .t, a => s a = some true
  | .f, a => s a ≠ some true
  | .u, a => s a = none

/-- post を、前から順に適用する（真・偽は述べる、述べられていないは取り消す）。 -/
def postApply (post : List (Rd × Atom)) (s : St) : St :=
  post.foldl (fun s p a => if a = p.2 then (match p.1 with | .t => some true | .f => some false | .u => none) else s a) s

/-- 1 歩: pre がすべて成り立つときだけ、post を適用した状態になる（法則 step）。 -/
def Step (pre post : List (Rd × Atom)) (s s' : St) : Prop :=
  (∀ p ∈ pre, holds s p.1 p.2) ∧ s' = postApply post s

/-- 1 歩は決定的。 -/
theorem step_det (pre post : List (Rd × Atom)) (s s₁ s₂ : St)
    (h₁ : Step pre post s s₁) (h₂ : Step pre post s s₂) : s₁ = s₂ := by
  rw [h₁.2, h₂.2]

theorem frame_gen (post : List (Rd × Atom)) : ∀ (s : St) (a : Atom), a ∉ post.map Prod.snd →
    postApply post s a = s a := by
  induction post with
  | nil => intro s a _; rfl
  | cons p post ih =>
    intro s a h
    simp only [List.map_cons, List.mem_cons, not_or] at h
    show postApply post (fun a' => if a' = p.2 then (match p.1 with | .t => some true | .f => some false | .u => none) else s a') a = s a
    rw [ih _ a h.2, if_neg h.1]

/-- 法則 frame: post に出てこない文は変わらない。 -/
theorem frame (post : List (Rd × Atom)) (s : St) (a : Atom) (h : a ∉ post.map Prod.snd) :
    postApply post s a = s a := frame_gen post s a h

/-- post に出る文の結果は、元の状態によらない。 -/
theorem post_overwrites (post : List (Rd × Atom)) (s s' : St) (a : Atom) (h : a ∈ post.map Prod.snd) :
    postApply post s a = postApply post s' a := by
  induction post generalizing s s' with
  | nil => simp at h
  | cons p post ih =>
    show postApply post (fun a' => if a' = p.2 then (match p.1 with | .t => some true | .f => some false | .u => none) else s a') a
       = postApply post (fun a' => if a' = p.2 then (match p.1 with | .t => some true | .f => some false | .u => none) else s' a') a
    by_cases hm : a ∈ post.map Prod.snd
    · exact ih _ _ hm
    · rw [frame_gen post _ a hm, frame_gen post _ a hm]
      have : a = p.2 := by
        simp only [List.map_cons, List.mem_cons] at h
        rcases h with h | h
        · exact h
        · exact absurd h hm
      simp [this]

/-- 状態を変える歩は、post に出る文だけを変える。 -/
theorem change_only_post (pre post : List (Rd × Atom)) (s s' : St) (h : Step pre post s s')
    (hne : s' ≠ s) : ∃ a, a ∈ post.map Prod.snd ∧ s' a ≠ s a := by
  apply Classical.byContradiction
  intro hc
  apply hne
  funext a
  by_cases hm : a ∈ post.map Prod.snd
  · apply Classical.byContradiction
    intro hneq
    exact hc ⟨a, hm, hneq⟩
  · rw [h.2]; exact frame_gen post s a hm

theorem mirror (s : St) (a : Atom) (b : Bool) (h : s a = some b) :
    (holds s .t a ↔ b = true) ∧ (holds s .f a ↔ b = false) := by
  cases b <;> simp [holds, h]

#print axioms step_det
#print axioms frame
#print axioms post_overwrites
#print axioms change_only_post
#print axioms mirror
