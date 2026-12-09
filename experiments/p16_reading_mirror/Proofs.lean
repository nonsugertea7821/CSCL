/- 実験 P16 事前登録: 証明する命題。証明を書いたもの。命題の文は Statements.lean と同じ。
   `cscl/bootstrap/runtime/runtime.py` の `Machine.holds` と、`step` の述べ方（cscl/bootstrap/runtime/test_worlds.py が実例で確かめていること）を形式化する。
   Mathlib は使わない。結果を見たあとで命題の文を変えるときは、理由を commit のメッセージに書き、元の文は消さない。 -/

/-- 文の読み方: 真である／偽である／述べられていない。 -/
inductive Reading | tru | fls | unstated

/-- 記録: 文（キー）ごとに、述べた真偽（述べていなければ none）。 -/
abbrev Record (κ : Type) := κ → Option Bool

/-- 世界が、述べていない文に与える真偽。閉世界は some false、world は none（与えない）。 -/
abbrev World := Option Bool

def closedWorld : World := some false
def openWorld : World := none

def Reading.ofBool : Bool → Reading
  | true => .tru
  | false => .fls

/-- `Machine.holds`: 読み方 r で文 k が成り立つか。決められなければ none。 -/
def holds {κ : Type} (w : World) (R : Record κ) (k : κ) : Reading → Option Bool
  | .unstated => some (R k).isNone
  | .tru => match R k with
      | some v => some v
      | none => w
  | .fls => match R k with
      | some v => some (!v)
      | none => w.map (!·)

/-- 述べたことの取り消しと、真偽を述べること（`step` の post）。 -/
def retract {κ : Type} [DecidableEq κ] (R : Record κ) (k : κ) : Record κ :=
  fun k' => if k' = k then none else R k'

def assertTo {κ : Type} [DecidableEq κ] (R : Record κ) (k : κ) (v : Bool) : Record κ :=
  fun k' => if k' = k then some v else R k'

/-- P16a（鏡）: どの世界・記録でも、偽である読みは、真である読みの否定（決められないときは決められない）。 -/
theorem P16a_mirror {κ : Type} (w : World) (R : Record κ) (k : κ) :
    holds w R k .fls = (holds w R k .tru).map (!·) := by
  unfold holds
  cases h : R k with
  | none => cases w <;> simp
  | some v => simp

/-- P16b: 述べた文の読み（真・偽）は、世界によらない。 -/
theorem P16b_stated_world_free {κ : Type} (w w' : World) (R : Record κ) (k : κ) (v : Bool)
    (h : R k = some v) (r : Reading) : holds w R k r = holds w' R k r := by
  cases r <;> simp [holds, h]

/-- P16c: 述べていない文の真偽は、世界が与える。閉世界は偽を与え、世界だけなら決められない。 -/
theorem P16c_unstated_world {κ : Type} (R : Record κ) (k : κ) (h : R k = none) :
    holds closedWorld R k .tru = some false ∧ holds closedWorld R k .fls = some true ∧
    holds openWorld R k .tru = none ∧ holds openWorld R k .fls = none := by
  simp [holds, closedWorld, openWorld, h]

/-- P16d: 「述べられていないか」は、記録だけで決まる（世界によらず、決められる）。 -/
theorem P16d_unstated_record_only {κ : Type} (w w' : World) (R : Record κ) (k : κ) :
    holds w R k .unstated = holds w' R k .unstated ∧ (holds w R k .unstated).isSome := by
  simp [holds]

/-- P16e: 述べたことを取り消すと、その文は「述べられていない」になり、真偽は世界が与える値に戻る。
    真偽を述べ直すと、世界によらず、述べた真偽になる。ほかの文は変わらない。 -/
theorem P16e_step {κ : Type} [DecidableEq κ] (w : World) (R : Record κ) (k k' : κ) (v : Bool)
    (hne : k' ≠ k) :
    holds w (retract R k) k .unstated = some true ∧
    holds w (retract R k) k .tru = w ∧
    holds w (assertTo R k v) k .tru = some v ∧
    holds w (assertTo R k v) k .fls = some (!v) ∧
    (∀ r, holds w (retract R k) k' r = holds w R k' r) ∧
    (∀ r, holds w (assertTo R k v) k' r = holds w R k' r) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [holds, retract]
  · simp [holds, retract]
  · simp [holds, assertTo]
  · simp [holds, assertTo]
  · intro r; cases r <;> simp [holds, retract, hne]
  · intro r; cases r <;> simp [holds, assertTo, hne]
