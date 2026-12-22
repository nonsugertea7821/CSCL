/-! 規範: 扇出の上限 N1 から、理解の範囲の上限 N2 を導く（深さ d の参照グラフで |R(x)| ≤ b + b² + … + b^d）。
  と、影響範囲（x を参照する側の閉包）が N1 の外にある例。
  記号: children x は x が参照する先の有限集合（扇出 ≤ b）。reach n x は、n 歩以内に届く先。 -/
set_option autoImplicit false

namespace CSCL

/-- 有限の和 b + b² + … + b^n。 -/
def S (b : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => b + b * S b n

variable {V : Type}

/-- 参照グラフ: 各 x が参照する先の有限リスト（重複なしの集合として使う）。 -/
structure Graph (V : Type) where
  children : V → List V

/-- n 歩以内に届く先（重複を除いた個数を数えるために、リストで持つ）。 -/
def reach (G : Graph V) : Nat → V → List V
  | 0, _ => []
  | n + 1, x => G.children x ++ (G.children x).flatMap (reach G n)

/-- reach の長さの上限: 扇出 ≤ b なら、長さ ≤ S b n。 -/
theorem reach_length_le (G : Graph V) (b : Nat) (hb : ∀ x, (G.children x).length ≤ b) :
    ∀ n x, (reach G n x).length ≤ S b n := by
  intro n
  induction n with
  | zero => intro x; simp [reach, S]
  | succ n ih =>
    intro x
    simp only [reach, S, List.length_append, List.length_flatMap]
    have h1 := hb x
    have h2 : ((G.children x).map (fun y => (reach G n y).length)).sum ≤ (G.children x).length * S b n := by
      have : ∀ (l : List V), (l.map (fun y => (reach G n y).length)).sum ≤ l.length * S b n := by
        intro l
        induction l with
        | nil => simp
        | cons y t iht =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have := ih y
          calc (reach G n y).length + (t.map (fun y => (reach G n y).length)).sum
              ≤ S b n + t.length * S b n := Nat.add_le_add this iht
            _ = (t.length + 1) * S b n := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      exact this _
    have h3 : (G.children x).length * S b n ≤ b * S b n := Nat.mul_le_mul_right _ h1
    omega

/-- 影響範囲（x を参照する側の閉包）が N1 の外にある例: N 個の点で、0 以外のすべてが 0 だけを参照する。
  扇出は 1 以下だが、0 を参照する点の数は N - 1。 -/
def hubChildren (x : Nat) : List Nat := if x = 0 then [] else [0]

theorem hub_fanout_le_one : ∀ x, (hubChildren x).length ≤ 1 := by
  intro x; unfold hubChildren; split <;> simp

theorem hub_impact (N : Nat) : ((List.range N).filter (fun x => 0 ∈ hubChildren x)).length = N - 1 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    cases n with
    | zero => simp [hubChildren]
    | succ m => simp [hubChildren]

end CSCL
