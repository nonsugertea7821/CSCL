/-! 辞書の領域の法則 W・C と、実データの衝突（#275）。 -/
namespace DictLaws

/-- 語 → 概念の関係（文 v_refer の集まり）。 -/
abbrev Rel (W C : Type) := W → C → Prop

/-- 法則 W: 語は 1 つの概念だけを指す。 -/
def LawW {W C : Type} (r : Rel W C) : Prop := ∀ w c₁ c₂, r w c₁ → r w c₂ → c₁ = c₂
/-- 法則 C: 概念は 1 つの語だけを持つ。 -/
def LawC {W C : Type} (r : Rel W C) : Prop := ∀ w₁ w₂ c, r w₁ c → r w₂ c → w₁ = w₂

/-! (1) 4 通りの型。Fin 2 の上の関係（Bool 値）で、W・C の成り立ちが全部の組み合わせで現れる。 -/
def rUnique : Fin 2 → Fin 2 → Bool := fun w c => w == c         -- 1 対 1
def rPoly   : Fin 2 → Fin 2 → Bool := fun _ c => c == c         -- 語 0・語 1 が概念 0・1 のすべて: 多義かつ同義
def rPolyOnly : Fin 2 → Fin 2 → Bool := fun w _ => w == 0       -- 語 0 が概念 0・1 を指す: 多義（W 違反、C 成立）
def rSynOnly  : Fin 2 → Fin 2 → Bool := fun _ c => c == 0       -- 語 0・1 が概念 0 を指す: 同義（W 成立、C 違反）

def wB (r : Fin 2 → Fin 2 → Bool) : Bool := decide (∀ w c₁ c₂, r w c₁ = true → r w c₂ = true → c₁ = c₂)
def cB (r : Fin 2 → Fin 2 → Bool) : Bool := decide (∀ w₁ w₂ c, r w₁ c = true → r w₂ c = true → w₁ = w₂)

theorem wB_iff (r : Fin 2 → Fin 2 → Bool) : wB r = true ↔ LawW (fun w c => r w c = true) := by
  unfold wB LawW; exact decide_eq_true_iff

theorem cB_iff (r : Fin 2 → Fin 2 → Bool) : cB r = true ↔ LawC (fun w c => r w c = true) := by
  unfold cB LawC; exact decide_eq_true_iff

theorem four_types :
    (wB rUnique = true ∧ cB rUnique = true) ∧
    (wB rPolyOnly = false ∧ cB rPolyOnly = true) ∧
    (wB rSynOnly = true ∧ cB rSynOnly = false) ∧
    (wB rPoly = false ∧ cB rPoly = false) := by decide

/-! (2) 実データの衝突 5 語。鍵 = (領域, 節, is の種類)。 -/
structure Item where
  dom : String
  sec : String
  isk : String      -- is の種類（基礎の関係・軸は空）
  id : String       -- 識別子

structure Collision where
  word : String
  a : Item
  b : Item

def data : List Collision := [
  ⟨"依存する", ⟨"ontology", "nodes", "", "v_depend"⟩, ⟨"ontology", "base", "", "depend"⟩⟩,
  ⟨"同じである", ⟨"ontology", "nodes", "", "same"⟩, ⟨"signature", "base", "", "same"⟩⟩,
  ⟨"上位である", ⟨"ontology", "base", "", "above"⟩, ⟨"syntax", "individuals", "law_relation", "r_parent"⟩⟩,
  ⟨"動詞である", ⟨"syntax", "individuals", "law_relation", "r_verb"⟩, ⟨"syntax", "individuals", "law_relation", "r_isverb"⟩⟩,
  ⟨"個体の種類", ⟨"syntax", "individuals", "law_rule", "kind_is"⟩, ⟨"syntax", "individuals", "law_rule", "ind_kind_self"⟩⟩ ]

/-- 鍵の部分集合 (使う領域, 使う節, 使う is) で、2 概念の鍵が同じなら、衝突は残る。 -/
def keyEq (d s i : Bool) (c : Collision) : Bool :=
  (!d || c.a.dom == c.b.dom) && (!s || c.a.sec == c.b.sec) && (!i || c.a.isk == c.b.isk)

def remaining (d s i : Bool) : Nat := (data.filter (keyEq d s i)).length

/-- 鍵に識別子を足すと、2 概念の鍵がすべて異なる。 -/
def keyEqId (c : Collision) : Bool := keyEq true true true c && c.a.id == c.b.id
def remainingId : Nat := (data.filter keyEqId).length
theorem remaining_id : remainingId = 0 := by decide

theorem remaining_none : remaining false false false = 5 := by decide
theorem remaining_dom : remaining true false false = 3 := by decide
theorem remaining_sec : remaining false true false = 2 := by decide
theorem remaining_dom_sec : remaining true true false = 2 := by decide
theorem remaining_all : remaining true true true = 2 := by decide

/-- 鍵 8 通りのどれでも、残る衝突は 2 語以上。 -/
theorem remaining_ge_two : ∀ d s i : Bool, 2 ≤ remaining d s i := by decide

/-! (3) 書く領域から見える領域を鍵に足す（追加 6）。見える領域の表は results/visible_context.json から写した（私が置いた）。 -/
def visible : String → List String
  | "signature" => ["signature"]
  | "ontology" => ["ontology", "signature"]
  | "syntax" => ["ontology", "signature", "syntax"]
  | "std" => ["ontology", "signature", "std", "syntax"]
  | "runtime" => ["ontology", "runtime", "signature", "syntax"]
  | "ja_basic" => ["ja_basic", "ontology", "signature", "std", "syntax"]
  | "en_basic" => ["ontology", "signature", "std", "syntax"]
  | _ => []

/-- 書く領域 D から、2 概念の両方が見える衝突の数（D 自身も見える）。 -/
def bothVisible (D : String) : Nat :=
  (data.filter (fun c => (D :: visible D).contains c.a.dom && (D :: visible D).contains c.b.dom)).length

theorem both_signature : bothVisible "signature" = 0 := by decide
theorem both_ontology : bothVisible "ontology" = 2 := by decide
theorem both_syntax : bothVisible "syntax" = 5 := by decide
theorem both_ja_basic : bothVisible "ja_basic" = 5 := by decide
theorem both_en_basic : bothVisible "en_basic" = 5 := by decide
theorem both_std : bothVisible "std" = 5 := by decide
theorem both_runtime : bothVisible "runtime" = 5 := by decide

#print axioms four_types
#print axioms remaining_ge_two
#print axioms wB_iff

end DictLaws
