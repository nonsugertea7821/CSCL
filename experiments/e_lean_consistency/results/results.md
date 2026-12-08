# 実験E 結果（自動生成。解釈は含まない）

## K. 整合性
- K1（C のモデル）: 要素数1、Lean の検証 通過
- K2（8つの関係がどれも空でない C のモデル）: 要素数2、Lean の検証 通過

## M. 公理の最小性（各法則 L を、残り9件 S に対して分類）
| 法則 | 式 | grind で証明 | 否定を証明 | S ∪ {L} のモデル | S ∪ {¬L} のモデル | 分類 |
|---|---|---|---|---|---|---|
| exists_self_same | `(∀ v_var1 : α, ((ex v_var1)) → ((same v_var1 v_var1)))` | 通らない | 通らない | 要素数1、Lean の検証 通過 | 要素数1、Lean の検証 通過 | 独立 |
| self_same_exists | `(∀ v_var1 : α, ((same v_var1 v_var1)) → ((ex v_var1)))` | 通らない | 通らない | 要素数1、Lean の検証 通過 | 要素数1、Lean の検証 通過 | 独立 |
| part_transitive | `(∀ v_var1 v_var3 v_var2 : α, ((part v_var1 v_var3) ∧ (part v_var3 v_var2)) → ((part v_var1 v_var2)))` | 通らない | 通らない | 要素数1、Lean の検証 通過 | 要素数2、Lean の検証 通過 | 独立 |
| after_transitive | `(∀ v_var1 v_var3 v_var2 : α, ((after v_var1 v_var3) ∧ (after v_var3 v_var2)) → ((after v_var1 v_var2)))` | 通らない | 通らない | 要素数1、Lean の検証 通過 | 要素数3、Lean の検証 通過 | 独立 |
| part_antisymmetric | `(∀ v_var1 v_var2 : α, ((part v_var1 v_var2) ∧ (part v_var2 v_var1)) → ((same v_var1 v_var2)))` | 通らない | 通らない | 要素数1、Lean の検証 通過 | 要素数1、Lean の検証 通過 | 独立 |
| after_asymmetric | `(∀ v_var1 v_var2 : α, ((after v_var1 v_var2)) → ((¬ (after v_var2 v_var1))))` | 通らない | 通らない | 要素数1、Lean の検証 通過 | 要素数1、Lean の検証 通過 | 独立 |
| depend_end_exists | `(∀ v_var1 v_var2 : α, ((ex v_var1) ∧ (depend v_var1 v_var2)) → ((ex v_var2)))` | 通らない | 通らない | 要素数1、Lean の検証 通過 | 要素数2、Lean の検証 通過 | 独立 |
| involve_end_exists | `(∀ v_var1 v_var2 : α, ((ex v_var1) ∧ (involve v_var1 v_var2)) → ((ex v_var2)))` | 通らない | 通らない | 要素数1、Lean の検証 通過 | 要素数2、Lean の検証 通過 | 独立 |
| above_asymmetric | `(∀ v_var1 v_var2 : α, ((above v_var1 v_var2)) → ((¬ (above v_var2 v_var1))))` | 通らない | 通らない | 要素数1、Lean の検証 通過 | 要素数1、Lean の検証 通過 | 独立 |
| above_transitive | `(∀ v_var1 v_var2 v_var3 : α, ((above v_var1 v_var2) ∧ (above v_var2 v_var3)) → ((above v_var1 v_var3)))` | 通らない | 通らない | 要素数1、Lean の検証 通過 | 要素数3、Lean の検証 通過 | 独立 |

## B. BFO の性質（C に対して分類）
| 記号 | 式 | grind で証明 | 否定を証明 | C ∪ {P} のモデル | C ∪ {¬P} のモデル | 分類 |
|---|---|---|---|---|---|---|
| B1 | `(∀ v_a : α, ((ex v_a)) → ((part v_a v_a)))` | 通らない | 通らない | 要素数1、Lean の検証 通過 | 要素数1、Lean の検証 通過 | 独立 |
| B2 | `(∀ v_a : α, (True) → ((part v_a v_a)))` | 通らない | 通らない | 要素数1、Lean の検証 通過 | 要素数1、Lean の検証 通過 | 独立 |
| B3 | `(∀ v_a v_b v_c : α, ((depend v_a v_b) ∧ (depend v_b v_c)) → ((depend v_a v_c)))` | 通らない | 通らない | 要素数1、Lean の検証 通過 | 要素数2、Lean の検証 通過 | 独立 |
| B4 | `(∀ v_s v_c v_z : α, ((depend v_s v_c) ∧ (part v_z v_s) ∧ (part v_z v_c)) → (False))` | 通らない | 通らない | 要素数1、Lean の検証 通過 | 要素数1、Lean の検証 通過 | 独立 |
| B5 | `(∀ v_a : α, ((after v_a v_a)) → (False))` | 通る | 通らない | 要素数1、Lean の検証 通過 | なし（要素数4まで） | 定理 |
| B6 | `(∀ v_a v_b : α, ((depend v_a v_b)) → ((ex v_a)))` | 通らない | 通らない | 要素数1、Lean の検証 通過 | 要素数1、Lean の検証 通過 | 独立 |
| B7 | `(∀ v_a v_b : α, ((involve v_a v_b)) → ((ex v_a)))` | 通らない | 通らない | 要素数1、Lean の検証 通過 | 要素数1、Lean の検証 通過 | 独立 |
