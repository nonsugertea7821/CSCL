# 原始の関係の独立性 結果

## 調べたこと
事前登録の2つ: 各原始がほかの原始から定義できるか。公理が区別できない原始の組はあるか。

## 世界の作り方・資料
- 公理: 原始だけで書かれた法則 10 本。要素 2 つの模型。証明は `../Proofs.lean`。
- BFO 2020: `BFO-ontology/BFO-2020` の `21838-2/owl/bfo-2020.ofn`（関係の名前と定義域・値域・性質だけを見た。公理の文は手元で参照するだけにする）。
- DOLCE: Borgo ほか "DOLCE: A Descriptive Ontology for Linguistic and Cognitive Engineering"（Applied Ontology, 2022）。https://www.danieleporello.net/papers/BorgoEtAlAO2022.pdf の 2 節。

## 規模
原始 8、公理 10。

## 語ごとの答え
| 原始 | ほかから定義できるか | BFO | DOLCE |
|---|---|---|---|
| `exists` | 定義できる（`same a a`） | exists at（時間の引数あり） | present（原始ではなく定義） |
| `same` | 独立 | 同一性（論理） | 同一性（論理） |
| `above` | 独立 | 関係にない（分類の上下） | 関係にない（分類の上下） |
| `refer` | 独立 | 上位より下の層に置く（IAO） | 対応なし（分類 CF は拡張で、向きと意味が違う） |
| `depend` | 独立 | specifically / generically depends on | quality（qt）、依存は別の定義 |
| `part` | 独立 | continuant part of（時間つき）、occurrent part of | part（時間なし・時間つきの2つ） |
| `after` | 独立 | preceded by（occurrent どうし） | 時間の順序は論文内で追加した記号 |
| `involve` | 独立 | participates in（逆向き） | participation PC(x, y, t) |

公理が区別できない組: `above` と `after`（どちらも非対称で推移）、`depend` と `involve`（どちらも端の存在だけ）。

## 読めること
- `exists` は原始でなくてよい。
- 独立が示せるのは、公理が弱いからでもある。空の模型に1組を足すだけで反例になる。独立が示すのは定義できないことだけで、意味の決定は公理の追加が担う。
- 区別には、定義域と値域の公理が効く見込み。今の置き場所は動詞の定義で、原始の公理へ移すのが次の案。
- `after` は、CSCL では continuant どうし（`v_come_after`）で、BFO は occurrent どうし。食い違う。

## 限界
- 公理の範囲が、原始だけの法則 10 本であることが限界であることを node:mem_o_primitive_choice で Lean を用いて証明する。
- BFO と DOLCE との対応の根拠が、名前と型と性質であることが限界であることを node:mem_o_primitive_choice で Lean を用いて証明する。

## 記録の場所
記憶の `mem_m_primitive_independence`。
