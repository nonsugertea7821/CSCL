# 実験: 法則の地位（公理・定義・定理）と Lean の宣言の種類の対応（issue #163、サブマイルストーン #153）

事前登録。この README と `Statements.lean`（`sorry`）が最初の commit。手順のスクリプト（`run_a.py`・`run_b.py`・`run_c.sh`）は次の commit で置き、そのあとで初めて走らせる。判定は人が行う。案のどれが良いかは、判定しない。

## 出どころ
人の判断（このセッション）: Lean で証明したことが事実なら、Lean の公理に用いた概念は公理として追加する必要がある。そこから分化する概念は定理になる、という読みはどうか。分化しても公理の一種か。法則の最上位概念のリテラルを `axiom` にした（PR #158）が、導くだけの規則や `law_given` も入る。

## 用語（この実験で使う）
- **地位**: 法則の根拠づけられ方。出発点として置く（公理）、他の法則から導く（定理）、概念の式として置く（定義）の3つ。Lean の宣言の `axiom`・`theorem`・`def` に対応させて読む。
- **他の法則から導ける**: 法則 L について、L を除いた他の全ての法則（導く規則も、求める規則も、前提が成り立てば頭が成り立つ規則として）を、L の前提を凍結した事実（変数を新しい定数にした事実）に前向きに適用して不動点まで閉じたとき、L の求める文（`same` なら、2つの定数が同じになること）が成り立つこと。
- **n 個の法則**: `type_checker.py` が `ontology.yaml`・library の層から読む法則（`O["laws"]`、218 件: `law_rule` 213、`law_given` 5）。

## 手順
- 手順 A（`extends` の is-a と地位、検査器の複製）: #154 の検査器の変更（2か所。`results/checker.patch`）を当てた複製の中で、次を走らせる。(1) 地位の概念を `law_rule` の下位に足す（`axiom_law`・`theorem_law`）、`axiom_law` の下位に `distinguishing_axiom_law` を足す。検査が通るか。(2) 検査器の `is_a` で、`distinguishing_axiom_law` が `axiom_law` の下位か、`theorem_law` の下位か。(3) 内容と地位の両方を持つ概念（`distinguishing_theorem_law`）を、`extends` を2つ（リスト）で書く形、地位ごとに内容の概念を別に足す形（`distinguishing_theorem_law` を `theorem_law` の下位に足す）の2通りで書き、検査器が何と言うか。
- 手順 B（218 件の地位の census と、導けるかの検査）: 法則を、導くだけの規則（求める文がない）、求める文がある規則、`law_given` に分ける。求める文がある規則ごとに、「他の法則から導ける」かを、前向きの不動点計算（`same` の等号の併合を含む。前提に否定を持つ法則は、適用しない）で調べる。導けた法則と、その導出に使った法則の数、導けなかった法則の数を数える。
- 手順 C（Lean の依存する公理）: #146 の `Proofs.lean`（`exp/ax-distinction-axiom`）の10個の命題それぞれについて、`#print axioms` の集合を取る。その集合の各名（`propext`・`Classical.choice`・`Quot.sound` など）が、CSCL のノード・個体・法則に置かれているかを、文字列で検索して数える。
- 手順 D（Lean の命題）: `Statements.lean` の3つの命題（`sub_of_axiom_is_axiom`・`axiom_concept_not_below_theorem`・`neutral_top_model`）を Lean で証明する。

## 測る量
(A) 検査の誤りの数と内訳、`is_a` の真偽、`extends` を2つ書いたときの検査器の言葉。(B) 地位ごとの法則の数、導けた法則の数と導出の長さ、導けなかった法則の数。(C) 命題ごとの依存する公理の集合、CSCL にその名がある数。(D) 命題ごとの証明の可否と、依存する公理。

## 限界（先に書く）
- 手順 B の「導ける」は、前向きの不動点計算（Horn 規則と等号。否定を前提に持つ法則を除く）で導けるものに限る。導けなかった法則が、他の方法でも導けないかは、この手順で決まらない。
- 手順 C は、命題の依存する公理を `#print axioms` で数える。CSCL に置かれているかは、名前の文字列検索による。
- 手順 D の命題は、概念を述語の集合に抽象したものの上にある。

## 使い方
```
python3 -I experiments/law_status/run_a.py
python3 -I experiments/law_status/run_b.py
bash experiments/law_status/run_c.sh
cd experiments/law_status && lean Proofs.lean
```
