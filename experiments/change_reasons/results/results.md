# 結果 1: 変更理由の混在を、CMT の履歴で数えた（#262 の 1）
2026-12-17。手順は README（事前登録 ef9d8c5、追加 1 は結果 1 を見たあと）。

## 調べたこと
CMT の履歴で、場所（ファイル・要素）ごとに、触った commit の題と本文が名指す理由（仮説 `h_…`、設計判断 `d_…`）がいくつあるかと、理由ごとに、触った場所がいくつあるかを数えた。

## 資料
- CMT の `cscl/` を触る非マージ commit（`git log --no-merges -- cscl`）。2026-11-16〜12-08。
- 理由 = commit の題と本文に現れる `h_[a-z0-9_]+`（仮説）と `d_[a-z0-9_]+`（設計判断）。どちらも現れない commit は「理由不明」に数えた。
- 理由の水準は、commit に書かれた仮説の識別子である（変更の本当の理由そのものとは別の水準）。仮説どうしは関連するので、異なる h の数は、関心の数より多くなりうる。

## 規模
- commit 420（h を持つ 328、d を持つ 77、どちらも持たない 理由不明 90）。README に書いた「321」は、事前の概算の数で、実測は 328。
- ファイル 36。`library` の YAML を触った commit とファイルの組 92（読めなかった組 0）。変更のあった要素 1,360（過去に存在した `core`・`axiom` の領域を含む）。
- 異なる h 241、異なる d 14。
- `cscl/design/claims.yaml`（仮説の台帳）を触る commit が 367 で、420 のうち 349 はこのファイルだけを触る。そのため、このファイルを除いた数を追加 1 で示す。

## 結果
括弧は「触った commit の数 / 異なる h の数 / 異なる d の数 / 理由不明の commit の数」。

| ファイル | commit / h / d / 理由不明 |
|---|---|
| design/claims.yaml | 367 / 238 / 14 / 48 |
| library/syntax/syntax.yaml | 44 / 10 / 1 / 33 |
| bootstrap/type_checker/type_checker.py | 43 / 10 / 5 / 33 |
| library/ontology/ontology.yaml | 15 / 4 / 2 / 11 |
| library/std/std.yaml | 11 / 3 / 1 / 8 |
| library/runtime/runtime.yaml | 9 / 1 / 2 / 7 |
| bootstrap/runtime/runtime.py | 8 / 0 / 1 / 7 |
| library/signature/signature.yaml | 5 / 0 / 0 / 5 |
| library/ja_basic/ja_basic.yaml | 3 / 3 / 0 / 1 |

残り 27 ファイルは、commit 1〜6、h は 0〜1。ファイルごとの数の分布（n=36）: commit は 最小 1・四分位 1 / 1 / 4.5・最大 367、h は 0 / 0 / 0（四分位）・最大 238。

1 commit が名指す h の数（追加 1）: 0 個 92、1 個 183、2 個 95、3 個 32、4 個 9、5 個 3、6 個 3、8 個 1、13 個 1、17 個 1。

`claims.yaml` を除くと、触る commit は 71（420 のうち）。そのうち触るファイルが 2 つ以上の commit は 42。`library` の YAML と `bootstrap/*.py` の両方を触る commit は 34、`library` の YAML だけは 24、`bootstrap/*.py` だけは 13（YAML だけの commit を含み、重なりの数え方は 34 + 24 + 13 = 71）。

理由（h）ごとの、触った場所の数（`claims.yaml` を除く。異なる h 241）: 0 個の場所 224、1 個 6、2 個 9、4 個 2。4 個の h は `h_base_verb_found_by_shape` と `h_domain_sep_by_lifting`。`claims.yaml` を含めると、場所の数の最大は 5（同じ 2 つの h）。d は 14 のうち、場所の数が最大の `d_cscl_closed_world` が 6 ファイル。

要素ごと（n=1,360）: 触った commit の数は、中央値 1・第 3 四分位 1・最大 28。変更が 2 commit 以上の要素 194。異なる h が 2 以上の要素 45（うち 44 は、`syntax.yaml` の `facts` 全体を 1 つの要素として数えたもの 1 つを除く）。異なる h が 1 以上の要素 73、h も d も無い要素 1,273。最大は `syntax.yaml` の `facts`（28 commit・h 7・d 1・理由不明 20）。

## 読めること
- commit の題に仮説を名指す commit（328）のうち、`claims.yaml` だけを触る commit が 310。台帳への追記が、理由の記録そのものになっている。
- 実装と `library` を触る 71 commit のうち、h を名指さない commit が多い（`syntax.yaml` 44 のうち 33、`type_checker.py` 43 のうち 33）。これらのファイルの理由の混在は、この資料では、名指された h のうち一部（`syntax.yaml` は 44 のうち 11 commit）だけが数えている。
- 理由 1 つが触るファイル数は、`claims.yaml` を除いて 0〜4。最大の 2 つ（4 場所）は、`library` と実装の両方にまたがる。
- 弱い根拠: h の数は、題の書き方の習慣に依存する（理由不明が全体 420 のうち 90、`syntax.yaml` で 44 のうち 33）。

## 限界
- 理由の水準が、commit の題に書かれた仮説識別子であることが限界であることを #263 で Lean を用いて証明する。

理由不明の commit を、題以外の資料から理由に結びつける作業は #263 で行う。

## 記録の場所
ブランチ `exp/change-reasons`、`experiments/change_reasons/`（`fetch.sh`、`run.py`、`results/changes.json`、`results/extra.json`、`results/results.md`）。
