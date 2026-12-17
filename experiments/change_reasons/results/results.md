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

# 結果 2: 理由不明の commit を、観察の識別子・exp/ のファイル・隣の commit から結びつけた（#263 の 1）
2026-12-17。手順は README の追加 2（commit bede1e6）。スクリプトは `run_263.py`、記録は `results/linked.json`。

## 調べたこと
結果 1 で理由不明だった commit（題・本文に `h_`・`d_` がない 90 commit）に、題以外の資料から理由が付くか。付けたとき、ファイルごと・要素ごとの異なる理由の数が、結果 1 からどう変わるか。結びつけの規則は 3 つで、別々に数えた。R1: 題・本文の観察の識別子 `sys_…`（`h_`・`d_` に加える）。R2: その commit が `exp/experiments/` に足したファイル名の `sys_…`。R3: 時刻順の直前・直後の commit（パスを問わず）のうち、R1 の理由を持つ最初のもの。

## 資料
CMT の `git log --no-merges -- cscl` の 420 commit（結果 1 と同じ母集団）。`git log --no-merges` の全履歴で `cscl/` の下のファイルを触る commit は 433 で、差の 13 commit は、`git log -- cscl` の履歴の単純化で外れた側枝の commit。題は「フォルダを言語と実験に分ける」「公理以外を std へ移す」「仮説を claims から exp に移す」「登録: h_…」などで、ファイルの移動と仮説の登録の記録。事前登録の母集団に従い、13 commit は母集団の外に置いた（数えた commit は 420）。

## 規模
- `h_`・`d_` を持たない commit 90。そのうち `claims.yaml` を除く（実装と `library` を触る）commit は 52。
- `h_`・`d_`・`sys_` のどれかを題・本文に持つ commit は 357。

## 結果
理由不明 90 commit のうち、理由が付く commit の数。

| 規則 | 90 commit のうち | うち `claims.yaml` を除く 52 のうち |
|---|---|---|
| R1（題・本文の `sys_…`） | 27 | （R1・R2 を合わせた数だけ記録） |
| R2（同じ commit の `exp/` のファイル名） | 39 | （同上） |
| R1 または R2 | 44 | 13 |
| R1・R2 のどちらでも理由が空 | 46 | 39 |

R3（R1・R2 で理由が付かない 46 commit に、隣の commit の理由を当てる）。直前・直後とも、46 commit のすべてに R1 の理由を持つ隣がある。

| | 隣までの間隔（分） | 間にある commit の数 |
|---|---|---|
| R3 前（四分位 最小・q1・中央・q3・最大） | 0.4・4.3・9.4・29.5・1,649 | 0・0・1・6.5・108 |
| R3 後 | 0.2・2.4・10.0・46.3・176 | 0・0・0・3.2・55 |

R3 前と R3 後の理由の集合が共有する識別子を持つ commit は、46 のうち 13、集合が一致する commit は 7。

R1+R2 の理由（h・d・sys）で数え直した、`claims.yaml` を除くファイルごとの数（括弧は「触った commit の数 / 異なる理由の数（h・d・sys の内訳）/ 理由が空の commit の数」）。

| ファイル | 数 |
|---|---|
| bootstrap/type_checker/type_checker.py | 43 / 31（10・5・16）/ 25 |
| library/syntax/syntax.yaml | 44 / 29（10・1・18）/ 23 |
| library/ontology/ontology.yaml | 15 / 11（4・2・5）/ 8 |
| library/runtime/runtime.yaml | 9 / 6（1・2・3）/ 4 |
| library/std/std.yaml | 11 / 5（3・1・1）/ 7 |
| library/ja_basic/ja_basic.yaml | 3 / 3（3・0・0）/ 1 |
| bootstrap/runtime/runtime.py | 8 / 2（0・1・1）/ 6 |
| library/signature/signature.yaml | 5 / 2（0・0・2）/ 3 |

結果 1 の h・d だけの数は、`type_checker.py` が h 10・d 5、`syntax.yaml` が h 10・d 1、理由が空の commit が 33・33。

`claims.yaml` を除く 71 commit のうち、R1・R2 で理由が空の commit は 39。

理由ごとの、触った場所の数（ファイル、`claims.yaml` を除く。h 241、d 14、sys 185）: sys は 0 個の場所 165、1 個 6、2 個 11、4 個 3、7 個 1（`sys_confusion`）。h は 0 個 224、1 個 6、2 個 9、4 個 2（結果 1 と同じ）。d は 0 個 8、1 個 3、2 個 2、5 個 1（`d_cscl_closed_world`）。

要素ごと（n=1,360）: 理由が 0 の要素 1,196、1 以上 164、2 以上 114。結果 1 の h だけでは、h が 1 以上の要素 73、2 以上 45。理由の数の分布: 0 が 1,196、1 が 50、2 が 78、3 が 28、4 が 4、5 が 3、18 が 1（`syntax.yaml` の `facts` 全体）。上位は `ontology.yaml` の `referrer`・`agreeing`・`agreed`（commit 2、理由 5）、`syntax.yaml` の `deep_end`・`r_deep_end`・`shallow_ends`・`r_shallow`（commit 1、理由 4。sys 4）。

## 読めること
- R1 と R2 で、理由不明 90 commit のうち 44 に理由が付き、`claims.yaml` を除く 52 のうち付いたのは 13。残る 39 は、設計判断の文だけを題に持ち、識別子も、`exp/` に足すファイルも持たない commit。
- 観察の識別子を足すと、`type_checker.py`・`syntax.yaml` の異なる理由の数は、15（h＋d）・11 から 31・29 に増える。sys の理由は、結果 1 の h・d より、これらのファイルに多く現れる。
- 要素 1 つに 1 つの commit が 4 つの異なる観察の識別子を持つ例（`deep_end` など）があり、1 commit が複数の観察を名指す。
- 弱い根拠: R3 は、直前・直後の commit の理由が一致するのが 46 のうち 7。隣の commit は、別の関心の commit でありうる。間隔の中央値は約 10 分（直前 9.4、直後 10.0）。
- 弱い根拠: R2 は `exp/` に足されたファイルの名前の一致で、変更の理由そのものとは別の水準。

## 限界
- 理由の水準が、題・本文の識別子、同じ commit の `exp/` のファイル名であることが限界であることを #263 で Lean を用いて証明する。

## 記録の場所
ブランチ `exp/change-reasons`、`experiments/change_reasons/`（`run_263.py`、`results/linked.json`、`results/results.md`）。

# 結果 3: 隣の commit の規則（R3）を、理由が分かっている commit で試した（#263 の 2）
2026-12-17。手順は README の追加 3。スクリプトは `run_263b.py`、記録は `results/r3_check.json`。

## 訂正（結果 2 の限界の欄）
結果 2 の限界の欄に置いた「R1・R2 で理由が空の commit が 39」は、限界でなく、R3 の当たり方を試せば動かせる課題だった。限界を書く目的は、「限界でない、こうすれば可能」の見落としを避けることなので、欄から外し、この結果 3 で実行した。結果 2 の文は、この節に訂正を残して外した。

## 調べたこと
R3（隣の commit の理由を当てる規則）が、理由が分かっている commit で、自分の理由を当てるか。理由不明の 39 commit に当てはめられる範囲は何件か。

## 資料
- 検証の母集団: `cscl/` を触る 420 commit のうち、R1・R2 の理由（`sys_`・`h_`・`d_`）を持ち、`claims.yaml` 以外のファイルを触る 32 commit。自分の識別子を伏せ、全履歴で時刻順の直前・直後の最初の（R1 の理由を持つ）commit を取り、自分の理由と識別子を 1 つ以上共有するかを数えた。
- 規模は 32 と小さい。

## 結果
| 規則 | 当たった commit（32 のうち） |
|---|---|
| R3 前（直前の隣） | 20 |
| R3 後（直後の隣） | 12 |
| 前後のどちらか | 26 |
| 前後の両方 | 6 |
| 前後のどちらも外れ | 6 |

隣までの間隔（分）の四分位ごとの当たり（当たった数 / commit の数）。

| 区間 | R3 前 | R3 後 |
|---|---|---|
| 最小の四分位 | ≤1.9: 6 / 9 | ≤1.4: 5 / 8 |
| 2 番目 | 1.9〜4.0: 5 / 7 | 1.4〜4.1: 5 / 8 |
| 3 番目 | 4.0〜8.0: 7 / 8 | 4.1〜12.6: 2 / 8 |
| 最大の四分位 | >8.0: 2 / 8 | >12.6: 0 / 8 |

隣の commit の題の型ごとの当たり: 直前は「その他」19 / 29、「観察の手順を登録」1 / 2、「exp:」0 / 1。直後は「その他」12 / 28、「観察の手順を登録」0 / 3、「exp:」0 / 1。

理由不明（`h_`・`d_`・`sys_` なし、`claims.yaml` 以外を触る）39 commit への当てはめ。直前の隣までの間隔を、上の四分位の境界（1.9・4.0・8.0 分）で分けた commit の数: ≤1.9 が 5、1.9〜4.0 が 2、4.0〜8.0 が 7、8.0 超が 25。

## 読めること
- 直前の隣の規則は 32 のうち 20、直後は 12 で、直前のほうが当たる。直前の隣までの間隔が 8 分以下の 24 commit では 18 当たり、8 分を超える 8 commit では 2 当たり。
- 39 commit のうち 14 は、直前の隣までの間隔が 8 分以下で、この区間の当たりは 24 のうち 18。残る 25 は、当たりが 8 のうち 2 の区間にある。
- 弱い根拠: 検証の母集団 32 は、自分に識別子があった commit なので、識別子の連なった作業の中の commit に偏る可能性がある。理由不明の commit の当たりは、これより低い可能性がある。

## 限界
- 理由の水準が、題・本文の識別子、同じ commit の `exp/` のファイル名であることが限界であることを #263 で Lean を用いて証明する。

次の作業: 直前の隣までの間隔が 8 分を超える 25 commit に当たる、別の規則（commit が変えた要素の名前が、理由を持つ他の commit の題・本文に現れるか）を、同じ検証で試す。

## 記録の場所
ブランチ `exp/change-reasons`、`experiments/change_reasons/`（`run_263b.py`、`results/r3_check.json`、`results/results.md`）。
