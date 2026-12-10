# 実験AO: 軸の受理の規則の案を、保存済みの結果から軸ごとに評価する（issue #40、#39）

事前登録。この README と `run.py` が最初の commit。結果は後の commit（`results/`）に置く。**どの案が良いかの判定はしない（人が行う）。閾値は置かない。**
新しい計測はしない。AG・AK・AL・AM・AN の保存済みの結果（各ブランチの `results/*.json`）を、`git show` で読んで、下の案を機械的に当てるだけ。

## 調べたこと
軸 A を足すとき、受理（足してよい）とする規則の案を R1〜R5 と置き、HEAD（CMT）にある軸ごとに、各案が受理するかを表にする。案の間で結果が分かれる軸を、並べて見える形にする。

## 案（述語。軸 A について、受理なら ○、受理しないなら ×、データがなく評価できないなら —）
- **R1（構造の必要）**: AG 条件3 の組（軸 A の限定を全ノードから除くと、別だった2ノードが他の関係では区別できない2つの要素になる組）が1組以上ある。データ: AG `control_last_world` の `necessary_pairs`。
- **R2（検査器の検出のみ）**: 軸 A を外す（A を持つ概念を親の軸へ置き換える）と、検査器が落とさなくなる比較の組（反例の組。AL）が、既存の法則 `at_axis` の下で1組以上ある。データ: AL `al1.json` の `witness_pairs`。
- **R2s / R2b（候補の法則の下での R2）**: 同じ述語を、候補の法則 `at_axis_strict`（AM）、`at_axis_bearer`（AN）の下で評価する。これらは法則の案であり、HEAD の CMT には入っていない。データ: AM・AN の `AM3`。
- **R3（検出 ∧ 誤り）**: R2 の反例の組のうち、D3（種類と換算で定める「誤った比較」）で誤りとされる組が1組以上ある。換算なし（C0）と、換算あり（C1: days↔hours、dollar↔yen、euro↔yen）の2通りで評価する。反例の組がすべて D3 適用外の軸は、R3 では ×（誤りの組がない）とは言わず、— とする。
- **R4（R1 ∨ R3）**: R1 が ○、または R3（C1）が ○。
- **R5（併合の反例）**: 軸 A を、同じ種類の既存の軸 B に併合した世界（AL の事後の併合）で、反例の組が1組以上あり、そのうち D3 誤りが1組以上ある（C1）。0組なら × (B と同質とみなす)。併合の計測がない軸は —。

## 手順（run.py）
1. 上のデータを `git show origin/<branch>:<path>` で読む（ブランチ: `exp/ag-axis-acceptance-replay`、`exp/al-axis-detection-grid`、`exp/am-strict-axis-law`、`exp/an-axis-bearer-law`）。
2. 軸 count・ratio・order・yen・sai・cm・people・days・hours（AL の軸）と、事後の合成軸 dollar・euro（併合の計測だけ）について、案ごとの値と ○/×/— を出す。
3. `results/summary.json` と `results/results.md`（表）に書く。

## 限界（先に書く）
- 数は新しい計測ではなく、各実験の限界（D3 の種類表と換算は私が置いた。合成軸は事後。法則の案は HEAD にない）を引き継ぐ。
- AC（軸をノードにしたときの検出）と、別の世界での再現は、まだ行っていない。
- 案は網羅ではない。表で ○/× が分かれることは、どれが正しいことも意味しない。

## 手順の変更（結果を見たあと）
最初の run.py は、R1 の「必要の組」を AG の対照（最後の commit の世界）から読んだ。AG の `results.md` によると、軸を足した時点の世界（count・ratio・order は `a2a993b`、yen は `ac8ac33`、sai・cm・people・days・hours は `ec0cadb`）の値が、受理の判断の対象である（最後の世界では ratio・order が 0 になる）。そこで R1 は追加した時点の世界の値で評価し、最後の世界の値は併記する。最初の出力は `results/summary_first.json`、`results/table_first.md` に残す。
