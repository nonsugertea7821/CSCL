# 実験AK: 「誤った比較」の定義案が、何を違反に置くか（issue #40、#39）

事前登録。この README と `run.py` が最初の commit。結果は後の commit（`results/`）に置く。判定はしない（人が行う）。閾値は置かない。

## 調べたこと
「誤った比較」の定義案3つ（D1 軸の同一性、D2 含意、D3 次元と換算）が、同じ対象の上で、どの組を違反に置くか。3つの違反の集合が、一致するところと、ずれるところを並べる。

## 定義案（違反の述語）
対象は、量の概念（ノードのうち、値の軸 `axis:` を持つもの）の、順序つきの組 (x, y)、x ≠ y。
- **D1（軸の同一性）**: x と y の値の軸が、同じでも、上位・下位でもない（`extends` の連鎖で結ばれない）。
- **D2（含意）**: CMT の含意の読みの違反 `V`（`specific` の違反。`r_candidate` の組 (x, y) で、y の累積した式が x の含意の中にあるのに、x の累積した式に入っていない）に (x, y) が入る。実際に観察された組。
- **D3（次元と換算）**: x と y の量の種類（kind）が違う、または、kind が同じで値の軸が違い、換算の連鎖で結ばれない。kind は、単位の軸ごとの表（yen・dollar・euro は money、sai は age、cm は length、people は persons、days・hours は duration）を、概念の「いまの軸」から引く。換算は、変種ごとに置く（C0: なし、C1: days → hours 24、dollar → yen 150、euro → yen 150）。

## 資料
CMT（`/home/user/cmt`）の2つの状態。
- **S0（前）**: `ec0cadb^`（単位の軸を足す前。軸は count・amount・text・truth・ratio・order・yen）。
- **S1（現在）**: HEAD（軸 12）。
D2 の `V`: S0 は、CMT の記録（`exp/experiments/results/sys_unit_axis_before.json`、V 7 組）を使う。S1 は、CMT の複製に `type_checker.build()` を走らせ、`sys_unit_axis.py` と同じ式で計算する。
追加の合成: S1 に、`money` の複製 `money_usd`（軸 dollar）、`money_eur`（軸 euro）を足した世界（実験AD の W2 と同じ）。D2 の `V` は、この世界では計算しない（D1 と D3 だけ）。

## 手順（run.py）
1. 各状態で、YAML（`exp/src/*.yaml`、`cscl/library/**/*.yaml`）から、軸（`axes:`）と、`axis:` を持つ量の概念を取る。
2. 量の概念の全ての順序つきの組で、D1・D3（C0・C1）の述語を計算する。D2 は、`V` の組のうち、両端が量の概念の組を取る。両端のどちらかが量の概念でない `V` の組は、「対象の外」として数と名前を記録する。
3. 数える: 組の数、D1・D2・D3 それぞれが違反に置く組の数、3つの集合の和集合の各部分（D1 だけ、D1 と D3 だけ、…）の数と、各部分の組の名前（最初の 12 組まで）。

## 測る量
状態（S0、S1、S1＋合成）×換算の変種（C0、C1）ごとに、上の数。

## 限界（先に書く）
- kind の表は、単位の軸から引く外から入れた情報。S0 では、年齢（歳）と身長（センチ）が同じ軸 amount にあるため、概念のいまの軸（S1 の軸）から kind を引く（S0 の世界に、S1 の知識を持ち込んでいる）。
- 換算は、置いた数をそのまま使う（変動、双方向の整合は扱わない）。
- D2 は、観察された `V` だけ。`V` に出ない誤りは、D2 には見えない。
- 量の概念だけの組。ontology の軸の概念（count など）は、`axis:` を持つものだけが入る。

## 使い方
```
python3 -I experiments/ak_comparison_violation_sets/run.py [CMT のルート]
```
