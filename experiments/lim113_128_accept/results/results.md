# 限界の確認 #113〜#128 結果: 軸の追加の受理の実験AG〜AO（#40）の限界

判定はしない（人が行う）。事前登録は README（最初の commit）。

## 調べたこと
#40 のコメントの実験AK・AL・AM・AN・AO の限界16個それぞれについて、範囲の内側の結果と、範囲の外側で結果が変わりうること（または、法則を足すと違反が増えるだけであること）が、概念を（軸、kind）の組、検出の法則を述語とした小さなモデルの上で、Lean の命題として成り立つか。

## 世界の作り方・資料
概念を（軸、kind）の組、D3 を kind と換算の関係の述語、D1 を軸の比較、検出の法則を鍵を読む述語、候補の法則を `at` の指定（軸、個数の限定か）の述語、案を真偽表として、Lean に書いた（`Statements.lean`）。#40 のコメントの実験AK〜AO の記述と照らした。

## 規模
Lean の定義 12、命題 16（`Proofs.lean`、`sorry` なし）。

## 語ごとの答え
| 限界 | 命題 | 内容 | 依存する公理 |
|---|---|---|---|
| #113 | `d3_none_of_nonbearer` | 軸を持たない概念を含む組に、D3 は値を返さない | propext |
| #114 | `consensus_not_truth` | 定義案すべてが誤りとする組を、誤りでないとする基準が作れる | なし |
| #115 | `d2_misses_d3_pair` | D3 が誤りとし、`V` に出ない組がある例 | propext |
| #116 | `d3_depends_on_kind_assignment` | 軸の割り当てが同じで、kind の割り当てで D3 の結果が変わる例 | propext |
| #117 | `d1_flags_nonunit_pair` | D1 が違反とし、D3 は値を返さない組がある例 | propext |
| #118 | `law_ignores_cmp_key` | 法則が読まない鍵（`cmp`）を替えても、結果は変わらない | propext |
| #119 | `counterexamples_depend_on_counterfactual` | 反事実の作り方で、反例の組が変わる例 | なし |
| #120 | `one_stage_not_trend` | 1段の観察が、他の段の結果を決めない例 | propext |
| #121 | `merge_with_synthetic_not_decided` | 合成の概念を含む併合の結果は、含まない併合の結果を決めない例 | なし |
| #122 | `candidate_laws_differ` | 別の形の候補の法則が、別の組を検出する例 | なし |
| #123 | `strict_flags_count_limit` | 個数の限定を軸の指定として読む法則は、軸を持たない概念への個数の限定を落とす例 | なし |
| #124 | `exempt_count_limit_accepts` | 個数の限定を除外する法則は、個数の限定を落とさない | propext |
| #125 | `posthoc_axis_not_decided` | 履歴にない軸の結果は、履歴の軸の結果を決めない例 | propext、Quot.sound |
| #126 | `added_law_only_violation` | 法則を足すと、違反は増えるだけで、足した法則だけが落とす組がある | propext |
| #127 | `proposals_not_exhaustive` | 3つの特徴の真偽表（8行）の数は 256 で、挙げた案 5 つより多い | なし |
| #128 | `at_reads_axes_section_only` | `at` で引く検査は、`axes` 節の軸だけを返し、ノード・個体を返さない | propext |

注: 依存する公理は `#print axioms` の出力による。`proposals_not_exhaustive` は `decide +kernel`（カーネルの評価）で示し、`native_decide` の公理（`Lean.ofReduceBool`）は使わない。

反例を作った命題、判定できなかった命題は、なし。

## 読めること
- D3 は軸を持つ概念の組にだけ値を返す。D1 は軸を持たない概念を含む組も違反に置くので、D1 が違反とし D3 が値を返さない組がある。
- D2（`V` に出る組）と D3 は、同じ組を誤りとは限らない。kind の割り当てを替えると、D3 の誤りの組が変わる。
- 検出の法則が読む鍵の外の鍵（`cmp`）は、結果を変えない。
- 反事実の作り方、履歴の段、併合の合成、事後の軸は、それぞれ、範囲の外の結果を決めない。
- 候補の法則は、個数の限定の扱いで別の組を検出する。法則を足すと、違反は増えるだけである。
- 案の数は、特徴3つの真偽表で 256。挙げた案は5つである。

## 限界
- 命題が、概念を（軸、kind）の組、検出の法則を述語、案を真偽表に抽象したものの上であることが限界であることを #42 で Lean を用いて証明する。

## 記録の場所
ブランチ `exp/lim113-128-accept`、`experiments/lim113_128_accept/`（README、Statements.lean、Proofs.lean、results/results.md）。
