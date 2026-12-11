# 限界の確認 #129〜#135 結果: 公理の独立性の census（#41）の限界

判定はしない（人が行う）。事前登録は README（最初の commit）。

## 調べたこと
#41 のコメントの限界7個それぞれについて、範囲の内側の結果と、範囲の外側で結果が変わりうることが、世界・法則・文章の小さなモデルの上で、Lean の命題として成り立つか。

## 世界の作り方・資料
世界を（数、数）の組または辺の並び、法則を述語、文章を（語、指す法則）の列、読み手を文から真偽への関数として、Lean に書いた（`Statements.lean`）。#41 のコメントの記述と照らした。

## 規模
Lean の定義 11、命題 12（`Proofs.lean`、`sorry` なし。`axiom` は `lawAx` の1つ）。

## 語ごとの答え
| 限界 | 命題 | 内容 | 依存する公理 |
|---|---|---|---|
| #129 | `law_premise_changes_theorem` | 法則を満たす世界では成り立ち、すべての世界では成り立たない命題がある | propext、Classical.choice、Quot.sound |
| #130 | `via_axiom` | 法則を `axiom` として置いた定理は、`#print axioms` に `lawAx` が出る | propext、lawAx、Quot.sound |
| #130 | `via_premise` | 法則を前提として持つ定理は、`#print axioms` に法則が出ない | propext、Quot.sound |
| #130 | `axiom_vs_premise` | 同じ命題が、2通りの形で証明できる | propext、lawAx、Quot.sound |
| #131 | `closed_vs_extension` | 閉じた世界で成り立たない法則が、拡張した世界で成り立つ例 | propext、Quot.sound |
| #132 | `zz_changes_layered` | ノードと辺を足すと、`layered` が成り立たなくなる例 | propext、Quot.sound |
| #132 | `violation_persists` | `layered` が成り立たない世界は、足しても成り立たない | なし |
| #133 | `search_count_misses` | 識別子が出ないが法則を指す文がある例（検索の数 < 指す数） | なし |
| #133 | `search_count_false_positive` | 識別子が出るが法則を指さない文がある例（指す数 < 検索の数） | なし |
| #134 | `reader_underdetermined` | 「理由の記述は言及を含む」を満たす読み手が2つあり、言及のある文で結果が分かれる例 | propext |
| #134 | `no_mention_no_reason` | 言及のない文は、どの読み手でも理由の記述でない | なし |
| #135 | `display_count_depends_on_spelling` | 理由の中身が同じで、`display` の綴りで数が変わる例 | なし |

注: `lawAx` は、#130 の説明のために置いた `axiom`（`∀ n, n = 0`）で、`via_axiom` と `axiom_vs_premise` だけが使う。`#print axioms` の出力は、`Proofs.lean` の `#guard_msgs` で一致を確かめた。

反例を作った命題、判定できなかった命題は、なし。

## 読めること
- 法則を前提に持つ定理は、法則を満たす世界についての主張で、法則を持たない一般の定理と範囲が違う。
- `#print axioms` は、`axiom` として置いた法則を出し、前提として持つ法則を出さない。
- 閉じた世界で評価した法則の結果は、世界を拡張すると変わる。
- 足したノードと辺で、`layered` が成り立たなくなる。成り立たない世界は、足しても成り立たない。
- 識別子での検索の数は、指す数と、どちら向きにも違いうる。
- 「理由の記述」の区別は、言及の有無からは決まらない。

## 限界
- 命題が、世界を辺の並び、法則を述語、文章を（語、指す法則）の列に抽象したものの上であることが限界であることを #42 で Lean を用いて証明する。

## 記録の場所
ブランチ `exp/lim129-135-census`、`experiments/lim129_135_census/`（README、Statements.lean、Proofs.lean、results/results.md）。
