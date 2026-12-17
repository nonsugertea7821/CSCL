# 結果 1: 変更の対応表 `affects` を法則から取り出す 3 つの形と、ker の類

## 調べたこと
`Kernel.lean`（`exp/change-footprint`）の ker（同じ変更を受けるノードの同値）が、現在のライブラリの法則 439 本で、どう類に分かれるかを数えた。変更の種類を、(a) 関係名、(b) 関係の宣言があるライブラリ領域、の 2 水準で置き、`affects` の取り出し方を、頭の関係（H）・前提の関係（B）・両方（HB）の 3 形で比べた。

## 世界の作り方・資料
`cscl/library/*/*.yaml`（origin/main）の `law_rule` 439 本（ontology 8、std 32、structure 226、syntax 173）。各法則の `v_assume`（前提）・`v_derive`・`v_require`（頭）の文から関係名を集めた（`run.py`。位置・変数の名前 `from`・`to`・`new`・`neg` は除外）。(b) の宣言元は、`nodes`・`individuals`・`base` の名前から（`run2.py`）。

## 規模
法則 439、関係名 268。(b) で、複数の領域に宣言がある名前は `same` の 1 つ（signature と ontology）。宣言がない名前は 0。

## 語ごとの答え
(a) 変更の種類 = 関係名（法則 439 本のうち、類の数）:

| 形 | 類の数 | 最大の類 | 中央値 | 1 本だけの類 | 領域をまたぐ類 |
|---|---|---|---|---|---|
| H（頭） | 218 | 13 | 2 | 96 | 4 |
| B（前提） | 330 | 11 | 1 | 253 | 3 |
| HB（両方） | 388 | 4 | 1 | 344 | 0 |

H・B・HB の ker は、どの 2 つの間にも、一方が他方の細分である関係が成り立たない（`refines` の 6 組すべて false）。

(b) 変更の種類 = 関係の宣言元の領域（類の数。括弧は、領域ごとの類の数）:

| 形 | 類の数 | 大きい類の大きさ | ontology（8 本） | std（32 本） | structure（226 本） | syntax（173 本） |
|---|---|---|---|---|---|---|
| H | 6 | 225、167、23、13、10、1 | 2 | 3 | 2 | 4 |
| B | 10 | 224、155、16、12、11、… | 2 | 3 | 2 | 5 |
| HB | 10 | 223、136、26、21、14、… | 2 | 3 | 2 | 4 |

形 H の類（宣言元の領域の集合: 法則の数）: structure 225、syntax 167、std 23、ontology と signature 13、ontology 10、ontology・signature・syntax 1。
形 HB の類: structure 223、syntax 136、std と syntax 26、ontology と syntax 21、ontology・signature・syntax 14、ontology 7、std 4、ontology・signature 3、ontology・signature・structure 3、ontology・signature・std 2。

## 読めること
- **確かめたこと**: 変更の種類を関係名にすると、ker の類は法則の数に近づく（HB で 439 本が 388 類。1 本だけの類が 344）。この水準の ker は、ドメインのまとまりを与えない。
- **確かめたこと**: 変更の種類を宣言元の領域にすると、ker の類は 6〜10 に減る。大きい類は、structure（約 223〜225 本）と syntax（136〜167 本）の法則で、領域のファイルの区切りと近い。
- **確かめたこと**: 現在の領域のファイルは、(b) の ker では、複数の類を含む。syntax の 173 本は 4〜5 類に、std の 32 本は 3 類に分かれる。syntax の法則のうち、頭が ontology・signature の関係だけの法則が 13 本ある（形 H）。
- **確かめたこと**: 形 H・B・HB の ker は、どれも他の細分でない。`affects` の取り出し方で、区切りが変わる。
- **私の読み**: 「この変更は、この類の全体にだけ及ぶ」という定理（T-K2）の形で言えるドメインは、変更の種類の粒度に決まる。粒度は、(a) の関係名と (b) の宣言元領域の間にある（例: `extends` の部分木で関係を束ねる）。この中間の粒度は、まだ置いていない。
- **私の読み**: (b) の `same`（signature と ontology に宣言）は、signature が基礎の関係を持つ（人の直観）ことと、ontology の `same` ノードの位置づけが、2 つの宣言元に分かれていることの現れと読める。

## 限界
変更の種類の粒度 2 水準（関係名と宣言元の領域）のあいだの水準が限界であることを #267 で Lean を用いて証明する。

## 記録の場所
ブランチ `exp/affects-from-laws`、`experiments/affects_from_laws/`（`README.md`、`run.py`、`run2.py`、`results/affects.json`、`results/affects2.json`、`results/results.md`）。
