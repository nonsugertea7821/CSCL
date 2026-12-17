# 結果: 法則の領域を、参照する語の領域から導く（2026-12-17）

**調べたこと**: 法則 218 本について、参照する語の領域をすべて見る領域のうち最下のもの（「最下の領域」。定義は README）が、実際の領域（`law_domain`）と一致するか。

**世界の作り方・資料**: 型検査器の `build()` が作る体系（領域 7 つ: signature・ontology・syntax・runtime・std・ja_basic・en_basic。`uses` の辺 8 本）と、`law_domain` の 218 件。実行は `python3 -I experiments/placement_by_law/run.py`。参照する語は、法則の assume・derive・require・govern の原子の `is`・`from`・`to` の値から、ノード・基礎の関係・軸・法則が導く関係名に解決できるもの（手順の変更の記録は README 追加 1。4 回目が結果）。

**規模**: 法則 218 本。解決した語の領域数は、法則ごとに 1〜3。

**法則ごとの答え**（実際の領域ごと）:

| 実際の領域 | 一致 | 実際が最下より上 | 最下が複数 | 該当なし |
|---|---|---|---|---|
| ontology | 8 | 0 | 0 | 0 |
| syntax | 168 | 5 | 0 | 0 |
| runtime | 5 | 0 | 0 | 0 |
| std | 32 | 0 | 0 | 0 |
| 計 | 213 | 5 | 0 | 0 |

`layered`（参照する語の領域を、実際の領域が見る）が成り立つ法則: 218 本中 218 本。

**実際が最下より上の 5 本**: `above_asymmetric`・`above_transitive`（基礎の関係 `above` だけを参照。最下は ontology、実際は syntax）、`one_spelling`・`one_structure`・`world_unique`（`r_written`・`sig_class`・`presume` という、型検査器が `syntax_facts()` で与える関係を参照。これらの関係はどの領域にも宣言がなく、解決されない語に数えた。最下は ontology、実際は syntax）。

**読めること**:
- 法則 218 本のうち 213 本は、実際の領域が、参照する語から導ける最下の領域と一致した。
- 一致しない 5 本のうち 3 本は、領域に宣言のない関係（型検査器が与える関係）を参照している。この関係に領域を与えれば、その分の最下の領域が変わる。
- 領域の数は 7、`uses` の辺は 8 本。ja_basic と en_basic の間の `uses` の辺は 0 本（互いの語を見る領域の組の数が 0）。

**Lean**（`lean/Domains.lean`、Mathlib なし、`decide`）: ja_basic（5）と en_basic（6）の両方の語を参照する法則を置ける領域の数が 0 であること（`no_host_ja_en`）を証明した。領域 bilingual（5・6 を使う）を足すと、置ける領域がちょうど 1 つ（bilingual）になること（`one_host_with_bilingual`）も証明した。`uses` の辺の一覧が、`O["domains"]` のデータと一致することは、`run.py` が確かめた（`uses_edges_match_Domains_lean: true`）。

**限界**:
- ja_basic と en_basic の両方の語を参照する法則を置ける領域の数（0）が限界であることを #261 で Lean を用いて証明した。

突破口: 両方を使う領域 bilingual を足すと、置ける領域がちょうど 1 つになる（`one_host_with_bilingual`）。

**次の作業**（実行すれば結果が出る作業なので、限界の欄に置かない）: 型検査器が与える関係（`r_written`・`sig_class`・`presume`・`part_from` など）に、領域を与える形を作って再計算する。宣言の文（`include(R, S)` など）を、同じ手順で置く領域を導く。

**記録の場所**: ブランチ `exp/placement-by-law`、`experiments/placement_by_law/`（`README.md`、`run.py`、`lean/Domains.lean`、`results/placement.json`・`placement_run1〜3.json`）。
