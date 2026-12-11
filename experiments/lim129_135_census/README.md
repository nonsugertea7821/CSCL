# 限界の確認 #129〜#135: 公理の独立性の census（#41）の限界

事前登録。この README と `Statements.lean`（命題は `sorry`）が最初の commit。証明は後の commit（`Proofs.lean`）。判定はしない（人が行う）。

## 確かめる限界
#41 のコメント（7587084643、7598039014、7600027381）の限界7個を、世界・法則・文章の小さなモデルの上の命題として述べ、証明する。各限界について、範囲の内側の結果と、範囲の外側で結果が変わりうる例（範囲が限界であること）を示す。

- **#129**: 調べた範囲が、AE・AF・AL3 の定理であること。法則を前提に持つ定理は、法則を持たない一般の定理と、主張の範囲が違う（法則を満たさない世界で偽になる命題が、法則のもとでは定理になる）。`law_premise_changes_theorem`。
- **#130**: 公理依存の調べ方が、`#print axioms` の出力であること。法則を `axiom` として置いた定理は、`#print axioms` にその公理が出る。法則を前提（仮定）として持つ定理は、出ない。`axiom_vs_premise`。`#print axioms` の出力は、`Proofs.lean` の `#guard_msgs` で確かめる。
- **#131**: 法則の評価が、検査器の閉世界の読みであること。閉じた世界で成り立たない法則が、その世界を拡張した世界で成り立つ。`closed_vs_extension`。
- **#132**: `layered` の結果が、`zz.` のノードの配置の効果を含むこと。ノードと辺を足すと、`layered` が成り立つ世界が成り立たなくなる。成り立たない世界は、足しても成り立たない。`zz_changes_layered`、`violation_persists`。
- **#133**: 言及の数え方が、識別子での検索であること。識別子が出るが法則を指さない文と、識別子が出ないが法則を指す文がある。`search_count_misses`、`search_count_false_positive`。
- **#134**: 言及があることと、理由の記述があることの区別が、文を読む人の判断に依ること。「理由の記述は言及を含む」を満たす読み手が複数あり、言及のある文で結果が分かれる。`reader_underdetermined`、`no_mention_no_reason`。
- **#135**: 法則の `display` が理由を兼ねる場合の数え方が、識別子での検索に依ること。理由の中身が同じで、識別子の綴りが `display` にあるかないかで、数が変わる。`display_count_depends_on_spelling`。

## 限界（先に書く）
- 命題は、世界を辺の並び、法則を述語、文章を（語の列、指す法則）の組に抽象したもの。検査器の `check_laws`、`layered`、ADR の文章との対応は、#42 で扱う。

## 使い方
```
/root/.elan/bin/lean experiments/lim129_135_census/Statements.lean   # sorry の警告が出る
/root/.elan/bin/lean experiments/lim129_135_census/Proofs.lean       # 通る
```
