# 限界の確認 #95〜#112: 軸の同質性（#39）の実験AA〜AF の限界

事前登録。この README と `Statements.lean`（命題は `sorry`）が最初の commit。証明は後の commit（`Proofs.lean`）。判定はしない（人が行う）。#107 は、この実験に含めない（`sig_classes` と `Twin` の同値は、分割の細分の繰り返しが最大の双模倣に一致する定理で、別の実験で扱う）。

## 確かめる限界
#39 のコメントの実験AA・AB・AC・AE・AF・AD（`exp/aa-axis-homogeneity`、`exp/ab-cmt-axis-census`、`exp/ac-axis-as-concept`、`exp/ae-axis-necessity-lean`、`exp/af-distinction-regress-lean`、`exp/ad-axis-yen-dollar`）の限界を、実験AF の `Sys`・`Twin`（最大の双模倣）と、軸のノードの小さなモデル（リテラル、軸、値の組）の上の命題として述べ、証明する。

- **#95**: `count` と `amount` が概念として同じ区別かの判断が、構造の外の情報に依ること。定義が同じ2つのノードは `Twin`。構造が決める判断（`Twin` で変わらない）は、この2つを分けない。意味の判断は、`Twin` で変わりうる。
- **#96**: 測定の対象が、構造の類であること。軸を除いたときの類の数の差が 0 でも、軸が違うために比べられない組がある。
- **#97**: 履歴の欠落が、軸のファイルの移動による見かけを含むこと。ファイルの移動で、パスごとの初出が、名前ごとの初出より遅くなる例。
- **#98**: 世界が、CMT の体系 1 つであること。同じ測定が、世界によって 0 にも 0 でなくもなる例。
- **#99**: `source` の書き方が、検査器が読む鍵の外の鍵であること。法則が読む鍵の外の鍵を替えても、法則の結果は変わらない。読む鍵なら変わりうる。
- **#100**: 統合の範囲が、`run.py` の計算に閉じること。2つの計算が、ある範囲で一致し、範囲の外で食い違う例。
- **#101**: 一致を見た対象が、1つの世界の3つの書き換えであること。同じ書き換えが、世界によって衝突を起こしたり起こさなかったりする例。
- **#102**: 担い手の範囲が、単位（円とドル）を除く概念であること。換算で値を写す同一視が、単位の担い手では衝突し、単位でない担い手では衝突しない例。
- **#103**: 値の対応づけが、2値の2通りであること。k 値の全単射の数（2、3、4 値で 2、6、24）と、全単射でない対応づけでの衝突。
- **#104**: 式の構成が、軸以外の自然数と軸の値であること。参照を足すと、リテラルと軸が同じノードが `Twin` でなくなる例。
- **#105**: 具体例が、AC の世界を3ノードに抽象したものであること。衝突は、世界にノードを足しても消えない。
- **#106**: Lean の主張と検査器の結果の一致が、同じ組が衝突することを並べた確認であること。衝突は、書き換えが世界の上で単射でないことと同値。
- **#108**: 取り込んだ法則が、`one_name` を除く集合であること。法則を足すと違反は増えるだけで、`one_name` だけが落とす世界がある。
- **#109**: 式の構成が、リテラルの形と参照であること。参照の並びの順序を見ると、順序を除いた比べと違う結果になる例。
- **#110**: 足した鍵（`unit`・`kind`・`convert`）が、検査器が読む鍵の外の鍵であり、`sig_classes_ax` の類で数えたこと。鍵を足すと類の数の例が変わること。
- **#111**: `kind` と換算の数が、リテラルであること。換算の相手を参照にすると、リテラルが同じ2つが `Twin` でなくなる例。
- **#112**: 円とドルを除く組が、日と時の組であること。自己同型で写る組の `Twin` は同じ。自己同型がない組は別。

## 用語
- **`Twin`**: 実験AF の最大の双模倣（同じリテラル、同じ参照の数、同じ位置の参照が `Twin`）。
- **衝突**: 書き換えの前に違う2つのノードが、書き換えのあとに同じになること。
- **自己同型**: リテラルと参照を保つノードの置き換え。

## 命題（`Statements.lean`）
#95: `same_def_twin`、`structural_judgment_same`、`meaning_not_structural`。#96: `class_measure_misses_effect`。#97: `move_shifts_first_seen`。#98: `measure_world_dependent`。#99: `unread_key_irrelevant`、`read_key_can_matter`。#100: `scope_closed`。#101: `rewrite_world_dependent`。#102: `identify_unit_collides`、`identify_nonunit_no_collide`。#103: `bijections_count`、`noninjective_collides`。#104: `refs_separate`。#105: `collides_mono`。#106: `collides_iff_not_injOn`。#108: `violations_mono`、`one_name_only_violation`。#109: `positional_vs_unordered`。#110: `extra_key_changes_classes`。#111: `conv_ref_vs_literal`。#112: `twin_preserved_by_automorphism`、`no_automorphism_pair_differs`。

## 限界（先に書く）
- 命題は、ノードを（リテラル、軸、値）の組、または `Sys`（リテラルと参照の列）に抽象したもの。実際のノードの式（`mod`、`extends` など）、検査器の `sig_classes`・`sig_classes_ax`、CMT の体系との対応は、#42 で扱う。

## 使い方
```
/root/.elan/bin/lean experiments/lim95_112_axis/Statements.lean   # sorry の警告が出る
/root/.elan/bin/lean experiments/lim95_112_axis/Proofs.lean       # 通る
```
