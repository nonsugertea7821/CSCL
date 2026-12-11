# 限界の確認 #66・#67・#68: 実験AZ の動詞、使う側の概念の形、換算の矛盾

事前登録。この README と `Statements.lean`（命題は `sorry`）が最初の commit。証明は後の commit（`Proofs.lean`）。判定はしない（人が行う）。

## 確かめる限界
- **#66**: 軸の個体の事実に使う動詞が、`v_refer`・`v_depend`・`v_measure` の3つであること。動詞の位置の型（continuant / occurrent / どちらでも）が、検査の通過を決めること（動詞の名前でなく）を、動詞の数に依らない命題として、Lean で述べ、証明する。
- **#67**: 使う側の概念の形が、実験AD の金額（`money`）と同じ1つの形であること。使う側の書き方 5 つ（`axis`・`val`・`cmp`・`at`・`with`）と、軸の要素の形 3 つ（`axes` 節、ノード、個体）の組の通過が、使う側の書き方と軸の要素の形だけで決まり、概念の他の部分（`mod` の動詞、`extends` の上位）に依らないことを、Lean で述べ、証明する。
- **#68**: 換算の矛盾の検出が、個体あたり同じ関係名の事実は1つという制約に依ること。検出が、事実の数（主語・動詞が同じ事実の数）で決まり、比の値に依らないことを、Lean で述べ、証明する。

## 用語
- **位置の型**: 動詞の始点・終点が受け入れる個体の型。continuant（継続体）、occurrent（出来事）、どちらも受け入れる any の3つで抽象した。
- **主語**: 動詞の事実が、どの個体についての事実として読まれるか（#62・#63 の README の定義と同じ）。

## 資料
実験AZ（`exp/az-axis-individual-usage`）、実験AX（`exp/ax-kind-in-language`）、実験B（`exp/ax-axis-node-usage`）の結果。検査器 `cscl/bootstrap/type_checker/type_checker.py`（事実を読む部分、`axis:`・`with:` の名前の引き方）。

## 命題（`Statements.lean`）
#66:
1. `passes_iff_positions`: 軸の個体の事実の通過は、動詞の2つの位置の型と、2つの個体の型だけで決まる。
2. `occurrent_position_fails`: 動詞のどちらかの位置が occurrent なら、continuant の個体2つの事実は通らない。
3. `continuant_verbs_pass`: 両方の位置が continuant か any の動詞なら、通る。
4. `passing_count`: 動詞の任意の列で、通る動詞の数は、位置が occurrent でない動詞の数に等しい。

#67:
5. `usage_table`: 使う側 5 つ × 軸の要素の形 3 つの 15 通りの通過が、実験B の表（`axis`・`val`・`cmp`・`at` は `axes` 節の軸だけ通る、`with` はノード・個体だけ通る）に一致する。
6. `accepted_iff`: 概念が通るのは、使う側の書き方のすべてが通るとき、かつそのときに限る（概念の他の部分は入らない）。

#68:
7. `err_ignores_ratio`: 比の値を付け替えても、誤りの有無は変わらない。
8. `same_ratio_dup_error`・`diff_ratio_error`: 比が同じでも違っても、同じ主語・同じ動詞の事実が2つあれば誤りがある。
9. `contradiction_other_verb_passes`: 同じ軸の組に、違う動詞で違う比の事実を置くと、誤りなし。

## 限界（先に書く）
- 命題は、位置の型の3つへの抽象、名前の引き方、事実の主語と数え方を、検査器から写した抽象の上のもの。検査器の実装との対応は、#42 で扱う。
- 動詞ごとの実際の位置の型の表は、この命題に入れていない（命題は任意の動詞の列について述べる）。

## 使い方
```
/root/.elan/bin/lean experiments/lim66_68_az/Statements.lean   # sorry の警告が出る
/root/.elan/bin/lean experiments/lim66_68_az/Proofs.lean       # 通る
```
