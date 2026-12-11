# 限界の確認 #66・#67・#68 結果: 実験AZ の動詞、使う側の概念の形、換算の矛盾

判定はしない（人が行う）。事前登録は README（最初の commit）。

## 調べたこと
- **#66**: 軸の個体の事実の通過が、動詞の名前でなく、動詞の位置の型で決まるか。
- **#67**: 使う側の書き方（5 つ）と軸の要素の形（3 つ）の組の通過が、概念の他の部分に依らず決まるか。
- **#68**: 換算の事実の誤りの検出が、事実の数で決まり、比の値に依らないか。

## 世界の作り方・資料
検査器 `type_checker.py` の、動詞の事実の主語の決め方・位置の占め方、`axis:`・`with:` の名前の引き方、「関係の事実が2つ以上ある」の数え方を、Lean の定義に写した（`Statements.lean`）。実験AZ・AX・B の結果と照らした。

## 規模
Lean の定義 11、命題 10（`Proofs.lean`、`sorry` なし）。動詞の列・概念・事実の集合は、任意の長さ。

## 語ごとの答え
| 命題 | 内容 | 依存する公理 |
|---|---|---|
| `passes_iff_positions` | 通過は、動詞の2つの位置の型と、2つの個体の型だけで決まる | propext |
| `occurrent_position_fails` | どちらかの位置が occurrent なら、continuant の個体2つの事実は通らない | propext |
| `continuant_verbs_pass` | 両方の位置が continuant か any なら通る | propext |
| `passing_count` | 動詞の任意の列で、通る動詞の数は、位置が occurrent でない動詞の数に等しい | propext |
| `usage_table` | 使う側 × 軸の要素の形の通過が、実験B の表に一致（`with` 以外は `axes` 節だけ通る、`with` はノード・個体だけ通る） | propext |
| `accepted_iff` | 概念が通るのは、使う側の書き方のすべてが通るとき、かつそのときに限る | propext、Quot.sound |
| `err_ignores_ratio` | 比の値を付け替えても、誤りの有無は変わらない | propext、Quot.sound |
| `same_ratio_dup_error` | 比が同じ事実が2つあれば、誤りがある | propext、Classical.choice、Quot.sound |
| `diff_ratio_error` | 比が違う事実が2つあっても、誤りがある | 同上 |
| `contradiction_other_verb_passes` | 同じ軸の組に、違う動詞で違う比の事実を置くと、誤りなし（例: 比 150 と 155） | なし |

反例を作った命題、判定できなかった命題は、なし。

## 読めること
- 実験AX で `v_involve` だけが落ちたのは、位置の型が occurrent だから、という形で説明できる。動詞の数が 3 でも 7 でも、通過は位置の型で決まる。
- 使う側の通過は、書き方の種類と軸の要素の形だけで決まる。概念の `mod` の動詞や `extends` の上位は、通過に入らない。
- 換算の誤りは、主語・動詞が同じ事実の数で決まる。比の値が違っても同じでも、2つあれば誤りになる。違う動詞に分けると、比が食い違っても通る（この抽象の上で）。

## 限界
- 命題が、位置の型の3つへの抽象、名前の引き方、事実の主語と数え方を、検査器から写した抽象の上のものであることが限界であることを #42 で Lean を用いて証明する。
- 動詞ごとの実際の位置の型の表が、命題の外にあることが限界であることを #42 で Lean を用いて証明する。

## 記録の場所
ブランチ `exp/lim66-68-az`、`experiments/lim66_68_az/`（README、Statements.lean、Proofs.lean、results/results.md）。
