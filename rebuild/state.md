# 状態系の構文

状態（何であるか、何であるべきか）だけを書く構文。変わること（遷移）と、問うことは、ここには無い。

## 書けるもの

```
source, lean_text, human = object                # 対象: 外の圏にあるもの
contains  = morphism(source, lean_text)          # 射: 両端の間の関係
statement = sentence                             # 何かを述べるもの
plain     = source { contains[0](lean_text) }    # 類と種差。書いた語はそのまま次の類になる
rule      = must(source[all] : plain)            # 規範: そうであるべき
fact      = source[1..] : not(plain)             # 事実: そうである
noted     = entry { saying(must(source[all] : plain)) }  # 文を述べるもの。主張ではない
```

| 記号 | 役目 |
|---|---|
| `=` | 名を付ける |
| `{ }` | 種差。並べたものは全部成り立つ |
| `( )` | 語が何に掛かるか。`_` は、今言っているもの自身 |
| `[ ]` | いくつか。`[0]` `[1]` `[1..]` `[..3]` `[2..3]`。種差で省くと 1 つ以上 |
| `:` | 左は右である。左には `[all]` か `[1..]` を必ず書く |

射のどちらの端かは `_` の位置で書く。`f(b)` は `f(_, b)` の略。

```
seen = push  { seen_by(human) }     # 人が見た送信
seer = human { seen_by(push, _) }   # 送信を見た人
```

## 予約語は無い

`object` `morphism` `sentence` `all` `not` `must` は、`dict/lean.cscl` で Lean の語に 1 対 1 で結んだ辞書の語である。
検査は、見本の名前とこれらの語を全部、意味の無い名前に替えても同じ結果になることを毎回確かめる。

## 拒むもの

| code | 何が起きているか |
|---|---|
| `same_content` `same_by_proof` | 同じ中身に 2 つ目の名を付けた |
| `same_by_claim` | 事実の主張により、名の付いた 2 語が同じものになった。語を使わず、主張の右に種差を書けばよい |
| `automorphism` | 名前でしか区別できない語がある |
| `never_holds` `says_nothing` | 何にも当てはまらない、または類に何も足さない |
| `different_kinds` `wrong_kind` | 種類の取り違え |
| `contradicts` | 置いてある主張と両立しない |
| `no_text` `readings` | 日本語にならない、または 2 通りに読める |
| `uses_too_many` `reaches_too_many` | 一度に、または辿って、知るべき語が多すぎる（7 語、59 語まで）。述べる文は 1 つに数え、文の中も同じ上限に掛ける |
| `norm_not_met` `norm_broken` `points_at_none` | 書かれた記録が規範に背く |

警告に留めるもの: `disagrees`（記録どうしの食い違い。どちらも主張ではない）、`already_follows`、`breaks`（事実が規範に背く。背いた事実は書けなければならない）、`built_on_empty`。

## 記録と規範

特定の文を述べる語は、書かれたその文書自身を指す。記録は有限個で、書いていないことは欠けている。だから、書いてあることだけが成り立つ最小のモデルで、規範に合うかを直接見る。

```
replaced  = record { replacing(record, _) }                       # 別の記録に置き換えられた記録
grounded  = must(decision[all] : decision { because(record) })    # 決定には理由の記録が要る
fresh     = must(record[all] : record { because[0](replaced) })   # 置き換えられた記録を理由にしない
```

- 語は前にある語しか使えないので、理由を遡ると必ず、理由の要らない記録（目的・規範）で終わる。
- ある記録を置き換えると、それを理由にしていた記録が `norm_broken` になる。

## 同型

対応が 1 対 1 の射があれば 2 つの対象は同型だが、同じ対象ではない（どの人にも体が 1 つでも、人は体ではない）。だから同型は拒まない。
1 つの概念に 2 つの名がある場合だけを、`same_by_claim` と `automorphism` で拒む。

## 確かめ方の限界

- `[UNPROVED]` は証明が見つからなかったことだけを言う。決まっていないのか、探し足りないのかは区別しない。
- 矛盾を探す深さには上限がある。見つからなかった矛盾は通る。
- 規範の照合と自己同型の検査は Lean で書いた手続きで、その正しさは証明していない。
