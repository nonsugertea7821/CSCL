# 実験AE 結果: 軸の必要性・非同一視の主張を Lean で述べる（issue #39、#36）

## 調べたこと
実験AC・AD の「軸を除くと区別できなくなる」「既存の軸と同一視すると衝突する」を、Lean の命題として書き、空の場合（担い手のない軸、ノードが0個の世界）を含めて、証明できるかを調べた。判定はしない。

## 資料
`Statements.lean`（事前登録。主張8つ、証明は `sorry`）と `Proofs.lean`（証明）。Lean 4.36、標準ライブラリのみ。`Proofs.lean` の主張は、`Statements.lean` と文字列で同じ（`theorem` から `:=` まで、空白を除いて照合した）。`Proofs.lean` は、補題 `Expr.ext'`・`all_none`・`merge_unused` と、具体例の補題 `perfect_ne_stable`・`closed_ne_perfect`・`closed_ne_stable` を足した。証明の途中で、Mathlib の `push_neg`・`by_contra` が使えず、標準ライブラリの書き方に直した（主張は変えていない）。

## 規模
主張 8（事前登録）と追加 3。`sorry` 0（`Proofs.lean`）。公理: `necessary_uses`・`collides_uses` は propext・Classical.choice・Quot.sound、`model_necessary`・`model_not_truth` は propext・Quot.sound。

## 語ごとの答え（証明できた命題）
| 命題 | 内容 |
|---|---|
| `necessary_uses` | `Necessary W A`（A を除くと、いま別の2ノードが同じ式になる）ならば、A を使うノードが W にある |
| `not_necessary_of_unused` | A を使うノードがない世界では、`Necessary W A` は偽 |
| `not_necessary_nil` | ノードが0個の世界では、`Necessary [] A` は偽 |
| `necessary_mono` | W ⊆ W' で `Necessary W A` ならば `Necessary W' A`（足す変更で、必要性の根拠は消えない） |
| `no_collision_of_unused` | A を使うノードがなければ、任意の B・f で `Collides W A B f` は偽 |
| `collides_uses` | f が単射で `Collides W A B f` ならば、A を使うノードと B を使うノードが、W にある |
| `model_necessary` | 3ノード（closed_world、perfect_world、stable_world）の世界で、`Necessary W model` |
| `model_not_truth` | 値の対応 f が {0,1} から {0,1} への全単射（f 0 ≠ f 1）ならば、`Collides W model truth f` |

### 追加の命題（事前登録なし。結果を見たあと、「同じ」の根拠にならないかという指摘を受けて足した）
| 命題 | 内容 |
|---|---|
| `collides_mono` | W ⊆ W' で `Collides W A B f` ならば `Collides W' A B f`（衝突は、ノードを足しても消えない） |
| `small_no_collision` | 2ノード（perfect_world、stable_world）の世界では、model を truth に f = id で移しても、衝突しない |
| `verdict_overturned` | 上の世界では衝突がなく、closed_world を足した世界（modelWorld）では、同じ f = id で衝突する |

反例を作った命題、判定できなかった命題は、なし。

## 読めること
- 「軸 A を除くと区別できなくなる」は、A を使うノードが W にあることを必要とする存在命題で、担い手のない軸、空の世界では偽になる（`necessary_uses` の対偶）。
- 「A を B と同一視しても衝突しない」は、A に担い手がなければ、どんな B でも成り立つ（`no_collision_of_unused`）。つまり、使い方による検査は、担い手のない軸を、何とでも「区別できない」とも「区別できる」とも言えず、衝突がないという結果しか返さない。「同じ区別だ」という結論は、衝突がないことからは導けない。
- 衝突が見つかれば（`Collides`）、A と B の両方に担い手がある（`collides_uses`）。担い手がない軸の区別は、定義（AC の軸ノードの式）でしか確かめられない。
- AC の `model` の例（T1・T2a・T2b）は、この主張の具体例として、証明できた（`model_necessary`・`model_not_truth`）。検査器の実結果と、同じ組が衝突する（AC の結果の表と、同じノードの組）。

- 衝突は、ノードを足しても消えない（`collides_mono`）。衝突がないという結果は、ノードを足すと覆ることがある（`verdict_overturned`）。したがって、使い方による検査は、「違う」の根拠にはなるが、「同じ」の根拠にはならない。「同じ」の根拠は、衝突がないことではなく、定義が同じ（AC の軸ノードの式が同じ）ことに置く必要がある。

## 限界
- 世界は、「軸以外の部分」の自然数と、軸の値だけの式。ノードの親子（`extends`）、法則は入れていない。
- `merge` は、A と B の両方を持つ式では B を優先する。検査器の同一視の扱いと同じかは、確かめていない。
- 具体例は、AC の T1・T2 の世界を、3ノードに抽象したもの。検査器が走らせた世界（ノード 277）とは別。一致は、衝突する組の同じ名前の対応で見たもので、Lean の主張を検査器の世界で証明したものではない。
- `Necessary` と `Collides` は、「そうなる」ことの主張で、「新しい軸が既存の軸と同じ概念でない」ことの主張ではない（定義の同一性は、AC の軸ノードの式の話）。

## 記録の場所
ブランチ `exp/ae-axis-necessity-lean`、`experiments/ae_axis_necessity_lean/`（README、Statements.lean、Proofs.lean、results/results.md）。
