# 原始の関係の独立性

事前登録。この README と `Statements.lean`（命題は `sorry`）が最初の commit。証明と結果は後の commit。判定は人が行う。

## 調べること
対象は、`ontology` の `base` の 7 つ（`above`、`exists`、`refer`、`depend`、`part`、`after`、`involve`）と、`signature` の `same`。公理は、この 8 つだけで書かれた法則 10 本（非対称と推移が `above` と `after`、反対称と推移が `part`、端の存在が `depend` と `involve`、`exists` と `same` の対応 2 本）。

1. 各原始は、ほかの原始から定義できるか（Padoa の方法）。予想: `exists` は `same` から定義できる。ほかは定義できない。
2. 公理が区別できない原始の組はあるか。予想: `above` と `after`、`depend` と `involve` は、入れ替えても公理が保たれる。

## 範囲
公理は原始だけの法則に限る。動詞の定義（`holds`）と、その両端の型は含めない。模型は要素 2 つ。

## 理由
原始を決める前に、今の組に余りと区別の欠けがあるかを知る。
