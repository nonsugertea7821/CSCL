# 限界の確認 #136〜#140: 機械語の最初の実験AP（#43）と、頭の層が違う規則（#32）の限界

事前登録。この README と `Statements.lean`（命題は `sorry`）が最初の commit。証明は後の commit（`Proofs.lean`）。判定はしない（人が行う）。

## 確かめる限界
#43 のコメント 7597565680 の限界4個と、#32 の限界1個を、小さなモデルの上の命題として述べ、証明する。各限界について、範囲の内側の結果と、範囲の外側で結果が変わりうる例（範囲が限界であること）を示す。

- **#136**: 命令の数が、3つであること。照合が3つの命令で一致しても、4つ目の命令で一致するとは限らない。`agreement_on_three_not_four`。
- **#137**: 機械の状態が、レジスタだけであること（メモリ・フラグの外）。レジスタの像が同じで、メモリ（またはフラグ）の像が違う2つの命令がある。`register_view_loses_memory`、`register_view_loses_flags`。
- **#138**: 符号化の正しさの確認が、バイト列と `as` の出力の一致であること（CSCL で書く意味との照合の外）。バイト列が一致し、意味が一致しない例（n = 0 の拒否に当たる）と、意味が一致し、バイト列が一致しない例。`bytes_match_meaning_differs`、`meaning_match_bytes_differ`。
- **#139**: 変種 a が、`value` と同じ構造の概念であること。同じ構造の2つの異なる名前は `one_structure` に反し、構造が違えば反しない。`same_structure_violates`、`different_structure_ok`。
- **#140**: 現在の体系の、頭の層が違う規則の数が 0 であること。頭の層が違う規則がなければ、層ごとに「頭がすべてその層の規則」を当てる評価（`evaluate`）と、頭ごとに層を見る評価は同じ。頭の層が違う規則があれば、前者はその規則を当てない。`agree_when_no_mixed`、`mixed_rule_ignored`。

## 限界（先に書く）
- 命題は、命令を番号、状態を（レジスタ、メモリ、フラグ）の組、規則を（本体、頭の（層、事実）の列）に抽象したもの。AP の x86 領域、`type_checker.py` の `evaluate` との対応は、#42 で扱う。

## 使い方
```
/root/.elan/bin/lean experiments/lim136_140_machine/Statements.lean   # sorry の警告が出る
/root/.elan/bin/lean experiments/lim136_140_machine/Proofs.lean       # 通る
```
