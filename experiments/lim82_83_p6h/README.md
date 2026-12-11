# 限界の確認 #82・#83: P6h-d（P17 の拡張）と P2h（併合との交換）の限界（#33）

事前登録。この README と `Statements.lean`（命題は `sorry`）が最初の commit。証明は後の commit（`Proofs.lean`）。判定はしない（人が行う）。

## 確かめる限界
- **#82**: 測定した規則が、`same` を除く規則であること（P6h-d）。`same`（2つの名前が同じ要素を指すという事実）を、等号として読むと、完全モデル（導いた事実だけを真とするモデル）は、一階の論理の帰結を満たさない。`same` を含まない事実の集合では、帰結と完全モデルの事実が一致する。命題: `same_breaks_complete_model`、`no_same_entails_iff_mem`。
- **#83**: 反例の数 0 が、乱数による探索の結果であること（P2h）。有限の標本に反例が0個でも、標本の外に反例がある命題がある。標本が全空間なら、反例の数 0 は反例がないことと同値。命題: `random_sample_misses`、`exhaustive_decides`。

## 限界（先に書く）
- 命題は、事実を（関係の番号、要素、要素）の列、標本を世界の列に抽象したもの。P6h-d の `Prog`・`Tainted`、P2h の乱数による探索との対応は、#42 で扱う。

## 使い方
```
/root/.elan/bin/lean experiments/lim82_83_p6h/Statements.lean   # sorry の警告が出る
/root/.elan/bin/lean experiments/lim82_83_p6h/Proofs.lean       # 通る
```
