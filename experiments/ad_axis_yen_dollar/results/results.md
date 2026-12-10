# 実験AD 結果: 同じ量の2つの単位（円とドル）を軸ノードの形で区別できるか（issue #39）

## 調べたこと
CMT の単位の軸（円・歳・センチ・人・日・時）は、定義（`source`・値の種類・`extends`）がすべて同じで、名前だけが違う。同じ量（money）に円とドルの2つの軸が付くとき、軸ノードの式にどの情報を足すと、軸ノードの組と、軸を使うノードの組が区別されるかを、構造の類（`sig_classes_ax`）で数えた。判定はしない。

## 世界の作り方・資料
CMT の HEAD（`/home/user/cmt`）。W0 はそのまま。W1 は軸 `dollar`（定義は `yen` と同じ）と、`money` の複製 `money_usd`（`axis: dollar`）を足したもの。W2 は W1 に `euro` と `money_eur` を足したもの。軸ノードに足す情報（V0〜V4）は README のとおり。

訂正（commit `6262e7d`）: 先の実行は、V3・V4 に名前のリテラル `unit`（V1 の情報）が入っていた誤りと、複製に測定結果のファイル（`exp/experiments`）が無く、何も足さなくても 7510 件失敗していた誤りがあった。訂正前の結果は `summary_before_fix.json` に残した。以下は訂正後。

## 規模
W0: ノード 805、軸 12（ontology 6、単位 6）。担い手: yen 3（`monthly_fee`・`profit_gap`・`money`）、歳・センチ・人・時 各 1、日 2、dollar 1（W1）、euro 1（W2）。

## 語ごとの答え
### 実結果（現在の `axes:` 節の形、`type_checker.py`）
| 世界 | 検査 | W0 に無い失敗 |
|---|---|---|
| W0 | 成功（0 件） | — |
| W1（dollar と money_usd を足す） | 失敗 2 件 | 法則 `named_mod_share`（二つのノードが同じ中身を足すなら、その中身には名前がある）の 2 件（money と money_usd が、同じ `mod` を名前なしで足す） |
| W2（euro と money_eur も足す） | 失敗 6 件 | 同じ法則 6 件（money、money_usd、money_eur の3つが同じ `mod` を共有） |

軸 `dollar`・`euro` に関する失敗は、出なかった。

### 軸ノードの形（`sig_classes_ax`）
括弧の数は、同じ類に入る組（順序なし）の数。

| 変種（足す情報） | W0 の軸の組（担い手の組） | W1 の軸の組（担い手の組） | W2 の軸の組（担い手の組） |
|---|---|---|---|
| V0（定義だけ） | 16（0） | 22（1: money と money_usd） | — |
| V1（名前 `unit`） | 0（0） | 0（0） | — |
| V2（`kind`: 何の量か） | 2（0） | 3（1: money と money_usd） | — |
| V3（V2＋`convert`） | 1（0） | 1（0） | — |
| V4（V3＋euro） | — | — | 2（1: money_eur と money_usd） |

組の中身:
- V0（W0）: {amount, count} と、{cm, days, hours, people, sai, yen}（6つ）。W1 では dollar が 7 つ目に入る。
- V2: {amount, count}、{days, hours}。W1 では {dollar, yen} が加わる。
- V3: {amount, count} だけ（`convert` は、days → hours 24、dollar → yen 150）。
- V4（W2）: {amount, count} と {dollar, euro}（euro も yen への換算 150）。担い手の組は (money_eur, money_usd)。

## 読めること
- 現在の `axes:` 節の形は、定義が同じで名前だけが違う `dollar` を、軸としては受け付ける。W1 の失敗 2 件は、複製した担い手 `money_usd` が `money` と同じ `mod` を名前なしで持つことによるもので、軸の同質性とは関係がない（この実験の担い手の作り方による）。
- 軸ノードの形で、定義だけ（V0）だと、実際の CMT の単位 6 つが同じ類になる。それでも、実際の担い手のノードどうしは同じ類にならない（W0 の担い手の組は 0）。単位ごとに担い手の式が違うため。W1 では、`money` と `money_usd` が、同じ類になる。
- 名前のリテラル（V1）を足すと、すべて区別される。種類のラベル（V2、`kind: money` など）では、円とドル（同じ money）、日と時（同じ duration）が、区別されない。
- 換算（V3、`convert`: ドル→円 150、日→時 24）を足すと、円とドル、日と時が区別され、担い手の組もなくなった。区別の根拠は、片方が換算の先の軸を参照し、もう片方は参照を持たない（参照の数が違う）ことと、換算の数のリテラル。
- 同じ換算先に同じ数（dollar → yen 150、euro → yen 150）を持つ2つ（V4）は、区別されない。式の上では、2つを入れ替えても何も変わらない（実験AF の、自己同型は区別できない、の具体例）。
- count と amount は、V1 以外の変種では、同じ類のままだった。V1 の名前でだけ区別される。

## 限界
- `unit`・`kind`・`convert`・`up` の鍵は、検査器が読まない。区別を数えたのは `sig_classes_ax` の類で、検査器の法則ではない（AC で、`one_structure` だけが鍵を読むと分かっている）。
- `kind` の値と `convert` の数は、リテラルで、概念ノードではない。「発行国」のような、概念への関係で区別する形は、試していない。
- 実結果の失敗 2 件・6 件は、複製した担い手の `mod` の共有によるもので、実験の作り方に由来する。軸だけを足したときの実結果は、見ていない（軸 `dollar` だけを足して、`money_usd` を足さない世界は試していない）。
- 為替の変動、双方向の整合は扱っていない。
- 円とドル以外の組は、CMT の日と時だけ。

## 記録の場所
ブランチ `exp/ad-axis-yen-dollar`、`experiments/ad_axis_yen_dollar/`（README、run.py、results/summary.json、results/summary_before_fix.json、results/results.md）。
