# 実験 結果: 「〇〇を区別する公理」の領域 A の限定を、概念の分化（mod）で書く形（issue #162、サブマイルストーン #153）

判定はしない（人が行う）。案のどれが良いかは、ここでは言わない。事前登録は README（最初の commit）。手順の追加が2つある（下の「手順の変更」）。
文中の `laws` は、この実験を走らせた時点の main の名前（法則の最上位概念）。PR #158 で `axiom` に付け替えている。

## 調べたこと
区別する公理から分化した「軸を区別する法則」を、`extends` と `mod` で書けるか。領域 A（軸の個体）の限定を、概念の `mod` で書く形と、規則の前提で書く形で、違反の数がどう違うか。概念の `mod` と、規則の前提の中身が、検査器でつながるか。

## 世界の作り方・資料
- 検査器: リポジトリの `cscl/` と `cscl.yaml` の複製に、#154 の検査器の変更（2か所）を当てた。
- 世界: #146 の W0〜W4（W1 は円2（円と同じ比）を足す）と、W5（W1 に、軸でない個体 `thing_a`・`thing_b`（種類 `magnitude`）を足す。2つとも、次元 `k_money`、基準への比 `r1` を持つ。円・円2 と、次元と比がすべて同じ）。
- 法則 LB（#146）: 次元と換算の比が同じ2つは、同じ名前で書く（領域は、次元と比の事実を持つ全個体）。LBa: LB の前提に、2つの個体がともに軸（`{is: is, from: var1, to: syntax.axis}`）であることを足したもの。
- 概念（N0）: `distinguishing_law`（`law_rule` の下位、求める文を `same_sentence` で限定）、`axis_premise`（`premise` の下位、`{of: [v_refer, from], with: axis}` で限定）、`axis_distinguishing_law`（`distinguishing_law` の下位、前提の文を `axis_premise` で限定）。N1: `axis_premise` を置かず、`axis_distinguishing_law` が既存の概念 `axes` で限定する。N2: 共通の中身に名前 `refer_from_axis`（`quality`、`{of: [v_refer, from], with: axis}`）を付け、`axis_premise` と、既存の `axes`（式を `mod: refer_from_axis` に書き換える）が使う。

## 規模
走らせは 21 変種（N0: 15（概念だけ 1、B が W0〜W5 の LB・LBa で 12、C が 2）、N1: 3、N2: 3）。世界は 6。小さい。

## 語ごとの答え
### 手順 A（概念だけ。法則の個体なし、W0）
| 形 | 誤りの数 | 内訳 |
|---|---|---|
| N0 | 2 | `named_mod_share` 2（`axis_premise` と `axes` が、同じ中身 `{of: [v_refer, from], with: axis}` を足す） |
| N1 | 1 | `mod_with_fits_from` 1（`axes` は軸の節で、始点で限定する相手 `premise` の終点の種類と重ならない） |
| N2 | 0 | |

`is_a`（N0・N1・N2 とも）: `axis_distinguishing_law` < `distinguishing_law`・< `law_rule` は真、`distinguishing_law` < `axis_distinguishing_law` は偽。N2: `axis_premise` < `premise` は真、`axes` < `premise` は偽。

### 手順 B・D（`dax_x` の違反の数）
| 世界 | LB（領域 全個体） | LBa（領域 軸の個体） |
|---|---|---|
| W0 | 0 | 0 |
| W1 円2（比 1） | 2 | 2 |
| W2・W3・W4 | 各 0 | 各 0 |
| W5（軸でない個体 2 を足す） | 12 | 2 |

W5 の違反の組（順序つき）: LB は、{円、円2、もの甲、もの乙} の相異なる 2 つの全ての順序つきの組（12）。LBa は（円、円2）・（円2、円）の 2。LBa の組は、LB の組に含まれる。

### 手順 C（概念と規則の対応、W5）
| 種類 | 規則 | `dax_x` の違反 |
|---|---|---|
| `axis_distinguishing_law` | LB（前提に軸の原子がない） | 12（N0・N1・N2 とも。N2 の誤りはこの 12 のみ） |
| `axis_distinguishing_law` | LBa | 2 |

## 読めること
- 軸を区別する法則（概念）を、`extends` と `mod` で書いた形は、N2 で誤り 0。N0 と N1 は、共通の中身の名前（`named_mod_share`）と、`mod` の `with` の種類（`mod_with_fits_from`）で止まった。N2 は、既存の `axes` の式を `mod: refer_from_axis` に書き換えた（検査器は変えない、ライブラリの変更）。
- 領域の限定を規則の前提で書く LBa は、W5 で、軸でない個体を含む組を止めず、軸の組（円、円2）だけを止めた。LB は、軸でない個体を含む組も止めた。
- 概念 `axis_distinguishing_law` と規則 LB（前提に軸の原子がない）の組み合わせは、検査器が止めず、LB として評価された（違反 12）。概念の `mod` が、規則の前提の中身と結びつけて検査されない。
- 概念が付いた個体の評価（LBa）は、概念が `distinguishing_law` のとき（手順 B）と `axis_distinguishing_law` のとき（手順 C）で、同じ（2）。

## 限界
- 領域の限定の形が、軸の個体（is: axis）の1通りであることが限界であることを #169 で Lean を用いて証明した。
- 軸の限定の概念を足す変更が、既存の概念 axes の式の書き換え1か所を含む形であることが限界であることを #170 で Lean を用いて証明した。
- 概念の名前と、規則の中身（前提と求める文）の対応を検査する法則の数が 0 であることが限界であることを #160 で Lean を用いて証明した。
- 世界の数が W0〜W4 の5つで、換算の比の同じさが個体の同一性で決まることが限界であることを #148 で Lean を用いて証明する。

## 手順の変更（結果を見たあとで変えたもの。元の手順と結果は残してある）
1. N1 を足した（N0 の `named_mod_share` を見て。1回目は `summary_first.json`、N1 まで走らせた結果は `summary_second.json`）。
2. N2 を足した（N1 の `mod_with_fits_from` を見て。`summary.json`）。N1・N2 は README の手順 A にない。

## 記録の場所
ブランチ `exp/law-domain-restrict`、ディレクトリ `experiments/law_domain_restrict/`（README、`run.py`、`lib.py`・`daxlib.py`・`patch.py`、`results/summary*.json`、この `results.md`）。
