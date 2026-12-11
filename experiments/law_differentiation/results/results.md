# 実験 結果: 区別する公理の分化を、言語でどう書けるか（案1・案2）（issue #154・#155、サブマイルストーン #153）

判定はしない（人が行う）。案のどれが良いかは、ここでは言わない。事前登録は README（最初の commit）。手順の具体化と追加が複数ある（下の「手順の変更」）。
用語: 文中の `laws`・`grammar.laws` は、この実験を走らせた時点の main の名前（法則の最上位概念）。PR #158 で `axiom`（display 公理）に付け替えている。

## 調べたこと
区別する公理 D(A, Σ)（一意性制約）を、法則の概念の分化として書けるか。(案1・#154) `law_rule` の下位に型ごとの概念を足したとき、型検査器が何を受け付け、何を落とすか。(案2・#155) 型を宣言する事実から、規則を導く一般の規則を書けるか。比べる基準は、#146 の LA（次元だけ）・LB（次元と換算の比）の違反の数。

## 世界の作り方・資料
- 世界: #146 の W0〜W4（`daxlib.py` は #146 の `run.py` の複製）。W0 は軸の要素 10、W1〜W4 は W0 に円2 を足した 11（W1: 円と同じ比、W2: 換算の事実なし、W3: 値が同じ別の個体、W4: 別の次元）。
- 検査器: リポジトリの `cscl/` と `cscl.yaml` を `results/tmp/<名前>/` に複製して走らせた（複製元は main）。手順 B だけ、複製した `type_checker.py` を2か所変えた（`results/checker.patch`）。(1) `check_grammar` が、文法の `laws` の語が `KEYWORDS["laws"]` を含めば足りるとする。(2) `core_sections` が、法則の種類を `extends` をたどって `law_rule`・`law_given` に着く概念まで許す。
- 手順 A: V1 = 概念と法則を `daxlaw`（library 層）に書く（文法の `laws` は元のまま）。V1b = 概念を `syntax.yaml` に足し、文法の `laws` に挙げる（検査器は元のまま）。
- 手順 B の概念: `constraint_law`（`law_rule` の下位、`v_require` の始点を `required` で限定）、`derivation_law`（`v_derive` の始点を `derived` で限定）、`same_sentence`（`required` の下位、`v_refer` の始点を `same` で限定）、`unique_law`（`constraint_law` の下位、`v_require` の始点を `same_sentence` で限定）。法則 `dax_ks_u`（種類 `unique_law`）は、#146 の LB と同じ規則（次元と換算の比が同じ2つは、同じ名前で書く）。
- 手順 C・D: 規則の前提に関係の変数 `{is: var9, from: var1, to: var2}` を書く（C）。宣言 `{is: v_key_by, from: dkey, to: 動詞}`（`v_key_by` は `v_measure` と同じ形で `depend` の向きを逆にした動詞。`dkey` は既存の概念 `magnitude` の個体）を領域に置き、宣言を読む一般の規則を、`fact_verb`・`fact_from`・`fact_to` の3つの関係の文で書く（D）。`gen_key1` は動詞1つ（`v_refer`）、`gen_key2` は動詞2つ（`v_refer`・`v_measure`。2つの動詞は同じでない、を前提に置く）。

## 規模
走らせは、手順 A が 13 変種（基準 1、V1 が概念のみ 1 と法則つき 5、V1b が同様 6）、手順 B が 12 変種、手順 C・D が 12 変種、検査器の変更の確認が 2×5 コマンド。世界は W0〜W4 の5つ。法則の概念は 4（`same_sentence` を入れて）。小さい。

## 語ごとの答え
誤りの数は、型検査器の誤りの総数（基準 A0・B0 は誤り 0）。「その他」は法則名のない誤り（文法の検査）。

### 手順 A（検査器は元のまま）
| 変種 | 世界 | 誤りの数 | 内訳 |
|---|---|---|---|
| A0 基準（何も足さない） | W0 | 0 | |
| V1 概念のみ | W0 | 1 | `grammar.laws`（文法の法則の種類 `law_given`・`law_rule` と、`laws` の下位 5 つが違う） |
| V1 概念と `dax_ks_u` | W0〜W4 | 各 1 | 同上。`dax_ks_u` の違反は 0（個体が法則として読まれない） |
| V1b 概念のみ | W0 | 1 | `grammar.laws`（型検査が名前で読む語 `law_given`・`law_rule` と、文法の語 5 つが違う） |
| V1b 概念と `dax_ks_u` | W0〜W4 | 各 3 | `grammar.laws` 1、`dax_ks_u` 2（「意味を検査が与える法則は、規則を持たず、掛かる節を持つ」「当てはめる検査がない」。種類が `law_rule` でないので `law_given` として検査される） |

### 手順 B（検査器の2か所を変更）
| 変種 | 世界 | 誤りの数 | 内訳 |
|---|---|---|---|
| B0 基準（検査器の変更のみ） | W0 | 0 | |
| B 概念のみ | W0 | 0 | |
| B `dax_ks_u`（`unique_law`） | W0 | 0 | |
| 同上 | W1 円2（比 1） | 2 | `dax_ks_u` 2（（円、円2）の2つの向き） |
| 同上 | W2・W3・W4 | 各 0 | |
| B `dax_ks_u` の種類を `constraint_law` にする | W1 | 2 | `dax_ks_u` 2 |
| 名前と中身が食い違う法則 `dax_bad`（W0）: `unique_law` で求める文が `same` でない | | 26 | `dax_bad` 26（求める文 `v_refer(var1, var2)` の違反） |
| `unique_law` で導く規則 | | 0 | |
| `derivation_law` で求める規則（`same`） | | 16 | `dax_bad` 16（`same` の違反） |
| `constraint_law` で導く規則 | | 0 | |

検査器の変更の確認（`results/summary_b_regress.json`）: 変更前後の検査器で、検査本体、`CSCL_CONFIG=cscl.sig_class.yaml` の検査、`test_worlds.py`、`test_strata.py`、`test_limits.py` の出力は同じ（5つとも終了コード 0。ノード 267、基礎の関係 8、分類の軸 6、領域 0）。

### 手順 C・D（検査器は元のまま）
| 変種 | W0 | W1 | W2 | W3 | W4 |
|---|---|---|---|---|---|
| C 関係の位置に変数 | 1（`c_relvar`: 「関係と項で書かれていない」） | | | | |
| D1 動詞1つ（`v_refer`）の宣言 | 16 | 24 | 24 | 24 | 16 |
| D2 動詞2つ（`v_refer`・`v_measure`）の宣言 | 0 | 4 | 0 | 0 | 0 |
| D0 宣言を置かない（D2 の規則） | | 0 | | | |
| 参考: #146 の LA | 16 | 24 | 24 | 24 | 16 |
| 参考: #146 の LB | 0 | 2 | 0 | 0 | 0 |

- D2 の W1 の 4 は、違反の束縛 4 件が、（円、円2）・（円2、円）の2つの向きと、（var10、var11）= （`v_refer`、`v_measure`）・（`v_measure`、`v_refer`）の2通りの組み合わせである（`summary_c.json` の誤りの文）。
- 段階の確認（`results/dbg.txt`）: 動詞を定数で書いた規則は LA と同じ 24（W1）。宣言を `v_key_by` の原子で書いた規則は、検査は通るが 0（誤りも違反も出ない）。宣言を `fact_verb`・`fact_from`・`fact_to` の3つの文で書くと、D1・D2 の数になる。

### 手順 E
- `sig_class` を根拠にする宣言から規則を導く書き方は、手順 C の結果（関係の位置に変数を書けない）により、書いていない。
- 参考の観察（手順 D の2回目、`summary_c_second.json`）: 宣言の動詞 `v_key_by` の式を `v_refer` と同じにしたとき、既存の法則 `one_structure` が（`v_key_by`、`v_refer`）の2つの向きで違反した（2 件）。

## 読めること
- 案1: 概念を足すだけ（V1）では、文法の `laws` との不一致（1 件）で止まる。文法の `laws` に挙げる（V1b）と、その不一致は、型検査が名前で読む語との不一致に変わり、足した概念の個体は `law_given` として検査される。検査器の2か所の変更（B）で、`unique_law` の個体は `law_rule` と同じに読まれ、#146 の LB と同じ違反（W1 で 2）を出した。足した概念自体の誤りは 0（`monotone`・`named_mod_share`・`mod_with_fits_from` は、始点で限定する形で通った。終点で限定した1回目は `mod_fits_to`・`mod_with_fits_to` が 2 件ずつ出た）。
- 案1: 概念の名前と規則の中身の対応は、検査されない。`unique_law` と名乗って、求める文が `same` でない法則（26 件の違反を出して評価された）、導く規則（誤り 0）が通る。`derivation_law` と名乗って、求める規則（16 件の違反）も通る。
- 案2: 関係の位置に変数を書く規則は、検査器が止める。宣言を読む規則は、動詞の事実の3つの関係の文（`fact_verb`・`fact_from`・`fact_to`）を使えば書けて、D1 は LA、D2 は LB と同じ世界で同じ違反の数（W1 の D2 だけ、動詞の並びの2倍）を出した。宣言を `v_key_by` の原子で書くと、検査は通るが、規則は当たらない。
- 案2: 宣言を置かない世界（D0）では、規則は当たらない。
- 手順 D の宣言の動詞は、式が既存の動詞と同じだと、`one_structure` が止める。
- 案3（型を法則の外のメタ情報に置く）は、この実験で走らせていない（README の手順にない）。

## 限界
- 世界の数が W0〜W4 の5つで、換算の比の同じさが個体の同一性で決まることが限界であることを #148 で Lean を用いて証明する。
- 分化した法則の概念の数が、constraint_law・derivation_law・unique_law の3つであることが限界であることを #159 で Lean を用いて証明する。
- 概念の名前と、規則の中身（前提と求める文）の対応を検査する法則の数が 0 であることが限界であることを #160 で Lean を用いて証明する。
- 宣言から規則を導く形で、関係の位置に書ける変数の数が 0 であること（根拠にできる関係が、動詞の事実 fact_verb・fact_from・fact_to に限られる形）が限界であることを #161 で Lean を用いて証明する。

## 手順の変更（結果を見たあとで変えたもの。元の手順と結果は残してある）
1. 手順 A・B の概念 `unique_law` の限定の位置: README は位置を決めていなかった。1回目は終点（`v_require` の `to`）で限定し、`mod_fits_to`・`mod_with_fits_to` が 2 件ずつ誤りになった（`summary_a_first.json`）。始点（`from`）に直した（commit メッセージに理由）。
2. 手順 B に、名前と中身が食い違う法則の確認（4 件）を足した（README の限界に書いた確認で、手順 B の測る量にはなかった）。
3. 手順 D の書き方を3回直した。1回目（`summary_c_first.json`）: `v_key_by` を `v_refer` の下位、宣言の種類 `key_declaration` を式のない概念として書き、「動詞でない」「式がない」が出た。2回目（`summary_c_second.json`）: 宣言の個体を `magnitude` にし、`v_key_by` を `v_measure` と同じ形にしたが、式が `v_refer` と同じで `one_structure` が止め、`dax` が `daxlaw` を使っていなかった。3回目（`summary_c_third.json`）: 式と使う領域を直したが、宣言を `v_key_by` の原子で書いたため規則が当たらず、違反が 0 だった。4回目（`summary_c.json`）で、宣言を3つの関係の文で書いた。
4. 検査器の変更の確認（`run_b_regress.py`）を足した（README の手順 B の測る量 (1) の範囲に加えて、CI と同じ5つのコマンドで比べる）。`lib.py` の複製に `cscl.sig_class.yaml` を足した（最初の走らせで、複製にこのファイルがなく、sig_class 設定の検査が失敗したため）。
5. 手順 E は、手順 C の結果により、README の「構造が同じ2つのノードを持つ世界で、`one_structure` の違反と、宣言から導いた規則の違反を比べる」を行っていない。代わりに、手順 D の2回目で偶然に出た `one_structure` の違反を参考として記録した。

## 記録の場所
ブランチ `exp/law-differentiation`、ディレクトリ `experiments/law_differentiation/`（README、`run_a.py`・`run_b.py`・`run_b_regress.py`・`run_c.py`、`lib.py`・`daxlib.py`・`dbg.py`、`results/summary_*.json`、`results/checker.patch`、`results/dbg.txt`、この `results.md`）。
