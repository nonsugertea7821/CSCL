# 実験AH 結果: 不活性な鍵の census（issue #40、#39）

## 調べたこと
ノードの鍵ごとに、その鍵を全ノードから除いたとき、体系の反映（`syntax_facts`）と法則の判定が変わるか。受理の規則の案の5番（軸の区別を作る鍵を、どれかの法則が読む）を機械的に検査できるかの材料。判定はしない。

## 世界の作り方・資料
main の `cscl/library`（ノード 267）。鍵を除いた `N` を `Tc.N` に差し替えて、`Tc.syntax_facts()`・`Tc.check_laws()` を再計算した。対照として、3つのノードに実験AD の鍵 `unit`・`kind`・`convert` を足した。手順は README のとおり。追加の測定（理由は commit のメッセージ）: 構造の類の反映 `sig_class` 以外の事実の変化（`fact_diff_nonclass`）。元の測定は `summary_first.json` に残した。

## 規模
最上位の鍵 19（`display`・`gloss` を除く）、`mod` の中の鍵 4。反映の事実 4588、除く前の法則の違反 0。

## 語ごとの答え
括弧の数は、使うノードの数。「構造の類以外」は、`sig_class` 以外の関係の事実が変わること。違反は、鍵を除いたあとの `check_laws()` の違反の数。

| 鍵（ノード数） | 構造の類以外の反映の変化 | 違反 |
|---|---|---|
| extends（233）、mod（154）、to（43）、from（42）、form（31）、with（24）、of（32）、holds（22）、pre（13）、post（13）、neg（2）、cmp（1）、val（3） | あり | あり（cmp 1、val 3、neg 7、to 15、post 4 など。mod 3060、with 547） |
| new_kind（10）、always（1） | あり（`new_kind`・`refer` など） | なし |
| many（8）、verbatim（9） | なし（`sig_class` だけが変わる） | なし |
| ranges（1）、sometime（1） | なし（事実が何も変わらない） | なし |

`mod` の中の鍵: at（13）、neg（10）、quant（1）、with（122）は、構造の類以外の反映が変わり、違反が出る。`of`（154）は、除くと検査器が `KeyError('of')` で止まる（検査器が必須として読む）。

対照（`unit`・`kind`・`convert` を3ノードに足す）: 変わった事実は `sig_class` の 526 件だけ。構造の類以外の事実の変化は 0、違反は 0、構造の類の数の変化は 0。

## 読めること
- 実験AD で足した鍵は、構造の類（`one_structure`）を通してだけ読まれる。構造の類以外の反映に現れず、どの法則も違反しない。
- 軸に関わる鍵（`val`・`cmp`、`mod` の `at`）は、構造の類以外の反映に現れ、除くと法則（`monotone` など）が違反する。受理の規則の5番の意味で、「読まれる鍵」に入る。
- 最上位の鍵のうち、`many`・`verbatim` は構造の類だけが読み、`ranges`・`sometime` は何も読まない。5番の条件を、「構造の類以外の関係の事実が変わる、または違反が出る」と書けば、機械的に検査できる（この定義は私の仮の置き方）。
- `sig_class` の事実が変わるため、構造の類を通せば、どんな鍵も「読まれる」。5番の条件は、構造の類を除いた読みで書く必要がある。

## 限界
- 「読む」を、鍵を除いたときの反映の変化と違反で測った。違反が出ないことは、読まれていないことの証明ではない。
- 最上位の鍵と `mod` の鍵だけ。`val`・`cmp`・`pre`・`post` の中の鍵、軸の名前は入れていない。
- 鍵を全ノードから一斉に除いた。軸の鍵を1つのノードだけ除いたときは見ていない。
- CSCL main だけ（CMT は入れていない）。

## 記録の場所
ブランチ `exp/ah-inert-keys`、`experiments/ah_inert_keys/`（README、run.py、results/summary.json、results/summary_first.json、results/results.md）。
