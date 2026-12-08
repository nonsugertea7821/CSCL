# 実験D: 基礎の関係と BFO 2020 の公理の突合せ（ADR 0004 の「外部との一致」）

判定は人が行う。このファイルは LLM の作業手順の事前登録（結果を見る前に固定する）。
先に BFO の `common-logic/*.cl` の構成（ファイル名、公理の書式、`occurrent-part-of` の公理の数点）は見た。性質の表は、まだ作っていない。

## 問い
CSCL の基礎の関係（same・above・exists・refer・depend・part・after・involve）のそれぞれについて、BFO 2020 の対応しうる関係と、形式的な性質（推移的か、反対称的か、反射的か、など）が一致するか。

## 資料
BFO 2020 の Common Logic による公理化（ISO 21838-2）。`github.com/BFO-ontology/BFO-2020`、コミット `bd1fb61`、`21838-2/common-logic/*.cl`（CC BY 4.0）。リポジトリには入れず、`fetch.sh` で取る。
CSCL 側は、`cscl/library/` の法則のうち、使う関係がすべて基礎の関係のもの（実験Cで10件）。

## 対応づけの候補（私の判断。結果を見る前に固定する。人が見直してよい）
| CSCL の関係 | BFO の候補 |
|---|---|
| part | continuant-part-of、occurrent-part-of |
| after | precedes |
| depend | specifically-depends-on、generically-depends-on |
| involve | participates-in、has-participant |
| exists | exists-at |
| same | 等号 `=` |
| above | 固定しない（参考として instance-of を併記） |
| refer | 固定しない。BFO の関係名に about・refer・denot・represent を含むものがあるかを、機械的に探す |

## 手順（`run.py`）
1. BFO の `*.cl` から、`(cl:comment '…[id]' 公式)` の形の公理を取り出し、S 式として読む。
2. 関係 R ごとに、次の性質を、公式の**構造**から機械的に取り出す（文面の言葉は使わない）。変数名は無視し、時点などの末尾の引数が全体で同じなら「時点つき」として扱う。
   - 引数の個数（出てくる原子の引数の数の分布）。
   - 推移的: `R(a,b) ∧ R(b,c) → R(a,c)`。
   - 反対称的: `R(a,b) ∧ R(b,a) → a=b`。
   - 非対称的: `R(a,b) → ¬R(b,a)`。
   - 対称的: `R(a,b) → R(b,a)`。
   - 反射的: 結論が `R(a,a)`（前提があればその条件を記録）。非反射的: `¬R(a,a)`。
   - 逆の関係: `R(a,b) ↔ S(b,a)` となる S。
   - 存在の伝播: `R(a,b) → exists-at(x, …)`（x は a か b）。
3. CSCL の側は、基礎の関係だけの法則の形から、同じ性質を機械的に取り出す。`exists(a) ∧ R(a,b) → exists(b)` は存在の伝播。`same(a,a) ↔ exists(a)` は反射性と存在の同値、として記録する。
4. 候補の組ごとに、性質を並べた表を出す。一致・不一致の判定は付けない（人が読む）。

## 報告するもの
- BFO の各候補関係について、性質の表と、その関係が出る公理の数、取り出せなかった公理の数。
- CSCL の各関係の性質の表。
- 対応する候補が機械的に見つからない関係（refer など）の記録。

## この実験で言えないこと
- 対応づけの候補は私の判断で、正しいとは限らない。
- BFO の関係は時点つき（`exists-at` など）が多く、CSCL の関係は時点を持たない。この違いは性質の表に「時点つき」として出るが、一致の判定には含めない。
- 取り出せる性質は、上の型に当たる公理だけ。他の形の公理は、数だけ記録する。
