# CSCL

[nonsugertea7821/CMT](https://github.com/nonsugertea7821/CMT) の `cscl/` と `cscl.yaml` を取り出し、このリポジトリで育てるための出発点。

- 取得元のコミット: `4c91897e2c1b761f573e5e2b9ce52eead55f5c1f`（履歴は持ち込んでいない）
- `cscl/library/` … CSCL 自身で書いた層（signature, ontology, syntax, runtime, std, ja_basic, en_basic）
- `cscl/bootstrap/` … stage0 の評価器（型検査器・実行検査・表示）
- `cscl/design/`, `cscl/notes.yaml` … 設計の主張とメモ
- `cscl/trial/` … 試作
- `cscl.yaml` … 体系の読み込み設定

## 未整理の点
`cscl.yaml` は CMT の `exp/src/*.yaml`（実験の体系）、`exp/tests/*.yaml`、`exp/experiments/results`、`exp/src/exp_check.py` を参照している。
これらは CMT に残したまま取り込んでいないので、このリポジトリ単独で検査を回すには、参照の整理か、必要な分の取り込みが要る。
