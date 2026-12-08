# 0003. cscl.yaml を言語の層だけに絞る
- 状態: 採択
- 日付: 2026-12-08

## 背景
CMT から取り込んだ `cscl.yaml` は、CMT の `exp/src/*.yaml`（実験の体系）、`exp/tests`、`exp/experiments/results`、検査器 `exp/src/exp_check.py` を参照していて、このリポジトリ単独では検査が回らなかった。
`cscl/design/claims.yaml` は、CMT の `exp.` の概念（決定・仮説・観察）を約1,850か所で使っていて、切り離せなかった。

## 決定
`cscl.yaml` の範囲を、言語の層（`cscl/library/` の signature・ontology・syntax・runtime・std・ja_basic・en_basic）だけに絞る。`include`・`runs`・`checkers` は空にする。
`cscl/design/claims.yaml` は、履歴として置くだけにして、検査の範囲に入れない。CI は、型検査と世界の対称性の確認（`cscl/bootstrap/runtime/test_worlds.py`）を回す。

## 結果・影響
- ノード267、動詞の語根35、役割4で、型検査と世界の対称性の確認が通る。
- 設計の記録は、`claims.yaml` ではなく、この ADR で持つ。`claims.yaml` の中身（言語の設計の決定と観察）を、どう扱うかは、決めていない。
- `cscl/trial/` が CMT の `exp/` に依存するかは、未確認。

## 検討した他の案
- `exp` の概念を最小限で `cscl/` 側に定義し、`claims.yaml` を載せ替える: 設計の記録を体系の中で持つなら必要だが、仮説駆動をやめる方針と合わないので、今は採らない。
