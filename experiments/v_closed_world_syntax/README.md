# 実験V: 閉世界の形を言語で書く構文（issue #27）

**事前登録。** 設計項目なので、案の良し悪しは判定しない。複数の案を、仮定を置いた具体的な形で作り、現在の検査器・実行器にかけた結果を記録する。

## 調べたこと
現在の言語は、閉世界を `{is: v_presume, from: runtime, to: closed_world}` の1形でだけ書ける（world = {world, closed_world}）。
Clark の完備化（completion axiom）、モデル選択の原理（完全モデル／安定モデル）、関係ごとの閉鎖を書く形を、現在の文法に足すとき、(1) 検査器・実行器の検査が通るか、(2) 通すのに検査器・実行器の何を変える必要があるか、(3) 現在の法則（213 本の規則）が否定を使う関係の数、を測る。

## 仮定（案ごと）
- 案 A（世界の語を足す）: `world` の語に `completion_world`（Clark の完備化を前提とする世界）と `perfect_world`（完全モデルを選ぶ世界）を `extends: world` で足す。領域は `v_presume` で選ぶ（現在と同じ形）。
- 案 B（関係ごとの閉鎖の動詞）: 動詞 `v_close`（`extends: v_refer, from: domain, to: <関係>`）を足す。`{is: v_close, from: runtime, to: neg}` のように、否定される関係ごとに閉鎖を述べる。
- 案 C（案 A と案 B の併用）: 世界の語は `closed_world` のまま、モデル選択だけを動詞 `v_select`（`to: model_kind` の語 `perfect_model` / `stable_model`）で述べる。

## 手順（run.py）
1. 現在のリポジトリを一時ディレクトリに複製する。
2. 案ごとに、syntax.yaml（と runtime.yaml の事実）だけを書き換える変更（「文法だけ」）を当て、type_checker.py、test_worlds.py、sig_class 設定の検査を走らせ、終了コードと最後の行を記録する。
3. 通らなかったとき、検査器・実行器の名前表（KEYWORDS、WORLDS）に語を足す変更（「コードも」）を当てて、同じ3検査を走らせ、足した行数を記録する。
4. 法則の規則のうち、否定を assume に含むものの数と、否定される関係の種類数・内訳を数える（案 B が何本の閉鎖を要するかの目安）。

## 測る量
3検査それぞれの終了コード（案 × {文法だけ, コードも}）、コード変更の行数、否定を使う規則数と関係の種類数。

## 判定
しない。数と事実、限界を記録する（`results/results.md`、`results/proposals.md`）。
