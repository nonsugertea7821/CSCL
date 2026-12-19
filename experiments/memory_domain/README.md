# 記憶ドメインの試作: 記録の種類を必須にし、記録を CSCL の個体と事実で書く（#285）

issue: #285（記憶の外部化と畳み込み）の手順 2〜5 の最初の試作。

## 順序の注記

試作（種類のノード、12 件の記録、検査器での実行）を先に作り、この README をあとに書いた。事前登録の順序（README が最初の commit）に従っていない。手順と測る量を、試作の経過とあわせて、ここに置く。結果は、後の commit の `results/results.md`。

## 調べること

1. 記録の種類（人の原文・私の復元・測定・決定・開いた問い）を、ノード（種類）にして、記録を、種類を 1 つ持つ個体にする。型検査器が、種類を全域関数として検査するか。
2. 「決定は、根に着く（参照の連鎖で、根の記録に到達する）」を、法則として書いて、型検査器が検査するか。
3. 記録の本文を引く手順（キーの一覧、キーから本文と参照の連鎖を引く）と、読込量の測定。
4. 変異検査: 記録を壊す変更を 7 通り作り、検査器が検出するか。
5. Exit Check（`exp/exit-check`）の 10 検査に通るか。

## 手順

1. `experiments/memory_domain/records.py` に、記録（種類・識別子・表示語・本文・参照先）を書く。人の発言は原文。
2. `build_memory.py` が、`cscl/library/memory/memory.yaml` の個体と事実と法則を書く。
3. 検査: `python3 cscl/bootstrap/type_checker/type_checker.py`。
4. 引き出し: `recall.py keys`（キーの一覧）、`recall.py KEY`（本文と参照の連鎖）、`recall.py measure`（読込量）。
5. 変異検査: `mutate_memory.py`（M0〜M7）。
6. Exit Check: `exit_check.py --base origin/main --head <この worktree>`。

## 置いた仮定（私が置いた）

- 記録の識別子は `mem_` で始める（識別子は全領域で共通。`r_root` が関係として既にあり、衝突した）。
- 種類どうしの区別は、「どの種類の記録を述べるか」（`mod: {of: [v_refer, from], with: 種類}`）で書く。導出・前提・要求の動詞は、端の種類が合わず、検査器が却下した。
- 参照は、事実 `{is: v_refer, from: 記録, to: 記録}` で書く（本文中の識別子ではない）。
