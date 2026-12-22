# 記憶ドメインの試作: 記録の種類を必須にし、記録を CSCL の個体と事実で書く

記録: node:mem_o_lean_285（記憶の外部化と畳み込み）の手順 2〜5 の最初の試作。

## 順序の注記

試作（種類のノード、12 件の記録、検査器での実行）を先に作り、この README をあとに書いた。事前登録の順序（README が最初の commit）に従っていない。手順と測る量を、試作の経過とあわせて、ここに置く。結果は、後の commit の `results/results.md`。

## 調べること

1. 記録の種類（人の原文・私の復元・測定・決定・開いた問い）を、ノード（種類）にして、記録を、種類を 1 つ持つ個体にする。型検査器が、種類を全域関数として検査するか。
2. 「決定は、根に着く（参照の連鎖で、根の記録に到達する）」を、法則として書いて、型検査器が検査するか。
3. 記録の本文を引く手順（キーの一覧、キーから本文と参照の連鎖を引く）と、読込量の測定。
4. 変異検査: 記録を壊す変更を 7 通り作り、検査器が検出するか。
5. Exit Check（`exp/exit-check`）の 10 検査に通るか。

## 手順

1. `experiments/memory_domain/records.yaml` に、記録（種類 `is`・識別子 `id`・参照先 `refs`）を書く。原文と表示語は書かない。
2. `cscl build-memory` が、`cscl/library/memory/memory.yaml` の個体と事実と法則を書く。
3. 検査: `cscl tc`。
4. 引き出し: `cscl recall keys`（キーの一覧）、`cscl recall KEY`（参照の連鎖）、`cscl recall about 概念`（逆引き）、`cscl recall measure`（読込量）。索引性の検査は `cscl index-check`。
5. 変異検査: `mutate_memory.py`（M0〜M7）。
6. Exit Check: `exit_check.py --base origin/main --head <この worktree>`。

## 置いた仮定（私が置いた）

- 記録の識別子は `mem_` で始める（識別子は全領域で共通。`r_root` が関係として既にあり、衝突した）。
- 種類どうしの区別は、「どの種類の記録を述べるか」（`mod: {of: [v_refer, from], with: 種類}`）で書く。導出・前提・要求の動詞は、端の種類が合わず、検査器が却下した。
- 参照は、事実 `{is: v_refer, from: 記録, to: 記録}` で書く（本文中の識別子ではない）。

## 追記（2026-12-19）: 記録は自然言語を持たない
記録の個体は、種類だけを持ち、表示語（display）と本文（val.text）を持たない。内容は、概念（領域の個体・ノード）と他の記録への参照（`v_refer`）で表す。
理由: 自然言語は同義と多義を持つので、目的（一意に記述する）に合わない。本文は、読む範囲も増やす（規範）。
- `records.yaml`: 記録（種類・識別子・参照先）。`cscl build-memory`: memory.yaml の記録と参照を、records.yaml に合わせる（法則と関係は保つ。`--check` で、一致だけ確かめる）。Python 版（`records.py`・`build_memory.py`・`recall.py`・`test_index.py`・`mutate_memory.py`）は、Rust 版との一致を確かめた基準として残す。
- `m_record` の親を、文章（passage。字そのもの）から、概念体系制御言語で書かれる情報（`information_entity_express_from_cscl`）に変えた。種類 `m_quote`（人の原文）を外し、`m_recon` を `m_interp`（私の解釈）にした。
- 検査（`cscl/bootstrap/memory/check_memory.py`）: 記録が display・val.text を持てば違反。記録は参照先を 1 つ以上持つ。報告が写すカノンの版は、カノンの参照先の整列した要約（`val.sig`）。
- 結果: `results/no_text.md`。
