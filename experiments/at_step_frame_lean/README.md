# 実験AT: 実行の法則 step・frame の Lean での形式化と証明（issue #17、M3）

事前登録。この README と `Statements.lean`（証明は `sorry`）が最初の commit。証明と結果は後の commit。判定は人が行う。

## 調べたこと
`runtime.py` の `Machine.step`（閉世界）を、Lean の関係 `Step` として書き、(1) 1 歩が決定的、(2) 法則 frame（post に出ない文は変わらない）、(3) post に出る文の結果は元の状態によらない、(4) 状態を変える歩は post に出る文だけを変える、(5) 述べた文の真・偽の読みが鏡の関係、を証明できるか。

## 範囲
動詞の選び方（`choice`）の決定性は、設計の項目で、この実験の範囲外。個体の種類（束縛の制限）、束縛が互いに別の個体であること、法則の検査（`check_laws`）、停止（`halt`）は含めない。文は `Nat × List Nat`（関係と位置）、状態は文から `Option Bool`。実験 diff-sim-runtime（#36）の突き合わせが、同じ意味論を実装側で確かめている。

## 手順
`Statements.lean`（最初の commit）→ `Proofs.lean` → `results/results.md`。通らないときは CLAUDE.md の手順1〜5。
