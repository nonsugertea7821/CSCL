# 実験AT 結果: 実行の法則 step・frame の Lean での形式化と証明（issue #17）

1. **調べたこと**: `runtime.py` の `Machine.step`（閉世界）を Lean の関係 `Step` に書き、決定性、frame、post の上書き、状態を変える歩の範囲、述べた文の読みの鏡を証明できるか。
2. **資料**: `Statements.lean`（事前登録）、`Proofs.lean`（証明）。Lean 4.36、標準ライブラリのみ。文は `Nat × List Nat`、状態は文から `Option Bool`、読みは 真・偽・述べられていない、post は前から順に適用。
3. **規模**: 命題 5、補題 1（`frame_gen`）。

4. **語ごとの答え**

| 命題 | 結果 | `#print axioms` |
|---|---|---|
| step_det（1 歩は決定的） | 証明できた | 公理なし |
| frame（post に出ない文は変わらない） | 証明できた | propext |
| post_overwrites（post に出る文の結果は元の状態によらない） | 証明できた | propext、Classical.choice、Quot.sound |
| change_only_post（状態を変える歩は post に出る文だけを変える） | 証明できた | propext、Classical.choice、Quot.sound |
| mirror（述べた文の真・偽の読みは鏡） | 証明できた | propext |

5. **読めること**
   - `sorry` なし。公理は Lean の標準の公理だけ。
   - 事実: `step_det` は、`Step` の定義（post を適用した状態に等しい）から、定義を書き換えるだけで通った。決定性は、`Step` の定義に入っている（選んだ束縛が決まれば、次の状態が決まる）。動詞の選び方（`choice`）が決まる、という主張ではない。
   - 事実: 法則 frame は、post を前から順に適用する定義の上の帰納法で通った。post に同じ文が複数あるときは、後の述べ方が残る（`post_overwrites` は、その文の結果が元の状態によらないことだけを言う）。
   - 事実: 実装側の対応は、実験 diff-sim-runtime（#36）の 20,000 世界で、`Machine.step` と `sim.py` が一致している。この Lean の `Step` と実装の突き合わせは、していない。
6. **限界**: 束縛が別の個体であること、個体の種類、法則の検査、停止（halt）、動詞の選び方（choice）は含めない。文の位置は `List Nat` で、実装の `from`・`to`・`new` の 3 つ（#17 の注記）は、この形式化では区別しない。
7. **記録の場所**: ブランチ `exp/at-step-frame-lean`、`experiments/at_step_frame_lean/`。
