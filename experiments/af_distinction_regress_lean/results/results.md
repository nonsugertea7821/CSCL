# 実験AF 結果: 構造による区別は後退するか（Lean、issue #39）

## 調べたこと
軸や概念の違いを、他の概念への関係で書くとき、その相手を区別する根拠が、無限に後退するか。有限で終わるなら、終点は何か。`one_structure` が使う同値（式を最後まで展開して同じ）を、最大の双模倣 `Twin` として Lean で書き、証明できるかを調べた。判定はしない。

## 資料
`Statements.lean`（事前登録。主張7つ、証明は `sorry`）と `Proofs.lean`（証明）。Lean 4.36、標準ライブラリのみ。`Proofs.lean` の主張は、`Statements.lean` と文字列で同じ（`theorem`・`def` から `:=` まで、空白を除いて照合した）。事前登録の commit は、型の注釈（`(i a b : Nat)`）が足りずコンパイルできなかったので、注釈を足す commit を分けた（主張は変えていない）。補題 `bisim_nodist`・`swapσ`・`swap_hr` を足した。

## 規模
主張 7（`twin_iff_no_witness`、`dist_base`、`uniform_all_twin`、`automorphism_twin`、`twin_unfold`、`symmetric_issuer`、`asymmetric_issuer`）。`sorry` 0。公理: `symmetric_issuer` は propext、`twin_iff_no_witness`・`asymmetric_issuer` は propext・Classical.choice・Quot.sound。

## 語ごとの答え（証明できた命題）
| 命題 | 内容 |
|---|---|
| `twin_iff_no_witness` | `Twin S x y` ⇔ すべての深さ k で、区別の根拠 `Dist S k x y` が偽。区別がある（`Twin` が偽）なら、有限の深さ k の根拠がある |
| `dist_base` | 深さ k の根拠があれば、リテラルが違う、または参照の数が違う2つのノードが、体系にある |
| `uniform_all_twin` | すべてのノードが、同じリテラルと同じ参照の数を持つ体系では、どの2つも `Twin` |
| `automorphism_twin` | ノードの置き換え σ が、リテラルと参照を保つなら、`Twin S x (σ x)` |
| `twin_unfold` | `Twin S x y` ⇔ リテラルが同じ、参照の数が同じ、同じ位置の参照先がすべて `Twin` |
| `symmetric_issuer` | 円・ドル・日本・米国（円は日本を、ドルは米国を参照）で、リテラルがすべて同じなら、円とドルも、日本と米国も `Twin` |
| `asymmetric_issuer` | 日本のリテラルだけが違えば、円とドルは `Twin` でない |

反例を作った命題、判定できなかった命題は、なし。

## 読めること
- 区別の根拠は、有限の深さで終わる（`twin_iff_no_witness`）。無限には後退しない。
- 終点は、リテラルの違いか、参照の数の違いである（`dist_base`）。体系のどこにもこの違いがなければ、どのノードも区別できない（`uniform_all_twin`）。
- 参照の相手を区別できなければ、参照だけでは区別できない（`symmetric_issuer`）。円とドルが、日本と米国という、何も書かれていない2つの概念を参照しても、円とドルは区別できない。日本と米国の側に、リテラルか参照の数の違いが要る（`asymmetric_issuer`）。
- 新しい概念 n が、既存の概念 m と区別できるのは、リテラルが違う、参照の数が違う、同じ位置の参照先の組に `Twin` でないものがある、のいずれかのとき（`twin_unfold`）。3つ目は、すでに区別されている概念への参照の組み合わせで、新しい原子を足さない。1つ目と2つ目は、新しい原子（リテラル、参照の数のパターン）を足す。

## 限界
- `one_structure` の実装（`sig_classes`）と `Twin` が同じ同値を与えることは、証明していない。実装は、参照の並びを整列して多重集合にするが、ここは順序つきのリスト。対応の確認は、#36 の差分検査の方針で、別に行う。
- `one_name`（含意を使って式を比べる法則）は入れていない。
- 式は、リテラルの形と参照だけ。ノードの親子（`extends`）、法則は入れていない。
- `Twin` は、参照が輪になる体系も許す。区別の根拠が有限であることは、輪の有無に依らず、証明できた。
- 「原子を足す操作」が、設計として何であるべきかは、この実験では扱わない。原子の違いが区別の終点であることまでを、証明した。

## 記録の場所
ブランチ `exp/af-distinction-regress-lean`、`experiments/af_distinction_regress_lean/`（README、Statements.lean、Proofs.lean、results/results.md）。
