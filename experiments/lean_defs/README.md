# 解釈と規範の Lean での証明

注記: README は、Interp.lean、Norm.lean、Reach.lean を書いて、Lean が通ったあとに書く。命題は、node:mem_o_lean_286 の定義（CSCL の法則）に合わせて、書く前に決めた。

## 調べたこと
CSCL で定義した解釈の要請（Q6 多義なし、Q7 同義なし、Q8 全域）と、規範（N1 扇出の上限、N2 理解の範囲の上限）について、定義から導ける命題を、Lean で証明する。

## 命題
- Interp.lean: κ : C → K（式を最後まで展開した類）が全射のとき、Q6 ∧ Q7 ∧ Q8 ⇒ 命名のある語から類への全単射 g で、ν w x ならば g w = κ x となるものがある。逆に、すべての語に命名があり、そのような g があれば Q6 ∧ Q7 ∧ Q8。
- Norm.lean: 扇出 ≤ b なら、n 歩以内に届く先の（重複を含む）列の長さ ≤ b + b² + … + bⁿ（S b n）。影響範囲の例: N 点で、0 以外のすべてが 0 だけを参照すると、扇出は 1 以下で、0 を参照する点の数は N − 1。
- Reach.lean: 辺が階数を真に下げる（非巡回）なら、階数 ≤ d の x から推移閉包で届く先は、d 歩以内の先に入る。N1 ⇒ N2: その列の長さ ≤ S b d。

## 手順
`~/.elan/toolchains/leanprover--lean4---v4.37.1/bin/lean Interp.lean`（Norm.lean、Reach.lean は `LEAN_PATH=.` で、Norm を先にコンパイル）。Mathlib を使わない（全単射などは、自前の定義 Inj・Surj・Bij）。`set_option autoImplicit false`。
