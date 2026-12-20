# rs_eval: 法則の評価の Rust 版

`type_checker.py` の `evaluate`（導く文を層ごとに閉じ、求める文の違反を返す）を、Rust で行う。意味は `evaluate_py` と同じ。
Python は、識別子を整数に直して標準入力に渡し、違反と導かれた文を標準出力から読む（依存の crate はない）。

    cargo build --release --manifest-path cscl/bootstrap/type_checker/rs_eval/Cargo.toml

作った実行ファイル（`target/release/cscl_eval`、git に入れない）があれば、`evaluate` はそれを使う。無ければ Python 版を使う。
環境変数 `CSCL_EVAL=py` で、Python 版に固定できる。
Python 版との一致は `python3 cscl/bootstrap/type_checker/test_rs_eval.py`（乱数の規則 400 個）で確かめる。

Python 版（`evaluate_py`）は、基準の実装として残す（本番の経路ではない）。実行ファイルが無いとき、`evaluate` は `cargo build --release` を 1 回試し、cargo も無ければ警告を出して Python 版に戻る。
信頼の基点は、評価の意味を Lean で書いたものに移す（記憶の開いた問い `mem_o_eval_lean`）。移ったあとで、Python 版を残す理由を見直す。
