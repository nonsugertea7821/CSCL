# rs_eval: 法則の評価の Rust 版

`type_checker.py` の `evaluate`（導く文を層ごとに閉じ、求める文の違反を返す）を、Rust で行う。意味は `evaluate_py` と同じ。
Python は、識別子を整数に直して標準入力に渡し、違反と導かれた文を標準出力から読む（依存の crate はない）。

    cargo build --release --manifest-path cscl/bootstrap/type_checker/rs_eval/Cargo.toml

作った実行ファイル（`target/release/cscl_eval`、git に入れない）があれば、`evaluate` はそれを使う。無ければ Python 版を使う。
環境変数 `CSCL_EVAL=py` で、Python 版に固定できる。
Python 版との一致は `python3 cscl/bootstrap/type_checker/test_rs_eval.py`（乱数の規則 400 個）で確かめる。

Python 版（`evaluate_py`）は、基準の実装として残す（本番の経路ではない）。実行ファイルが無いとき、`evaluate` は `cargo build --release` を 1 回試し、cargo も無ければ警告を出して Python 版に戻る。
信頼の基点は、評価の意味を Lean で書いたものに移す（記憶の開いた問い `mem_o_eval_lean`）。移ったあとで、Python 版を残す理由を見直す。

## cscl: 統合の実行ファイル

bootstrap の道具は、1 つの実行ファイル `cscl`（`cscl/bootstrap/cscl/`）にまとめた。`cargo build --release` で作り、`cargo test --release` で検査する。
ルートは環境変数 `CSCL_ROOT`（無ければ実行ファイルの位置から）、設定ファイルは `CSCL_CONFIG`、記憶の置き場は `CSCL_MEMORY_DIR`。

| サブコマンド | 役割（元の Python） |
|---|---|
| `tc [--expr ID] [--dump-facts]` | 型検査器（type_checker.py・check_memory.py） |
| `eval` | 法則の評価（rs_eval） |
| `run-check`・`worlds-check` | 実行の検査（runtime.py・test_worlds.py） |
| `gen-sig-class` | 構造の類の生成（gen_sig_class.py） |
| `explain-all`・`turn-ref`・`gen-claude-block`・`heartbeat-prompt`・`reread`・`tree-hash`・`turn-origin` | カノン（bootstrap/canon/*.py） |
| `canon-hook`・`shared-write-guard`・`lean-warn`・`adr-warn` | フック（.claude/hooks/*.py）。入口は `.claude/hooks/cscl.sh` |
| `exit-check [--measure]` | Exit Check（exit_check.py） |
| `classify` | 三分類（experiments/trichotomy） |
| `limits`・`adr-negation`・`refs` | 限界・ADR の否定形・参照の検査 |
| `find` | 検索・索引 |
| `recall`・`build-memory`・`index-check` | 記憶ドメインの読み出し・生成・索引性の検査 |
| `nl-scan` | コード・設定の中の自然言語の直書きを数える（C4.9。辞書 ja_dict だけが自然言語を持つ） |
| `mutate-memory`・`mutate-acceptance`・`mutate-exec`・`mutate-interp`・`mutate-exit` | 変異検査（作業ツリーを書き換えるので、単独で走らせる） |

Python 版は、Rust 版との一致を確かめた基準として残す。信頼の基点を Lean に移したあとで、残す理由を見直す（`mem_o_eval_lean`）。

### Python のまま残すもの

- 基準（Rust 版との一致を確かめた Python 版）: `cscl/bootstrap/` 以下と `.claude/hooks/` の Python、`experiments/` の `recall.py`・`build_memory.py`・`mutate_*.py`・`classify.py`・`explain_all.py` など。CI は `test_rs_eval.py` と、`type_checker.py` の出力が `cscl tc` と一致することを走らせる。
- 実験の記録（そのときの手順を残す。結果は各 `results/` にある）: `experiments/*/run*.py`、`cscl/trial/*.py`、`experiments/display_dict/*.py`（辞書への 1 回限りの移行道具）、`build_exec.py`・`build_norm*.py`・`build_obsk.py`（表示語を書く旧い生成器。ADR 0018 のあとは、そのままでは検査に通る YAML を作らない）、`explain_stripped.py`・`measure_obsk.py`。
