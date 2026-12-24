## cscl: 統合の実行ファイル

bootstrap の道具は、1 つの実行ファイル `cscl`（`cscl/bootstrap/cscl/`）にまとめた。`cargo build --release` で作り、`cargo test --release` で検査する。
出力は 1 件 1 行で、`[STATE] key:value / key:[a, b]`（STATE は OK・FAIL・INFO。`src/report.rs`）。フックの JSON、`--json`、`--dump-facts`、`--expr`、`tree-hash`、`eval`、生成物とカノンの本文は、データとしてそのまま出す。
ルートは環境変数 `CSCL_ROOT`（無ければ実行ファイルの位置から）、設定ファイルは `CSCL_CONFIG`、記憶の置き場は `CSCL_MEMORY_DIR`。

| サブコマンド | 役割 |
|---|---|
| `tc [--expr ID] [--dump-facts]` | 型検査器 |
| `eval` | 法則の評価 |
| `run-check`・`worlds-check` | 実行の検査 |
| `gen-sig-class` | 構造の類の生成 |
| `explain-all`・`turn-ref`・`gen-claude-block`・`heartbeat-prompt`・`reread`・`tree-hash`・`turn-origin` | カノン |
| `canon-hook`・`shared-write-guard`・`lean-warn`・`adr-warn` | フック。入口は `.claude/hooks/cscl.sh` |
| `exit-check [--measure]` | Exit Check |
| `classify` | 三分類 |
| `limits`・`adr-negation`・`refs` | 限界・ADR の否定形・参照の検査 |
| `find` | 検索・索引 |
| `recall`・`build-memory`・`index-check` | 記憶ドメインの読み出し・生成・索引性の検査 |
| `nl-scan` | コード・設定の中の自然言語の直書きを数える（C4.9。辞書 ja_dict だけが自然言語を持つ） |
| `mutate-memory`・`mutate-acceptance`・`mutate-exec`・`mutate-interp`・`mutate-exit` | 変異検査（作業ツリーを書き換えるので、単独で走らせる） |

実験の記録の Python（`experiments/*/run*.py`、`experiments/*/measure*.py`、`cscl/trial/*.py` など）は、そのときの手順として残す。
