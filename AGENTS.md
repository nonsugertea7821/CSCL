# CSCL での Codex の作業

作業開始時にリポジトリ直下の [CLAUDE.md](CLAUDE.md) を全文読み、書き方・実験・証明・設計・issue と PR の運用を含むすべての取り決めを Codex にも適用する。共通ルールの更新先は CLAUDE.md とする。

## Claude との引き継ぎ

- [ロードマップ #2](https://github.com/nonsugertea7821/CSCL/issues/2)、担当 issue と親 issue の最新コメント、関連する PR・実験ブランチ、[ADR 一覧](docs/adr/README.md)と該当する ADR を確認する。提案・採択・置き換えを区別する。
- 作業前に手元の差分と GitHub の進捗を照合する。Claude が進めている作業と重なるときは、既存の記録を保ち、担当範囲と起点のコミットを明確にする。共有の issue を編集する直前に再取得し、他の人の追記とチェック状態を保つ。
- 実験の設計と実行、複数の具体案と測定結果の記録は自律的に進める。案が揃った時点で報告する。判定と親のチェックは人が行い、第一原理の抽象化と言語設計は共著で行う。
- 引き継ぎには、対象 issue、ブランチ、コミット、記録の場所、実行した検査と結果、次に確かめる事項を含める。

## Codex での検査

.claude/settings.json の PostToolUse が自動実行されない環境では、以下をリポジトリ直下から明示的に実行する。

- Lean の編集後は各ファイルに対して次を実行する。FILE.lean を対象のパスに置き換える。警告が出たら、本来の命題に対して何を証明したかを確認し、実行で確かめられることを実行する。

  ```sh
  python3 -c 'import json,sys; print(json.dumps({"tool_input":{"file_path":sys.argv[1]}}))' FILE.lean | python3 .claude/hooks/lean_warn.py
  ```

- ADR の編集後は ADR 0001 と docs/adr/README.md に照らして読み、各 ADR に対して `python3 cscl/bootstrap/limits/check_adr_negation.py docs/adr/FILE.md` を実行する。
- 実験の結果は `python3 cscl/bootstrap/limits/check_limits.py FILE` と `python3 cscl/bootstrap/limits/check_limits.py --issue N` で検査し、本文とコメントも読む。実行で解消できる限界は実行して解消する。残る限界の証明先と issue の終了条件は CLAUDE.md に従う。
- コードを変更したときは .github/workflows/ の現行の検査と変更箇所に応じた検査を実行する。
