#!/usr/bin/env python3
"""ハートビート（定期実行）の本文を生成する。本文は固定の短い文で、目的・規範・制約・次の作業の中身を持たない。中身は、カノン（CLAUDE.md の生成区画）と記憶から、起こされた側が引く（#296 案 A）。
使い方: python3 cscl/bootstrap/canon/heartbeat_prompt.py            本文を標準出力へ
        python3 cscl/bootstrap/canon/heartbeat_prompt.py --check    cscl/bootstrap/canon/heartbeat_prompt.txt が、生成した本文と一致するか（終了コード 0 = 一致）
        python3 cscl/bootstrap/canon/heartbeat_prompt.py --write    heartbeat_prompt.txt を書き直す
アカウント側の本文との一致（案 C）は、セッションの中で、get_trigger の本文を `--check-file FILE` に渡して調べる。"""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
TXT = Path(__file__).with_name("heartbeat_prompt.txt")

PROMPT = """ハートビート。次の順に進める。中身（目的・規範・制約・次の作業）は、ここに書かず、カノンと記憶から引く。
1. 人の新しい発言を先に読む（チャットと GitHub のコメント。[SYSTEM NOTIFICATION] は人の入力ではない）。圧縮のあとは、トランスクリプトの最近の人の発言を読む。
2. 作業ツリーを `git -C /home/user/CSCL worktree list` で探し（ブランチ impl/canon、無ければ main の最新）、その CLAUDE.md の先頭の生成区画（カノン）を読む。`python3 cscl/bootstrap/canon/turn_ref.py --brief --session heartbeat` を実行する（フックが働くセッションでは自動）。
3. 記憶（リポジトリの cscl/library/memory/memory.yaml。キーの一覧は CLAUDE.md の生成区画。移行前の記録は、同じ場所の archive/MEMORY.md の末尾）を読み、開いた問い（m_open）のうち、目的の順序で先頭のものを進める。無ければ、issue #2 の未完了の項目。
4. 作業の前後に Exit Check（`python3 cscl/bootstrap/exit_check/exit_check.py --base origin/main --head .`）。FAIL はその場で直す。
5. 人が外すまで、main への push、PR のマージ・ready-for-review、force-push、他人のデータの削除をしない（記憶の「共有状態の制約」）。
6. 終わりに、記憶（リポジトリの archive/MEMORY.md、移行後は memory.yaml）へ追記して commit し、数・事実・限界をチャットに短く出す。
"""


def main():
    if "--write" in sys.argv:
        TXT.write_text(PROMPT, encoding="utf-8"); print("書いた:", TXT.name, len(PROMPT), "文字"); return
    if "--check" in sys.argv or "--check-file" in sys.argv:
        f = Path(sys.argv[sys.argv.index("--check-file") + 1]) if "--check-file" in sys.argv else TXT
        ok = f.exists() and f.read_text(encoding="utf-8").strip() == PROMPT.strip()
        print(f"{f} は、生成した本文と" + ("一致" if ok else "違う（heartbeat_prompt.py --write、または、アカウント側の本文の更新）"))
        sys.exit(0 if ok else 1)
    print(PROMPT, end="")


if __name__ == "__main__":
    main()
