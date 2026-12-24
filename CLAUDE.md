# CSCL

- カノン（目的と規範）: `memory/canon.cscl`。記録: `memory/log.cscl`。どちらも CSCL で書く。書き方は `cscl/state.md`。
- セッション開始のフックが、カノンと、まだ果たされていない目標（`open_aim`）を出す。フックが働いていないときは、`memory/canon.cscl` を読み、`sh cscl/memory.sh` を実行する。
- 人の発言を受けたら、その理解を `interpretation` で、作業をしたら、その内容を `report` で `memory/log.cscl` に足す。書くには `sh cscl/note.sh 種類 名前 根拠 "英語の文"` を使う（使い方は `cscl/ground.md`）。目標を果たした報告には `meeting(目標)` を付ける。終わりのフックが確かめる。
- 発言の原文は、リポジトリに入れない（公開されているため）。
- push の前に `sh .claude/hooks/cscl.sh check` を通す。main への push・マージ・強制 push は、人がする。
- 道具は Rust で書く。原稿に Lean を直接書かない。
