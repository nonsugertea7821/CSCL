# CSCL

- カノン（目的と規範）: `memory/canon.cscl`。記録: `memory/log.cscl`。どちらも CSCL で書く。書き方は `README.md`。
- セッション開始のフックが、カノンと、まだ果たされていない目標（`open_aim`）を出す。フックが働いていないときは、`memory/canon.cscl` を読み、`sh cscl/run.sh memory` を実行する。
- 人の発言を受けたら、その理解を `interpretation` で、作業をしたら、その内容を `report` で `memory/log.cscl` に足す。書くには `sh cscl/run.sh note 種類 名前 根拠 "英語の文"` を使う。目標を果たした報告には `meeting(目標)` を付ける。終わりのフックが確かめる。
- 発言の原文は、リポジトリに入れない（公開されているため）。
- push の前に `sh .claude/hooks/cscl.sh check` を通す。main への push・マージ・強制 push は、人がする。
- コミットの 1 行目は、コマンドの出力と同じ形の英語にする: `[BREAKING|EXTENDING|KEEPING] of:対象 / key:value / key:[a, b]`。保証が減る変更と、通っていたものが断られる変更は `BREAKING`。記憶は、それを生んだ変更と同じコミットに入れる。push のときにフックが形を確かめる。ライブラリと配置の規範については、種類が実際の変更より弱くないかも確かめる（`sh cscl/run.sh compare origin/main library`）。
- 道具は Lean（`cscl/backend/Text/Exchange/Order/`）か Rust で書く。シェルは入口（`cscl/run.sh`・`cscl/run.cmd`）だけにする。原稿に Lean を直接書かない。
- 検査（`check`）は数分かかる。裏で動かし、その間はリポジトリのファイルを変えない。記憶の記録と辞書だけの変更なら、言語の検査は前の結果を使うので短い。
