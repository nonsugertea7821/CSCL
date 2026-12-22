# CSCL

カノン（目的・規範・記憶の定義と記憶の入口）と手順（docs/procedures.md）は、セッション開始のフック（`.claude/settings.json` の SessionStart、`cscl canon-hook`）が出す。出す手順は、origin/main の版。
フックが働いていないとき（古いブランチで始めたセッションなど）は、`git fetch origin` のあと、次を読む。
- カノン: `cscl/bootstrap/cscl/target/release/cscl gen-claude-block --print`（無ければ `cscl/bootstrap/cscl` で `cargo build --release`）
- 手順: `git show origin/main:docs/procedures.md`
- ハートビートの本文: `git show origin/main:cscl/bootstrap/canon/heartbeat_prompt.txt`
