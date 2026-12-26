# CSCL

概念を一意に記述し、一意に解釈し、一意に実行するための言語です。

原稿は「何であるか」と「何であるべきか」だけを書きます。道具は、書いたことどうしが矛盾しないか、1 通りに読めるかを確かめ、プログラムの原稿からは、OS が直接動かせる実行ファイルを書き出します。

- **概念は類と種差だけで書く。** 名前を外すと区別できないものは、同じものとして拒みます。
- **正しさは Lean が確かめる。** ただし、原稿に Lean は書きません。
- **自然言語は辞書だけが持つ。** 原稿から文を作り、その文が 1 通りに読めることも確かめます。

> **開発中です（0.1.0 より前）。** 構文も命令も変わることがあります。[今できること](#今できること)を先に見てください。

## 必要なもの

- x86-64 の Linux（書き出したプログラムを動かすのにも要ります）
- `sh`、`git`、`curl`
- [Rust](https://rustup.rs/)（検査とフックの道具を作ります）

Lean は、最初に使うときに、決まった版（`cscl/lean-toolchain`）が [elan](https://github.com/leanprover/elan) で入ります。場所は `~/.elan` です。

## 始め方

```bash
git clone https://github.com/nonsugertea7821/CSCL.git
cd CSCL
sh cscl/domain.sh domain/processor
```

最後の命令は、CPU の働きを書いた領域を読んで確かめます。初回は、Lean の取得と道具の組み立てで数分かかります。`hold_together:yes` が出れば、使えます。

## 使い方

### 1. 決まりを書いて、問う

領域は、1 つのディレクトリです。原稿（`.cscl`）と、英語の辞書（`en.lexicon`）を置きます。

```bash
mkdir domain/account
cat > domain/account/account.cscl <<'EOF'
session, account, attempt = object
belongs_to = morphism(session, account)
failed     = morphism(attempt, account)

locked   = account { failed[3..](attempt, _) }
no_entry = session[all] : session { belongs_to[0](_, locked) }
EOF
cat > domain/account/en.lexicon <<'EOF'
noun session "session" with plural
noun account "account" with plural
noun attempt "attempt" with plural
verb belongs_to "belong" s before to
verb failed "fail" s
noun locked "locked" of account
EOF
sh cscl/domain.sh domain/account
```

3 回以上失敗した口座が `locked` で、どのセッションも `locked` の口座には属さない、と書いてあります。読んだ結果は、英語の文で返ります。

```
[OK] record:no_entry / every session is a session which belongs to no locked account
[INFO] facts:1 / hold_together:yes / size:1
```

書いたことから、別のことが出るかを問えます。5 回失敗した口座でも同じか。2 回ではどうか。

```bash
sh cscl/domain.sh domain/account en 'why "session[all] : session { belongs_to[0](_, account { failed[5..](attempt, _) }) }", "session[all] : session { belongs_to[0](_, account { failed[2..](attempt, _) }) }"'
```

5 回のほうは `[YES]` と、その理由になった決まり（`reason`）が返ります。2 回のほうは `does_not_follow` と、そうならない例（`case`）が返ります。

### 2. プログラムを書いて、動かす

```bash
sh cscl/new.sh domain/hello
sh cscl/write.sh domain/hello .cache/hello
.cache/hello; echo $?
```

`new.sh` は、何もせずに 0 で終わるプログラムのひな形を置きます。中身は `domain/hello/main.cscl` です。

```
exit = assembly.mov_ax { assembly.before(_, assembly.four { assembly.given(_, 60), assembly.before(_, assembly.syscall { assembly.before[0](_, assembly.piece) }) }) }
code = assembly.mov_di { assembly.runs(_, _), assembly.before(_, assembly.four { assembly.given(_, 0), assembly.before(_, exit) }) }
```

「`mov_di` の後に数 0、その後に `exit`」と読みます。`code` が始まりです。`given(_, 0)` を `given(_, 7)` に変えてもう一度書き出すと、7 で終わるプログラムになります。

安全でないプログラムは、書き出されません。たとえば `code` から `mov_di` を外すと、`di`（場所 7）に何も入れずに OS を呼ぶことになるので、`needs 7` と `bare 7` を示して断ります。

もう少し大きい例は、検査に使っている次の 3 つです。

| 原稿 | すること |
|---|---|
| [`cscl/cases/echo.cscl`](cscl/cases/echo.cscl) | 標準入力を、尽きるまで標準出力に写す（繰り返しと分かれ道） |
| [`cscl/cases/tell.cscl`](cscl/cases/tell.cscl) | 渡された引数を書く（文字の列を終わりまで辿る） |
| [`cscl/cases/pair.cscl`](cscl/cases/pair.cscl) | 2 つの引数を `:` でつないで書く（呼び出しと、ファイルの中の文字） |

### 命令の一覧

| 命令 | すること |
|---|---|
| `sh cscl/domain.sh 領域` | 領域を読んで確かめる |
| `sh cscl/domain.sh 領域 en 'why "文"'` | その文が何から出るか。出なければ、そうならない例 |
| `sh cscl/domain.sh 領域 en 'fit "文"'` | 見たことが、書いたことと両立するか |
| `sh cscl/domain.sh 領域 en 'hear "英文"'` | 英文を原稿の形に直す |
| `sh cscl/new.sh domain/名前` | プログラムのひな形を置く |
| `sh cscl/write.sh domain/名前 ファイル` | 確かめてから、実行ファイルを書き出す |
| `sh .claude/hooks/cscl.sh check` | このリポジトリの検査を全部行う（数分） |

出力は、どれも `[状態] 名前:値 / 名前:[値, 値]` の形です。`[OK]`・`[YES]` は通ったこと、`[FAIL]` は断ったこと、`[OPEN]`・`[UNPROVED]` は、道具には決められなかったことを表します。

## 今できること

| できる | まだできない |
|---|---|
| 状態の決まりを書き、矛盾・曖昧さ・同じものの重複を見つける | 日本語の普通の文を読む（英語は読める） |
| 決まりから出ること、出ないことを、理由か例で示す | スレッド、並行 |
| x86-64 Linux の実行ファイルを書き出す | ほかの CPU、ほかの OS |
| 繰り返し、分かれ道、呼び出し、引数、1 バイトずつの入出力 | ファイルを開く、メモリを借りる、2 バイト以上をまとめて読み書きする |
| 空の場所を使う、範囲の外に触るプログラムを、書き出す前に断る | OS から返る失敗（書けなかった、など）に備えたかを確かめる |
| CPU の働きの記述を、実際の CPU の動きと突き合わせる | 言語サーバー、EBNF |

プログラムは、今は命令の 1 つ上の高さで書きます。使える命令は、`domain/assembly` に書いてあるものだけです。

## 文書

| | |
|---|---|
| [`cscl/guide.md`](cscl/guide.md) | プログラマ向けの入門 |
| [`cscl/state.md`](cscl/state.md) | 構文の説明 |
| [`cscl/ground.md`](cscl/ground.md) | 領域と、プログラムの書き出し |
| [`cscl/proof.md`](cscl/proof.md) | `why` の読み方 |
| [`cscl/change.md`](cscl/change.md)、[`cscl/syntax.md`](cscl/syntax.md) | 変わることの書き方と、記法の案 |

## 置き場所

| | |
|---|---|
| `domain/` | 領域。数、CPU、アセンブラ、その間の解釈 |
| `cscl/*.lean`、`cscl/dict/` | 原稿を読んで確かめる本体と、辞書 |
| `cscl/cases/` | 検査の入力と、期待する結果 |
| `cscl/tool/` | フックと検査の道具（Rust） |
| `memory/` | このプロジェクトの目的・規範と、作業の記録。CSCL で書いてある |

## このリポジトリで作業する

決まりは [CLAUDE.md](CLAUDE.md) にあります。人にも AI にも同じです。変えたら、push の前に検査を全部通します。最後が `failed:0` なら通っています。

```bash
sh .claude/hooks/cscl.sh check
```

## ライセンス

[MIT](LICENSE)
