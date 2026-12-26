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

Lean は、最初に使うときに、`cscl/lean.pin` に書いた版が `.cache/` に入ります（書庫は約 1 GB）。公開から 3 日たっていて、SHA-256 が `lean.pin` の値と合うものだけを使います。版を上げるときは、公開日と 2 つの値を一緒に書き換えます。

Windows では `sh cscl/run.sh` の代わりに `cscl\run.cmd` を使います。領域を読んで確かめるところまでが対象です。書き出したプログラムは Linux でしか動きません。

## 始め方

```bash
git clone https://github.com/nonsugertea7821/CSCL.git
cd CSCL
sh cscl/run.sh domain library/standard/processor/processor
```

最後の命令は、CPU の働きを書いた領域を読んで確かめます。初回は、Lean の取得と本体の組み立てで数分かかります。`hold_together:yes` が出れば、使えます。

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
sh cscl/run.sh domain domain/account
```

3 回以上失敗した口座が `locked` で、どのセッションも `locked` の口座には属さない、と書いてあります。読んだ結果は、英語の文で返ります。

```
[OK] record:no_entry / every session is a session which belongs to no locked account
[INFO] facts:1 / hold_together:yes / size:1
```

書いたことから、別のことが出るかを問えます。5 回失敗した口座でも同じか。2 回ではどうか。

```bash
sh cscl/run.sh domain domain/account en 'why "session[all] : session { belongs_to[0](_, account { failed[5..](attempt, _) }) }", "session[all] : session { belongs_to[0](_, account { failed[2..](attempt, _) }) }"'
```

5 回のほうは `[YES]` と、その理由になった決まり（`reason`）が返ります。2 回のほうは `does_not_follow` と、そうならない例（`case`）が返ります。

### 2. プログラムを書いて、動かす

```bash
sh cscl/run.sh new domain/hello
sh cscl/run.sh write domain/hello_assembly .cache/hello
.cache/hello; echo $?
```

`new` は、0 を返して終わるだけのプログラムのひな形を、2 つの領域に分けて置きます。

| ファイル | 書くこと |
|---|---|
| `domain/hello/hello.cscl` | **仕様**。何をするものか。機械の語は使わない |
| `domain/hello_assembly/interpretation.cscl` | **解釈**。仕様の語が、機械のどの部品に当たるか |
| `domain/hello_assembly/main.cscl` | **実装**。部品の並び |
| `domain/hello_assembly/runnable.cscl` | 作るファイルの類。どの保証を付けるかは、ここで選ぶ |

`main.cscl` の `code` は「`mov_di` の後に数 0、その後に `exit`」と読みます。`code` が始まりです。この `given(_, 0)` だけを `given(_, 7)` に変えると、仕様に反するので書き出されません。ぶつかっている仕様の行と解釈の行が出ます。

```
[INFO] law:hello.need_1 / file:domain/hello/hello.cscl / line:3
[INFO] law:hello_assembly.interpretation_3 / file:domain/hello_assembly/interpretation.cscl / line:5
```

仕様の `gives(_, 0)` も `gives(_, 7)` に変えると、7 を返すプログラムになります。

仕様を支える解釈が足りないときも、`not_borne_out` と出して断ります。書き出したときの `without` は、付けていない保証です。`supposing` は、ほかの領域について、確かめずに信じている法則です。自分で書いた解釈もここに出ます。OS の前提（`linux.at_first` など、`library/standard/linux/linux`）も、そのプログラムが頼っているものだけがここに出ます。ライブラリを取ってきたら、まずここを見てください。`domain` で読むだけのときは、自分の語を間に挟んで遠回しに言われた仮定は出ません。

解釈そのものが現実と合っているかは、道具には確かめられません。思ったとおりに動かないときは、`interpretation.cscl` を見直してください。

安全でないプログラムも、書き出されません。たとえば `code` から `mov_di` を外すと、`di`（場所 7）に何も入れずに OS を呼ぶことになるので、断ります。

もう少し大きい例は、検査に使っている次の 3 つです。

| 原稿 | すること |
|---|---|
| [`cscl/cases/echo.cscl`](cscl/cases/echo.cscl) | 標準入力を、尽きるまで標準出力に写す（繰り返しと分かれ道） |
| [`cscl/cases/tell.cscl`](cscl/cases/tell.cscl) | 渡された引数を書く（文字の列を終わりまで辿る） |
| [`cscl/cases/pair.cscl`](cscl/cases/pair.cscl) | 2 つの引数を `:` でつないで書く（呼び出しと、ファイルの中の文字） |

### 命令の一覧

| 命令 | すること |
|---|---|
| `sh cscl/run.sh domain 領域` | 領域を読んで確かめる |
| `sh cscl/run.sh domain 領域 en 'why "文"'` | その文が何から出るか。出なければ、そうならない例 |
| `sh cscl/run.sh domain 領域 en 'fit "文"'` | 見たことが、書いたことと両立するか |
| `sh cscl/run.sh domain 領域 en 'hear "英文"'` | 英文を原稿の形に直す |
| `sh cscl/run.sh new domain/名前` | 仕様と実装のひな形を、`domain/名前` と `domain/名前_assembly` に置く |
| `sh cscl/run.sh write domain/名前_assembly ファイル` | 確かめてから、実行ファイルを書き出す。付けていない保証は `without` に出す |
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

プログラムは、今は命令の 1 つ上の高さで書きます。使える命令は、`library/standard/assembly/assembly` に書いてあるものだけです。

## 書き方

| 書くもの | 例 |
|---|---|
| 対象 | `session, account = object` |
| 射（2 つのものの間の関係） | `belongs_to = morphism(session, account)` |
| 類と種差に名を付ける | `locked = account { failed[3..](attempt, _) }` |
| そうである | `no_entry = session[all] : session { belongs_to[0](_, locked) }` |
| そうであるべき | `rule = must(session[all] : session { belongs_to[0](_, locked) })` |
| 数 | `integer = number`、`below = magnitude(integer, integer)` |

| 記号 | 役目 |
|---|---|
| `=` | 名を付ける |
| `{ }` | 種差。並べたものは全部成り立つ |
| `( )` | 射の両端。`_` は、今言っているもの自身。`_account` は、外側にある `account` |
| `[ ]` | いくつか。`[0]` `[1]` `[1..]` `[..3]`。種差で省くと 1 つ以上 |
| `:` | 左は右である。左には `[all]` か `[1..]` を必ず書く |

- 語は、前に置いたものだけを使える。ほかの領域の語は `login.state` のように領域名を付け、自分の領域の語には付けない。
- コメントは書けない。名前とコメントを消して区別が消えるなら、種差が足りていない。
- 辞書の 1 項目は、1 つの形態素。
- 1 つの語が一度に使う語は 7 つまで、辿って届く語は 59 まで。
- 断られたときは、`code` が何が起きたかを言う。よく出るのは、`same_content`（同じ中身に 2 つ目の名）、`automorphism`（名前でしか区別できない）、`readings`（2 通りに読める）、`contradicts`（前の主張と合わない）。

## 置き場所

| | |
|---|---|
| `domain/` | 自分の領域 |
| `domain/backend/` | CSCL 自身を説明する領域。`lean` は本体の部品の役割、`layout` は領域の置き場 |
| `library/standard/ライブラリ名/` | 標準ライブラリ。言語が携えるもの。数（`number`）、CPU の働き（`processor`）、命令とその CPU への解釈（`assembly`）、OS の前提（`linux`）、実行ファイルの形（`executable`） |
| `library/取得元/ライブラリ名/` | ほかから取ってきたライブラリ |
| `cscl/backend/` | Lean で書いた本体。ディレクトリは、データの類をたどった道（`Text/Exchange/Order/` など）。どの部品がどこに立つかは、`domain/backend/lean/` に CSCL で書いた役割から決まる |
| `cscl/dict/` | 言語の辞書 |
| `cscl/cases/` | 検査の入力と、期待する結果 |
| `cscl/tool/` | フックと検査の道具（Rust） |
| `memory/` | このプロジェクトの目的・規範と、作業の記録。CSCL で書いてある |

領域がどこに立ち、何に依ってよいかは、`domain/backend/layout/` に CSCL で書いてあります。自分の領域はライブラリに依ってよく、ライブラリは自分の領域に依れません。標準ライブラリは、ほかのライブラリにも依れません。言語自身を説明する `domain/backend/` には、プログラムもライブラリも依れません。同じ名前の領域は、2 か所に置けません。

1 つのライブラリは、領域を多くても 1 つ定め、その領域から依存先への解釈を一緒に入れます。`library/standard/assembly/` には、領域 `assembly` と、解釈 `assembly_processor` があります。領域を定めず、ほかの領域への解釈だけを入れたものもライブラリです。

## このリポジトリで作業する

決まりは [CLAUDE.md](CLAUDE.md) にあります。人にも AI にも同じです。変えたら、push の前に検査を全部通します。最後が `failed:0` なら通っています。

```bash
sh .claude/hooks/cscl.sh check
```

## ライセンス

[MIT](LICENSE)
