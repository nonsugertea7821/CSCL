# 土台: CSCL だけで動くものを作るまで

遷移系の構文（`change.md`）は、ここが済むまで保留する。

## 今どこに立っているか

**CSCL の記述だけで決まるファイルを、OS が直接動かしている。** 42 を返して終わるだけの、132 バイトのプログラム（`samples/file/exit.cscl`）。

```
sh cscl/write.sh exit42 ends_with_42 "part_of stands_at worth" cscl/samples/file/exit.cscl cscl/samples/file/exit.ja.cscl
```

- ファイルは状態として書く。「0 番目に、値が 127 のバイトがある」を 132 個並べ、「バイトはちょうど 132 個」で閉じる。
- 道具は、その通りのファイルを書き出すだけ。中身が 1 つに決まらない記述は拒む: 抜けた番目、同じ番目が 2 つ、255 を超える値、個数を閉じていない、1 つのバイトが値を 2 つ持てる。
- 1 つに決まる条件が正しいことは、Lean の定理にしてある（`File.lean` の `told_is_all`）。道具がその条件を正しく調べていることは、証明していない。

まだ言えていないこと:

- **なぜ 42 を返すのか。** CSCL が言っているのは「このバイトが並んでいる」までで、バイト列が何をするかは言っていない。

## 1 バイトずつ書かずに済ませる

昔の答えはアセンブラだった。命令に名前を付け、数はあとから渡し、番地は人が数えない。それを CSCL の**規則**として書いた（`samples/assembly/`）。道具には、番地の数え方を何も教えていない。

| ファイル | 中身 |
|---|---|
| `rules.cscl` | 片（ひとまとまりのバイト）とその並びの規則 29 個。「後ろのバイトは、前のバイトの次の番目にある」「入口の番地は、最初に動かす片の始まり」「長さは、最後の片の終わり」など |
| `words.cscl` | 書くための語。`mov_di` `mov_ax` `syscall`、1・2・4・8 バイトの数 |
| `exit.cscl` | 42 を返して終わる命令の並び |
| `header.cscl` | どのプログラムにも要る、ファイルの先頭 |

命令の部分は、こう書く。

```
exit = mov_ax { before(_, four { given(_, 60), before(_, syscall { before[0](_, piece) }) }) }
code = mov_di { runs(_, _), before(_, four { given(_, 42), before(_, exit) }) }
```

```
sh cscl/write.sh exit42 runnable "part_of stands_at worth followed_by" cscl/samples/assembly/rules.cscl cscl/samples/assembly/rules.ja.cscl cscl/samples/assembly/words.ja.cscl cscl/samples/assembly/words.cscl cscl/samples/assembly/exit.cscl cscl/samples/assembly/header.cscl
```

- 出てくるのは、1 バイトずつ書いたものと同じ 132 バイト。
- 命令と数を 1 組足すと、ほかの行はそのままで、長さ（137）も入口も付いてくる。
- 規則を 1 つ消す、数を渡し忘れる、最初に動かす片が 2 つある、終わりを閉じない、といった記述は拒む。
- 道具は、行き先が 1 つしか残っていない所だけを埋める。埋めた所が本当に 1 つかは、規則から確かめる。バイトがほかに無いことの条件は、Lean の定理にしてある（`chain_is_all`）。道具がその条件を正しく調べていることは、証明していない。

まだ足りない所:

- **プログラムの中の命令に、まだ種差が無い。** `mov_di` は「値が 191 の 1 バイト」としか書いておらず、ただの数 191 と区別できない（並べて書くと `same_content` で拒まれる）。命令であることは、名前にしか無い。種差の形は下の 4 で決まった。まだここへつないでいない。
- 原稿では、語を使う前に書く必要があるので、プログラムを**後ろから**書く。英文で書けば、前から書ける（「設計を文で書く」の節）。
- 渡せる数は 255 まで。それより大きい数を 4 バイトに分ける規則が無い。
- 読み込む番地（0x400000）は、まだバイトの値として書いている。

## 順番

1. （済）**数を状態の構文で使えるようにする。** 数があれば並びも書ける。「何番目か」を数で持てば、「次に続く」は無くても書ける（番地を数えないで済ませるには要る。上の節）。
2. （済）**プログラムのファイルを状態として書く。** どの番目にも、値がちょうど 1 つ。ファイルが 1 つに決まる記述なら、道具はそれを書き出すだけになる。1 つに決まらなければ拒む。
3. （済）**Rust を通さず、OS がそのファイルを直接動かす。** 最初の目標は、決まった数を返して終わるだけのプログラム。
4. （次）**バイト列が何を意味するか（命令）を書く。** ここで初めて、遷移が要る。
5. メモリ、入出力、認証へと順に上がる。

### 命令の種差

命令は、**そこにいる状態が、次にどうなるか**で定義する（`samples/processor/move.cscl`）。

```
loads_di = byte { at[0](state { moves_to(_, state { di[0](_, integer { given(_byte, _) }) }) }, _) }
law_di   = is_191[all] : loads_di
```

- `loads_di` は「ここにいる状態が、`di` に渡された数を持たない状態へ移ることは無い」バイト。191 という値は出てこない。
- 「191 のバイトはそれに当たる」は、このプロセッサの**事実**として別に言う。
- 道具は、「191 は `ax` に入れる命令だ」「`di` に入れる命令ならいつも 191 だ」「42 を渡して 43 になる」を、どれも成り立たない例を挙げて退ける。
- **まだ**: 「42 を渡せば `di` は 42 になる」は、反例は出ないが、証明が見つからない。証明探しの力不足。

### 書く手順

コメントは**エラー**になる。本来は構文に書くものを逃がしているだけだから。ただし最初の 1 個では止まらず、全部を並べて出す。

1. コメントと名前を使って、まず最後まで書く。
2. 道具に掛ける。コメントごとに、その語の種差が実際に言っていることが隣に出る。例: `code:comment / of:mov_di / reads:191を取る壱`。名前だけの違いは `same_content` で拒まれる。
3. 隣と比べて足りない分を種差に書き、コメントを消す。理由なら記録（`because`）に書く。言い直しなら消すだけ。

### 普通の文から、どこまで組み立てられるか

コメントで逃がす代わりに、普通の文を道具に渡す。英語から始めた。

```
sh cscl/hear.sh en cscl/samples/auth.cscl cscl/samples/auth.en.cscl "Every session belongs to exactly one account."
```

| 文 | 結果 |
|---|---|
| Every session belongs to exactly one account. | `session[all] : session { belongs_to[1](_, account) }` |
| No session belongs to an account that at least three failures happened on. | `session[all] : not(session { belongs_to(_, account { happened_on[3..](failure, _) }) })` |
| A session belongs to an account. | 2 通り（どれも／ある）。選ばずに並べる |
| No session must belong to an account. | 読まない（してはならない／する必要がない）。読めた部分だけを出す |
| A user who failed three times cannot log in. | 読めない。辞書に無い語を並べる: user, failed, times, cannot, log, in |

- 言語は道具に入っていない。語順（`order`）、語の区切り（`gap`）、複数形、言い換え（`same`）まで、辞書 `dict/en.cscl` と `dict/ja.cscl` にある。
- 射の両端に合わない読みは捨てる。that がどちらに掛かるかの一部は、これで決まる。
- `[OK]` は「1 通りに読めた」こと。元の文と同じ意味かは、読み戻し（`reads`）を見て**筆者**が決める。筆者は人とは限らず、多くは LLM になる。
- 決めた結果は、答えとして別に残さず、文を書き直して残す。2 通りのときに出す `choose` の文は、どれもそのまま渡せば 1 通りに読める。
- 筆者が LLM だと、自分の書いたものをそのまま認めてしまうことがある。それを防ぐ仕組みは、まだ無い。

### 辞書に無い語から、足すものの案を出す

無い語を「名詞なら」「動詞なら」と仮に置き、文が実際に読めたものだけを案にする。語の意味は推測しない。

| 文 | 案 |
|---|---|
| Every user owns exactly one account. | `user = object`、`owns = morphism(user, account)` |
| Every session that a user starts belongs to an account. | `user = object`、`starts = morphism(user, session)` |
| Every session expires. | `expires = morphism(session, something)`。射には 2 つの端が要る。何に対してかを文が言っていないので `something` になる |

形容詞は、種差に付けた名前として扱う。`noun locked "locked" of account` と書くと、`a locked account`、`is locked`、`that is locked` が読める。`that is not locked` は、定義の種差を否定して読む（失敗が高々 2 回のアカウント）。辞書に無い形容詞には、`wrong = password { ? }` のように**種差を空けた案**を出す。`?` は筆者が埋める。

- 案をそのまま足すと、同じ文が 1 通りに読める（検査に入れてある）。
- 1 文に無い語が 4 つ以上あると、案は出さない。文を短くする。
- 名詞か動詞かと、どの種類の間の射かは文の形から決まる。同じ両端を持つ射がもうあれば `differs_from:[belongs_to]` のように並べる。そのどれとも違うことを種差で書けなければ、足さずに、ある語で書き直す。書けたかどうかは、まだ道具は確かめない。

まだ: 日本語の普通の文（助詞の省略、「必ず」「できない」）。

### 普通の文で遷移を書く

新しい記号は要らない。`moves_to` は普通の射なので、同じ道具で読める。

> Every state that stands at a byte that amounts to 191 moves only to a state that holds a number that that byte takes.

```
byte { worth(_, 191) }[all] : byte { at[0](state { moves_to(_, state { di[0](_, integer { given(_byte, _) }) }) }, _) }
```

これは `samples/processor/move.cscl` で手で書いた `law_di` と同じ式になる。読み取りに足したのは 2 つ。

- **`only`**: 「〜にだけ移る」を「そうでないものには移らない」と読む。否定を二重に書く手間は道具が引き受ける。
- **主語の中のものを、後ろで指す**: `that byte` は主語の中のバイトを指す。そのままでは式にできないので、バイトのほうを主語にして組み直す。

`No state that ... moves to a state that holds no number ...` と書いても、同じ式になる。`and that ...` の掛かり先が 2 通りある文は、選ばずに両方を出す。

射の両端の種類が合わないときは、どこが合わないかを言う（`code:ends_differ / of:[kept_in: is morphism(record, source), said of (statement, record)]`）。

記憶も同じ入口で書く。1 通りに読めて、足しても記憶の検査が通るときだけ入る。

```
sh cscl/note.sh interpretation text_first writer_settles "Every statement must come from a text."
```

### 要求を文で書き、原稿にする

```
sh cscl/design.sh cscl/samples/login/words.cscl cscl/samples/login/words.en.cscl cscl/samples/login/need.hear out
```

1 行に 1 文。先に語を決める文、次に要求の文を読む。

| 文 | 原稿 |
|---|---|
| A failing change is a change that takes a password that opens no account that that change acts on. | `failing = change { takes(_, password { opens[0](_, account { acts_on(_change, _) }) }) }` |
| Every failing change that starts at no locked state is rising. | `failing { starts_at[0](_, locked) }[all] : rising` |
| Every passing change that starts at no locked state ends at a clear state. | `passing { starts_at[0](_, locked) }[all] : change { ends_at(_, clear) }` |

- **変化を 1 つのものとして立てる。** `change` から `starts_at`（前の状態）と `ends_at`（後の状態）を引く。前と後を取り違えずに指せて、二重否定も `->` も要らない。
- 「1 増える」は `next`（次の数）で書ける。文が長くなるので、`rising` と名付けて使う。一度に 7 語までという規範が、名前を付ける所を教える。
- **当てはまる場面を作れない要求は、元の文で名指しする。** `conflict.hear` は「締め出し中はそのまま」「失敗すれば 1 増える」「合っていれば 0」を条件なしで並べたもので、こう止まる。

```
[OPEN] of:need_6 / code:no_case / text:"Every change that starts at a locked state ends at a locked state."
```

止まるのは「例を見つけられなかった」ときで、矛盾の証明ではない。例が見つかれば、両立することは確かである。

### 動いたものが、要求に合うか

ログインの設計は、命令 16 個の並びで書いた（次の節）。173 バイトになり、OS が直接動かす。

1. 失敗回数を読み、合言葉を 1 文字読む。
2. 「1 増やした数」を用意する。
3. 合言葉が合っていれば、0 に替える。
4. 始まりが 3 なら、元の数に戻す。
5. それを返して終わる。

```
sh cscl/login.sh login
sh cscl/observe.sh login > seen
sh cscl/fit.sh out seen
```

`observe.sh` は 8 通り（合言葉 2 × 始まり 4）を全部動かし、見たことを文にする。道具は、その 1 つずつについて、**要求を全部満たす場面として成り立つか**を見る。

- 見た 8 つは、どれも合う。ありうる 40 通りの答えのうち、合うのはこの 8 つだけだった。要求は答えを 1 つに決めている。
- 3 を 2 に書き換えたプログラムは、4 か所で `no_case` になる。
- 合わない（`no_case`）は、場面を作れなかったという意味で、合わないことの証明ではない。

これは全部の場合を動かして比べた**試験**で、命令の意味から導いた証明ではない。失敗回数が 4 以上で始まる場合は、要求に無く、試していない。

### 解釈

**解釈は、領域をまたぐ文である。** 1 つの領域の中だけで言えることは、解釈ではない。

| ファイル | 領域 | 書くもの |
|---|---|---|
| `samples/login/need.cscl` | ログイン | 何を望むか |
| `samples/login/execution.cscl` | プログラムの実行 | 外から見えるもの。入れたバイト、引数の個数、終了コード |
| `samples/processor/effects.cscl` | CPU | 命令が何をするか |
| `samples/login/interpretation.login.cscl` | 実行 → ログイン | **解釈だけ** |
| `samples/login/interpretation.step.cscl` | CPU → 実行 | **解釈だけ** |

`observe.sh` が書く観察には、ログインの語が 1 つも無い。

> Some execution that is fed 120 and that is given 1 exits with 2.

これが「失敗が 1 回のところで合言葉を間違え、2 回になった」ことだとするのは、`interpretation.login.hear` の仕事である。

> Every execution comes from a state that counts a number that that execution is given.
> Every execution leads to a state that counts a number that that execution exits with.
> Every execution that is fed 42 stands for a passing change.

- **前の解釈と矛盾する解釈は、拒否される。** `Every execution that is given 1 comes from a state that counts 2.` を足すと、本当に見たことが断られ、足した文の名前が出る。
- 始まり（引数の個数）と終わり（終了コード）は、別の 2 文で解釈する。両方の数え方が揃うことは、次の文が求める。
- 最初の解釈が、書いた者の考えと合っているかは、道具には分からない。

読み方を保存しないと何が通ってしまうかを、正しい表（合言葉 2 × 始まり 4）について、解釈を入れ替えて数えた。

| 条件 | 合ってしまう表 |
|---|---|
| 始まりと終わりを、別々に解釈してよい | 576 |
| 始まりと終わりは、同じ解釈をする | 48 |
| さらに、0 の読み方が前と同じ | 12 |
| さらに、3 の読み方も前と同じ | 4 |
| さらに、合言葉の正誤の読み方も前と同じ | 2 |
| さらに、1 の読み方も前と同じ | 1（正しいもの） |

CPU の命令とセルを、プログラムの実行としてどう解釈するかは、`interpretation.step.hear` に書く。始まりの数は、最初の命令の後に場所 4 に「1 つ多く」入っている。終わりの数は、最後の命令の後に場所 7 にある。`follow.sh` はこれを使うだけで、場所も「1 つ多く」も書いていない。

#### 解釈は、続けて行うことを保つ

> Every execution that continues an execution is given a number that an execution that that execution continues exits with.
> Every execution that continues an execution comes from a state that an execution that that execution continues leads to.

1 つ目は実行の側のこと、2 つ目が解釈である。前の実行の終わりの状態が、次の実行の始まりの状態になる。圏論で言えば、解釈が合成を保つこと（関手の条件）に当たる。

終わりの数だけを 1 つ多く数える解釈に替えると、続けて動かした記録が断られる（`shift.txt`）。2 つ目の文を外すと、同じ解釈が通ってしまう。

#### 解釈のファイルを分ける

何が解釈で、どこに置くかは、道具ではなく `cscl/layout.cscl` が言う。カノンの「解釈」と同じ形で、2 つ以上の領域を跨ぐ文が解釈である。

```
interpretation = record { spans[2..](_, domain) }
apart          = must(record { set_in(_, file { set_in(interpretation, _) }) }[all] : interpretation)
```

道具が渡すのは、見て分かることだけである。どの文がどのファイルにあり、どのファイルの語を使うか。使うファイルの片方がもう片方の上に載っているときは、上の方だけを数える。だから、解釈の上に載っているだけのファイルは、解釈と数えない。そのファイル自身で定めた語は、2 つの領域の間にある語なので、使った文は両方を跨ぐと数える。

```
[FAIL] file:… / of:interpretation_8 / code:norm_not_met / norm:apart / spans:[samples/processor/effects.cscl]
```

領域がどこで分かれるかは、筆者がファイルで示す。語のつながりだけから決めることも試したが、できなかった。CPU とログインの境目は当たるが、記憶では 13 か所で切れ、領域とは言えない所まで分かれた。だから、2 つの領域で同じ語を使うと、またいでいることは道具に見えない。

#### 解釈を見直す

```bash
sh cscl/follow.sh 見たことのファイル review
```

```bash
sh cscl/fit.sh 出力先 見たことのファイル
```

解釈を 1 つずつ外して、断られた記録が通るようになるかを試す（`passes_without`）。使い方は 2 つある。

- **実際に起きた記録が断られたとき**は、外すと通るようになる解釈が疑わしい。1 つの記録に対して、そういう解釈は複数ありうる（揃って初めて断れる）。終わりの数を場所 3 に探すよう、わざと間違えると、本当の記録 8 つのうち 5 つが断られた。外すと 5 つ全部が通る解釈は 7 つのうち 2 つで、その 1 つが間違えたものだった。
- **起きないと分かっている記録を混ぜたとき**は、外しても何も通らない解釈（`[OPEN]`）が、確かめられていない所である。今は `fit.sh` に 1 つある。「続けて行うことを保つ」文で、正しい解釈の下では働きが見えず、解釈がずれたときに効く。

外しても通らないことは、間違いや不要の証明ではない。ほかの文と一緒でしか効かない解釈も、ここに出る。「120 を入れたら失敗」を外しても嘘が通らないのは、例を描くときに、合言葉がどの口座も開かないと決めてしまうからだと見ている（まだ確かめていない）。

### 設計を文で書く

`samples/login/program.hear` に、命令の並びを前から順に書く。

> A checking piece is a matching piece that precedes a narrow piece that holds 42 and that precedes a clearing piece that precedes a bounding piece.

```
checking = matching { before(_, one { given(_, 42), before(_, clearing { before(_, bounding) }) }) }
```

- `bounding piece` はこの後の文で決めてよい。読めるものから原稿に入れ、残りをもう一度読む、を道具が繰り返す。
- `and that precedes` の掛かり先は 2 通りある。同じ線の先を 2 度言う読み（1 つの命令が、2 つのものに先立つ）は、ほかに読みがあれば捨てる。
- 手で書いた原稿と、名前のほかは同じものになり、同じ 173 バイトが出る。

命令の名前（`matching` `clearing` など）は、まだバイトの並びに付けた名前でしかない。名前どおりに働くことは、動かして確かめているだけである。

### 書かないものは変わらない

命令ごとに「ほかのレジスタはそのまま」と書くと、命令の数 × レジスタの数だけ文が要る。そこで「あるステップの後の、ある場所の中身」を 1 つの物（`cell`）として立てる（`samples/processor/step.cscl`）。

```
untouched = later { left_by(_, step { writes[0](_, integer { placed(_later, _) }) }) }
stays     = untouched[all] : untouched { holds(_, integer { holds(cell { renews(_untouched, _) }, _) }) }
```

- 「変わらない」は、この 1 文だけで、全部の場所と全部の命令に効く。命令には、どこに書くか（`writes`）と、書く値だけを書く。
- 見本は、場所 3 を 1 減らす命令 1 つ。5 → 4 は通り、5 → 5 は `falls` と、ほかの場所の 9 → 8 は `one_cell` とぶつかる。

### 命令の働きから、結果を導く

8 種の働きを、英語の文で `samples/processor/effects.hear` に書いた（写す、減らす、増やす、比べる、一致したときだけ写す、など）。`effects.cscl` は、そこから `design.sh` が作る。

```
sh cscl/design.sh cscl/samples/processor/words.cscl cscl/samples/processor/words.en.cscl cscl/samples/processor/effects.hear out -
```

最後の `-` は、作るだけで、全部が成り立つかは見ない（`follow.sh` が見る）。

- 「that cell」が指しうる物が 2 つ以上あると、`more_than_one_meant` で聞き返す。主語を指すなら、主語と同じ呼び方で「that written cell」と書く。
- 働きの文には、書く場所の数も言う（`writes exactly one number and that writes 0`）。「0 に書く」だけでは、ほかにも書いた場合が残る。「書いていない場所は変わらない」は、`effects.hear` の 1 文（untouched cell）が言う。Lean には直に書いていない。
- 1 つの物の数は 1 つ、のように規則で決まっていることに反する読みは捨てる。2 通りに読めても、残りが 1 つなら聞き返さない。
- 「A ... is left by every step」は読まない。どのステップにも同じ 1 つ、とも読めるため。「Every step is a step that a ... is left by」と書く。
- `.cscl` に直接書いた `_cell` は、いちばん近い物を指す。候補が 2 つあっても止まらない。

どの命令がどの働きかは `samples/login/does.hear` に、命令のバイトは `commands.hear` に、どちらも文で書く。`sh cscl/does.sh place` が、そこから `commands.cscl` と `does.txt` を作る。

```
sh cscl/follow.sh seen
```

命令の並びと数を `program.cscl` から取り出し、始まりの状態から 1 つずつ追い、実際に動かして見た結果（`observe.sh`）になるかを言う。

- 見た 8 通りは全部合う。1 回失敗の次が 3 という違う結果は `no_case` になる。
- 始まり 4 × 文字 2 × 終わり 5 の 40 通りを全部試すと、合うのはその 8 通りだけだった。
- 最後の 2 命令（終わりの準備と終わり）は追わない。その前の、場所 7 の中身を終わりの数とする。
- 比べる命令が、増減で変わる印（`dec` の後の印など）は、何かの数とだけ言う。入力を書く先が正しいこと（`pointing`）も、それだけでは確かめていない。

### 外からの入力で分かれるとき、一意性をどこに置くか

同じ状態から、入力 42 では 0 へ、120 では 2 へ進む。これは実際に動かして見たことである。

- `samples/login/turn.alone.cscl`: 「状態の次は高々 1 つ」。見たことが `no_case` になる。**外からの入力で分かれることが書けない。**
- `samples/login/turn.given.cscl`: 「状態と入力の組ごとに、変化は高々 1 つ」。見たことは通り、同じ入力で 2 つに分かれるものだけが `no_case` になる。

```
state[all] : state { starts_at[0](change { fed(_, integer { fed[2..](change { starts_at(_, _state) }, _) }) }, _) }
```

### 命令を 1 つずつ、書いた働きと比べる

```
sh cscl/singly.sh program place
```

ログインのプログラムを CPU で 1 命令ずつ止めながら動かし、前後の 7 か所（`ax` `cx` `dx` `bx` `di`、スタックの一番上、比較の印）を見て、`effects.cscl` に書いた働きと比べる。命令は、実行中のメモリにあるバイトで見分ける。`syscall` のほかは、前の値を変えた 4 通りも試す。

- 結果を 1 つずらしたものは拒否される。ただし、働きに「何かの数」とだけ書いた 4 か所（`pop` の後の一番上、`dec` の後の印、`syscall` の後の `ax` と `cx`）は、ずれても通る。
- 追わない最後の `syscall` は見ない。`si` の中身と、スタックの一番上より先も見ない。
- 試した値で合ったということで、すべての値についての証明ではない。

まだ: 命令を、働き（次の状態）で選ぶこと。ほかの変わらないものの扱い、起きる順番、命令の意味から要求を証明すること。

### コメントを外して分かった穴

見本にあったコメントのうち、種差に書けていなかったもの。語が辞書のどこにも無いことが多い。

| 所 | コメントにしか無かったこと | 足りない語 |
|---|---|---|
| `words.cscl` の `mov_di` `mov_ax` `syscall` | プロセッサの命令である | プロセッサ、レジスタ、呼び出し |
| `exit.cscl` の 60 | システムに「終わり」を頼む番号 | システム、頼む |
| `exit.cscl` の `segment` から `steps` | 種類、権利、ファイルのどこから、メモリのどこへ（2 回）、長さ（2 回）、区切り | 権利、メモリ |
| `exit.cscl` の `version` から `no_table` | 64 ビット、どのプロセッサ向けか、表の大きさと数 | 欄、表 |
| `samples/file/exit.cscl` | 読み込む先は 0x400000、始まりは 0x400078 | メモリ、番地 |

### 4 を状態の構文だけで書けるか

`mov`（バイト 191 の次の値をレジスタに入れる）を、状態から状態への射 `moves_to` で書いてみた。

| 書きたいこと | 状態の構文では |
|---|---|
| **前**の状態の値を、**後**の状態が引き継ぐ | 書ける。ただし**後の状態の側から**書く: `after_mov[all] : state { ax(_, integer { ax(state { moves_to(_, _state) }, _) }) }`。前の状態の側から `_state` と書くと、拒まれずに「後の状態が、後の状態自身の値を持つ」という別の意味になる |
| 今いる位置の**次の**位置 | 書ける。`next = successor(integer, integer)` を足した |
| 書かなかったレジスタは**変わらない** | 1 つずつ書く以外に無い。レジスタの数だけ増える |

前は、1 つ目を「書けない」としていた。誤りだった。遷移に別の構文が要るかどうかは、残る 2 点、つまり「変わらないこと」の量と、1 つ目の書き間違いやすさで決めることになる。
`mov` 1 つの文で語を 10 個使い、規範の上限の 7 個を超える点は、文を分ければ済む。

道具（ファイルを書き出すもの）と検査は Rust や Lean のままでよい。無くすのは、動くときに Rust が間に立つこと。

