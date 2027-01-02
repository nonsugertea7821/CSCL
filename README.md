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
sh cscl/run.sh domain library/standard/cpu/cpu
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
[INFO] facts:1 / hold_together:yes
```

書いたことから、別のことが出るかを問えます。5 回失敗した口座でも同じか。2 回ではどうか。

```bash
sh cscl/run.sh domain domain/account en 'why "session[all] : session { belongs_to[0](_, account { failed[5..](attempt, _) }) }", "session[all] : session { belongs_to[0](_, account { failed[2..](attempt, _) }) }"'
```

5 回のほうは `[YES]` と、その理由になった決まり（`reason`）が返ります。2 回のほうは `does_not_follow` と、そうならない例（`case`）が返ります。その例でほかの決まりが成り立ち、問うたことだけが成り立たないことは、Lean のカーネルが確かめています。`certified_laws` はその決まりの数です。例を見つけてもカーネルが確かめられなかったときは、`not_seen_to_follow` と言い分けます。

### 2. プログラムを書いて、動かす

```bash
sh cscl/run.sh new domain/hello
sh cscl/run.sh write configuration/hello_linux .cache/hello
.cache/hello; echo $?
```

`new` は、0 を返して終わるだけのプログラムと、OS ごとの構成と期待値を置きます。

| ファイル | 書くこと |
|---|---|
| `domain/hello/hello.cscl` | **プログラム**。何をするものか。OS も CPU も出てこない |
| `configuration/hello_linux/runnable.cscl` | **構成**。どの解釈を使って、どの類のファイルにするか |
| `configuration/hello_windows/runnable.cscl` | 同じプログラムの、Windows 向けの構成 |
| `expectation/hello_linux/ends.json` | **期待値**。書き出したファイルを動かしたとき、どうなるはずか。構成と同じ名前のディレクトリに、1 回の実行につき 1 つ |

`hello.cscl` は「終わる。そのとき 0 を渡す」と読みます。`(_, 0)` を `(_, 7)` に変えて書き出し直すと、7 を返します。構成には触りません。

期待どおりに動くかは、`test` で確かめます。

```bash
sh cscl/run.sh test configuration/hello_linux .cache/hello
```

期待値には `exitCode`（必須）、`arguments`（引数の列）、`input`（標準入力）、`output`（標準出力）を書きます。書かなかったものは空です。それ以外の項目はエラーにします。`test` はファイルを実際に動かすので、信頼できるファイルにだけ使ってください。

結果は `hello.test-result.json` に残ります。形は in-toto の [test-result](https://github.com/in-toto/attestation/blob/main/spec/predicates/test-result.md) です。動かしたファイルと期待値の SHA-256、合否、環境を書きます。環境の欄はこの形にないので、`configuration` の `environment` に注釈 `cscl_platform` として足しました。項目の名前は OCI の [`platform`](https://github.com/opencontainers/image-spec/blob/main/image-index.md) から借りています。元は「イメージが要る環境」の欄ですが、ここでは「実際に動かした環境」です。ホスト名など、機械や人が分かるものは書きません。署名は付いていません。

- 合格が言うのは、その環境で期待どおりに動いたことだけです。解釈が正しいことまでは言いません。
- 期待と違ったときは、疑う候補として `assumptions` を出します。
- 別の OS のファイルや、10 秒で終わらないものは、合格でも不合格でもなく `not_run` です。結果のファイルは残しません。

Windows の実行ファイルは、どちらの OS からでも書き出せます。

```bash
sh cscl/run.sh write configuration/hello_windows hello.exe
```

「終わる」が OS のどの依頼に当たり、その依頼が CPU のどの命令になるかは、`library/standard/` の解釈に書いてあります。

`certified_laws` は、書き出す前に、組み立てたモデルで成り立つことを Lean のカーネルが確かめた法則の数です。`vacuous` は、そのうち当てはまる物がモデルに 1 つも無い法則の数で、名前は manifest に載ります。残りの法則には、当てはまる物が少なくとも 1 つあることも確かめてあります。必ず当てはまってほしいことは、`assembly.syscall[1..] : assembly.piece` のように「ある」の法則として書きます。当てはまる物が無ければ、`no_case` のエラーにします。証明できない法則があれば `uncertified` に名前が出ます。書き出すバイト列が、モデルのファイルのバイトと、値も順番も数も一致することも、書き出す前にカーネルが確かめます。カーネルが読む形に写した法則が、元の法則と同じことを述べていることも、法則ごとに証明してから書き出します。

`bytes_at_once` は、バイト列（`bytes`）・前提（`assumptions`）・法則の確認（`certified_laws`）のそれぞれで、一度に評価したファイルの大きさです。`divided_from` 以上のファイルは、区間に分けて評価します。分かれていなければ、検査がエラーにします（`layers_told`）。部分に分かれたプログラムでは、3つとも区間に分かれます。前提は、法則を1つずつ外したモデルを、バイト列と同じように段ごとに作って探します（`stagedRetraction`）。外した法則がそのモデルで成り立つかは、物を1つずつ、その近くだけを見て確かめます。ファイルそのものについての法則は、バイトを1つずつ数えて確かめます。区切り目の無い1つの定義は一度に評価しますが、届く語は 59 までなので、`divided_from` に届く長さにはなりません（検査の `chain_48`、372 バイトが最長の例です）。バイト列を区間ごとに作ったとき（`Stager.lean`）は、法則が成り立つことをカーネルが区間ごとに確かめます。決まらない値や確かめられない法則があれば、ファイル全体のモデルを作り直し、どこが違うかを示してエラーにします。`stages_of:… / same_as_at_once:yes` は、区間ごとに作って合わせたモデルと、一度に作ったモデルとで、バイトの位置と値、物と線の種類ごとの数、成り立つ法則が同じだったことを表します。飛び先は、前にあっても後ろにあっても、ジャンプと飛び先の両方がそろった段で決まり、それまでは飛び先を見分けるのに要る物だけが次の段へ引き継がれます。別の部分へのジャンプ（`goes_to`）を書くときは、飛び先がファイルに 1 つだけであることを法則で述べます（例 `one_goal = file.file[all] : file.file { assembly.piece_of[..1](飛び先, _) }`）。述べないと飛び先が 1 つに決まらず、`code:value_not_told` のエラーになり、満たされない法則の名前が `laws_not_kept` に出ます。

この確かめ方そのものが働いていることは、検査（`check`）の中で、証明の材料を 1 か所ずつ壊して確かめています。壊すのは、バイト、モデル、法則、法則の写し、辞書の各項目です。どれもカーネルが拒否すること、拒否する場所が決めたとおりであることを見ます（`fault:… / refused_at:…`）。

エラーを出すときも、理由をカーネルが確かめたものと、見つからなかっただけのものを言い分けます。

| エラー | 確かめたこと | 確かめられなかったとき |
|---|---|---|
| `no_case`（`fit`） | 当てはまる物は 1 つもない。証明に使った法則を `proved_by` に出す | `no_case_found` |
| `does_not_follow`（`why`） | 決まりが成り立ち、問うたことが成り立たない例がある | `not_seen_to_follow` |
| `does_not_hold`（`write`） | 組み立てたモデルで、その法則が成り立たない | `not_seen_to_hold` |

結果が入力から 1 つに決まるはずの関係には、そのことを `must(...)` で書きます（例 `bits` の `one_outcome`: 一致しなかった比較には、同じ 2 つを比べて一致した比較が無い）。検査はこれを `settle` で確かめ、答えは 3 通りです。法則から証明できれば `[OK]` で、使った法則（`proved_by`）を示します。同じ入力で結果が違う例があれば `does_not_follow` と、その例（`case`）を示します。どちらも見つからなければ `not_seen_to_follow` です。後の 2 つはエラーです。長さに上限の無い列についての証明は、列に沿った整礎帰納法で、`every_row_ends` に挙げた列がどれも終わることを仮定しています。この仮定は、法則には書いていません。「同じ入力を持つ相手と、値が一致する」という形の証明（`file` の `same_strip_2` など）は、その値の関係の証明として数えます。一致をそのまま述べた法則から出た証明は、仮定しただけなので数えません。「続きがあるデータなら」のように範囲を絞った証明も、残りについて何も言わないので数えません。

出来事（CPU の 1 ステップ、プログラムの 1 回の実行など）が受け取る値が**入力**、生む値が**結果**です。定義は `library/primitive/variable` にあります（`takes`・`yields`）。`variable` は、数そのものではなく、その回に現れた値です。だから 7 を受け取って 7 で終わる実行があっても、入力と結果は別の `variable` で、「同じ `variable` を、生んだ出来事が受け取ることはない」（`apart`）に反しません。

ライブラリの関係が入力か結果かは、その領域ではなく、`variable` との解釈に書きます。例えば `library/standard/execution/variable_bits_execution` では、標準入力を `input_1 = execution.execution { execution.is_fed(_, bits.bits) }[all] : execution.execution { accepts(_, variable.variable { variable_bits.shows(_, bits.bits { execution.is_fed(_execution.execution, _) }) }) }` と書き、終了コードは `produces`（`yields` の種）で同じ形に書きます。検査は、入力の関係には「1 つに決まる」証明を求めません（`outcome_told`）。入力と結果の両方に書かれた関係（`outcome_apart`）と、入力と書かれたのに、行き先を主語から、または数で決める法則がある関係（`outcome_input`。法則の一番外側だけを見る）は、エラーにします。初めから取り違えて片方だけに書いた場合は、検査では見つけられません（フックのレビューが、宣言を伏せて別のモデルに聞き、食い違いを指摘します）。迷う関係にはどちらも書きません。書いていない関係は、証明が要るものとして数えます。

ライブラリの `morphism` には、使ってはいけない場合を定める法則が 1 つ以上要ります（`refusal_told`）。「それを持つなら、こうである」か「高々いくつ」の形の法則です。「何かがある」とだけ言う法則は数えません。どう使っても何とも矛盾しない関係は、意味を持たないのと同じだからです。辞書の 2 つの語が Lean で同じ意味になることも、エラーにします（`tied_twice`）。

`no_case` の証明は、分析タブロー（tableau）の形です。当てはまる物があるとして法則を当てはめていき、どの枝でも食い違いに行き着くことを示します。探す手間には上限があり、届いたときも `no_case_found` です。

`allocations` は、書き出すのに使った計算量です。メモリを割り当てた回数で数えるので、同じ入力なら、計算機の速さやスレッドの数が違ってもほぼ同じ値になります（同じ計算機での差は 0.01% 未満）。メモリを割り当てない計算（並べ替えなど）は、この数に入りません。リポジトリの検査は、書き出し、領域を 1 つ読むこと、質問への答え、記録の突き合わせの計算量を、`cscl/cases/expectation/bound/allocations.txt` の上限と比べ、超えたら落とします。行に数が 2 つあるものは、固定の分と、読んだ語 1 つごとの分です。`why` だけは、答えが出た時点で残りの仕事を打ち切るので、同じ入力でも値が変わります。

検査が上限と比べるのは、その検査の答えが使った計算量だけです。答えをキャッシュに残すとき、どの読み取りの計算量を使ったかも一緒に残し（`.costs`）、キャッシュから返すときにもそれを数えます。検査とは別に試した読み取りの計算量がキャッシュに残っていても、検査の結果は変わりません。そのため、試したあとにキャッシュを消す必要はありません。

増え方も確かめます。命令の数（16・32・64）と分岐の数（2・4・8）を倍にしながら読み取りと書き出しの計算量を測り、1 つ増えるごとの計算量（比例係数）と、大きさを倍にしたときにその係数が何倍になるか（100 分の 1 単位。比例なら 100、2 乗なら 200）を、`cscl/cases/expectation/bound/growth.txt` の上限と比べます。

割り当て回数に入らない計算まで含めて見るときは、`sh cscl/run.sh profile 領域 [領域 …]` で、領域を読むのに実行した命令の数を数えます。`valgrind` が要り、ふだんの読み取りの 50 倍ほど時間がかかるので、検査には入れていません。大きさを倍にした領域を順に渡すと、1 つ前の何倍になったかを 100 分の 1 単位で出します（比例なら 200、2 乗なら 400 に近づきます）。立脚する領域を読む分は数えません。

部品がファイルに高々 1 つであることは、法則に書かなくても、次に来る部品が 1 つであることから導きます（`Sight.single`）。使う前提は、各部品の前に来るものは高々 1 つ、続く部品は同じファイルに入る、部品の入るファイルは高々 1 つ、の 3 つです。次の部品の中身は見ません。導ける法則を書くと、`already_follows` と告げます。

書き出したときの `unclaimed` は、付けていない保証です。`assumptions` は、確かめずに信じている法則です。「高々 1 つ」のように個数の上限だけを言う法則も、それを頼りに読んだものがあれば、ここに出ます。その法則を外しても書き出すバイト列は同じなのに、外すと、その法則かほかの領域の法則が成り立つと言えなくなるものを指します。自分で書いた解釈もここに出ます。領域を読むだけのとき（`domain`）も、解釈が相手の領域について置いている前提のうち、ほかの法則から出ないものを `assumptions` に出します。Linux が CPU の上でプログラムをどう始めるか（`assembly_linux.at_first` など）も、そのプログラムが頼っているものだけがここに出ます。ライブラリを取ってきたら、まずここを見てください。`domain` で読むだけのときは、自分の語を間に挟んで遠回しに言われた仮定は出ません。

実行ファイルの隣には、`hello.manifest.json` のようなマニフェストも置きます。形は [in-toto の Statement v1](https://in-toto.io/Statement/v1) です。署名は付いていません。書き出しがエラーになったときは、どちらも残りません。

| 項目 | 中身 |
|---|---|
| `subject` | 実行ファイルの名前と SHA-256 |
| `dependencies`・`sources` | 使ったライブラリの領域と、自分の領域。それぞれのソースの SHA-256 も付く |
| `unclaimed` | ライブラリに定義があるが、このプログラムには付けていない保証 |
| `dictionaries` | 読むのに使った辞書と、その SHA-256。予約語を Lean のものに結ぶ行も辞書にある。その結び付きは、確かめずに信じている |
| `assumptions` | 確かめずに信じている法則 |
| `interpretations` | 読み込んだ領域にある解釈の法則（2 つ以上の領域にまたがる法則）のすべて。プログラムに効いたものだけではない |
| `definition` | 書き出した定義の名前 |

解釈そのものが現実と合っているかは、道具には確かめられません。マニフェストは、ファイルをどう作ったかだけを語り、動かしてどうだったかは語りません。構成（`configuration/` の領域）を `domain` で読むと、まだ試していない解釈の法則が `untested` に出ます。領域やライブラリは単独では動かないので、それだけを読んだときは出ません。ライブラリの解釈は、`untested_in` に領域の名前だけを出します。`fit` で渡した「起きないはずのこと」をエラーにした法則は、`untested` から外れます。思ったとおりに動かないときは、解釈を見直してください。

共通の語で書けるのは、今は「数を渡して終わる」ことだけです。読み書きや繰り返しは、命令の 1 つ上の高さ（`library/standard/assembly/assembly`）で書きます。そのときは、何をするものかを 1 つの領域に、命令の並びとその解釈を別の領域に書きます。仕様に反するプログラムも、空の場所を使うなどの安全でないプログラムも、書き出す前にエラーにします。例は [`cscl/cases/input/integration/program/hello/`](cscl/cases/input/integration/program/hello/) と、次の 3 つです。

| 原稿 | すること |
|---|---|
| [`cscl/cases/input/integration/program/echo.cscl`](cscl/cases/input/integration/program/echo.cscl) | 標準入力を、尽きるまで標準出力に写す（繰り返しと分かれ道） |
| [`cscl/cases/input/integration/program/tell.cscl`](cscl/cases/input/integration/program/tell.cscl) | 渡された引数を書く（文字の列を終わりまで辿る） |
| [`cscl/cases/input/integration/program/pair.cscl`](cscl/cases/input/integration/program/pair.cscl) | 2 つの引数を `:` でつないで書く（呼び出しと、ファイルの中の文字） |

### 命令の一覧

| 命令 | すること |
|---|---|
| `sh cscl/run.sh domain 領域` | 領域を読んで確かめる |
| `sh cscl/run.sh renamings` | 名前を付け替えると別の領域の法則と同じになる法則を、標準ライブラリから探す |
| `sh cscl/run.sh dependences` | 標準ライブラリの領域どうしの依存と置き場所が、依存の規範に合うか |
| `sh cscl/run.sh shelvings` | CSCL 自身を説明する領域が、類の定義どおりのディレクトリに立つか |
| `sh cscl/run.sh surveys` | 目標と同じ名前の法則を、ライブラリ・配置・辞書などから集めた事実と突き合わせる。見るものが 1 つも無い法則は `nothing_seen` と出て、未達に数える |
| `sh cscl/run.sh compositions` | 原稿の書き方（宣言の位置・入れ子の深さ・繰り返し・辞書）が規範に合うか |
| `sh cscl/run.sh implementations` | バックエンドの部品と読み取り元が規範に合うか |
| `sh cscl/run.sh aims` | 目標のうち、検査がまだ突き合わせていないものを数える |
| `sh cscl/run.sh cost 領域 …` | 領域を読むのに要る割り当ての回数を、前の結果を使わずに数える |
| `sh cscl/run.sh mutate ファイル 定義 [出力先]` | 本体の定義を 1 か所変えた候補を挙げる。答えが同じかも速いかも、ここでは確かめない |
| `sh cscl/run.sh trial cost\|profile ファイル 定義 領域 …` | 候補ごとに `.cache/trials` に作業場所を作り、組み立てて、答えを比べ、割り当て（`cost`）か命令数（`profile`）を数える。領域は小さい順に、性質の違うものを混ぜて渡す（1 つで得をして別の領域で何倍も損をする候補があるため）。どの領域も悪くしないものの中で一番良いものから繰り返し、本体には入れない |
| `sh cscl/run.sh profile 領域 …` | 領域を読むのに実行した命令の数を数える |
| `sh cscl/run.sh domain 領域 en 'why "文"'` | その文が何から出るか。出なければ、そうならない例 |
| `sh cscl/run.sh domain 領域 en 'settle'` | 領域に `must(...)` で書いた決まりが、その領域の法則から出るか。出れば使った法則、出なければ反例 |
| `sh cscl/run.sh domain 領域 en 'fit "文"'` | 見たことが、書いたことと両立するか |
| `sh cscl/run.sh domain 領域 en 'hear "英文"'` | 英文を原稿の形に直す |
| `sh cscl/run.sh new domain/名前` | プログラムのひな形と、OS ごとの構成（`configuration/名前_linux` など）を置く |
| `sh cscl/run.sh write configuration/名前_linux ファイル` | 確かめてから、実行ファイルと、それが頼っているものの一覧を書き出す。付けていない保証は `unclaimed` に出す |
| `sh cscl/run.sh test configuration/名前_linux ファイル` | 書き出したファイルを動かして `expectation/名前_linux/` の期待値と比べ、結果を書き出す |
| `sh cscl/run.sh compare origin/main library` | ライブラリを前の版と比べ、使う人に関わる変更と、その種類を出す。前の版には、git の版かディレクトリを書く |
| `sh cscl/run.sh reconcile` | 記憶のうち、置き換えられていない判断が、全部いっしょに守れるかを確かめる。守れない組は、できるだけ少ない数にして `clashes` のエラーにする。どちらとも決まらなかったものは `unsettled` に出す |
| `sh .claude/hooks/cscl.sh check` | このリポジトリの検査を全部行う（初回は数分。次からは、変えたものに関わる分だけをやり直す） |

出力は、どれも `[状態] 名前:値 / 名前:[値, 値]` の形です。`[OK]`・`[YES]` は通ったこと、`[FAIL]` はエラー、`[OPEN]`・`[UNPROVED]` は、道具には決められなかったことを表します。

変更の種類は 3 つです。`BREAKING` は、前にあった語や法則が消えたか変わった、または、通っていたものがエラーになりうる変更です。`EXTENDING` は、増えただけの変更です。`KEEPING` は、使う人には何も変わらない変更です。エラーにならないと言い切れないものは、`BREAKING` に入れます。

## 今できること

| できる | まだできない |
|---|---|
| 状態の決まりを書き、矛盾・曖昧さ・同じものの重複を見つける | 日本語の普通の文を読む（英語は読める） |
| 決まりから出ること、出ないことを、理由か例で示す | スレッド、並行 |
| 1 つのプログラムから、x86-64 の Linux と Windows の実行ファイルを書き出す（Windows は、数を渡して終わるものだけ） | ほかの CPU |
| 繰り返し、分かれ道、呼び出し、引数、1 バイトずつの入出力 | ファイルを開く、メモリを借りる、2 バイト以上をまとめて読み書きする |
| 空の場所を使う、範囲の外に触るプログラムを、書き出す前にエラーにする | OS から返る失敗（書けなかった、など）に備えたかを確かめる |
| CPU の働きの記述を、実際の CPU の動きと突き合わせる | 言語サーバー、EBNF |

命令の高さで書くときに使える命令は、`library/standard/assembly/assembly` に書いてあるものだけです。

## 書き方

| 書くもの | 例 |
|---|---|
| 対象 | `session, account = object` |
| 射（2 つのものの間の関係） | `belongs_to = morphism(session, account)` |
| ほかの関係の種である射 | `followed_by = sequence.precedes(byte, byte)`（`sequence` の法則が、両端を読み替えて、そのまま働く。`followed_by_one_line` のような名前が付く。類は、`number` 以外のほかの領域の射でなければならない） |
| 類と種差に名を付ける | `locked = account { failed[3..](attempt, _) }` |
| そうである | `no_entry = session[all] : session { belongs_to[0](_, locked) }` |
| そうであるべき | `rule = must(session[all] : session { belongs_to[0](_, locked) })` |
| 数 | `integer = object`、`next = successor(integer, integer)`、`below = magnitude(integer, integer)` |

| 記号 | 役目 |
|---|---|
| `=` | 名を付ける |
| `{ }` | 種差。並べたものは全部成り立つ |
| `( )` | 射の両端。`_` は、今言っているもの自身。`_account` は、外側にある `account` |
| `[ ]` | いくつか。`[0]` `[1]` `[1..]` `[..3]`。種差で省くと 1 つ以上 |
| `:` | 左は右である。左には `[all]` か `[1..]` を必ず書く |

予約語は、辞書（`cscl/dict/lean.cscl`）が `tie` で Lean のものに結ぶ 8 語だけです。意味は辞書が決めるので、どの領域も自分の語として定義できず、定義すると `reserved_word` のエラーにします。領域の語ではないので、`number.integer` のような領域名は付けません。ほかの語は、`if` や `def` のような他の言語の予約語も含めて、自由に使えます。

| 予約語 | 役目 |
|---|---|
| `object`、`morphism` | 対象と射を取り込む |
| `sentence` | 文を、`object` として取り込む |
| `successor`、`magnitude` | 数の間の「次」と「大小」を、`morphism` として取り込む。`successor` が結ぶ `object` は、数として読む |
| `all`、`not`、`must` | すべて、否定、そうであるべき |

記号の意味も、同じ辞書が `mean` で Lean のものに結びます。数は `Cscl.Number`、「ある」（左の `[1..]`）は `Cscl.Exist`、種差を並べることは `And`、個数の下限と上限は `Cscl.NoFewer` と `Cscl.NoMore`、線を始点から読むことと終点から読むことは `Cscl.Along` と `Cscl.Against` です。書き出すときは、法則を Lean に訳した命題が、辞書の語と記号の意味で組み立てたものと同値であることを、法則ごとに証明します。辞書の行を別の意味に変えると、`not_certified` のエラーにします。辞書の行そのものが正しいかは、人が読んで確かめます。

- 語は、前に置いたものだけを使える。ほかの領域の語は `login.state` のように領域名を付け、自分の領域の語には付けない。
- `object` と `morphism` の行（`sentence`・`successor` なども）は、ファイルの冒頭に集める。中身をほかの語で言えない、外から取り込むものだから。自分の定義や法則より後にあると `import_after_own` のエラーにする。`morphism` の両端に、同じファイルで定義した語は使えない（その類を使い、狭めたいことは法則で言う）。
- 数字は、`number` の領域では数そのもの、ビット列を取る所ではビット列の略記として読む（値が収まる 8・16・32・64 桁のうちの最も短いもの。それより上の桁については何も言わない）。どのビット列の略記にするかは、辞書が `numeral string by rests_on sets increments` で言う。
- コメントは書けない。名前とコメントを消して区別が消えるなら、種差が足りていない。
- 辞書の 1 項目は、1 つの形態素。
- 1 つの語が一度に使う語は 7 つまで、辿って届く語は 59 まで。種差の入れ子は 4 段まで。深くなるなら、途中に名前を付けて分ける（`nests_too_deep`）。`must( )` などの中に書く文は、別の文として数える。
- 1 つの語で書ける命令の列は 48 命令ほどまで。それより長いプログラムは区間に分け、区間の最後の命令に番号を付けて、「その番号の命令の次には、次の区間の最初の命令が来る」という法則でつなぐ。前の区間の語は次の区間の語に届かないので、語数の上限に当たらない。形は `growth:parts` の試験（`Rehearser.lean` の `partChain`）にある。
- エラーになったときは、`code` が何が起きたかを言う。よく出るのは、`same_content`（同じ中身に 2 つ目の名）、`automorphism`（名前でしか区別できない）、`readings`（2 通りに読める）、`contradicts`（前の主張と合わない）。

## 置き場所

| | |
|---|---|
| `domain/` | 自分の領域 |
| `configuration/` | 構成。作る実行ファイル 1 つにつき 1 つ。何も、構成には依れない |
| `expectation/` | 期待値。構成と同じ名前のディレクトリに置く。原稿ではないので、領域としては読まない |
| `domain/backend/requirement/` | CSCL 自身を説明する領域のうち、法則を道具が事実と突き合わせるもの（名前が `_told` で終わる法則など）。`layout` は領域の置き場、`composition` は原稿の書き方、`dependence` は領域どうしの依存、`renaming` は法則の重複、`implementation` は本体、`rehearsal` はテストの結果、`agenda` は記憶の目標、`partition` は領域の分け方。`architecture`・`terminology`・`verification`・`optimization`・`delivery`・`application` は、まだ果たしていない目標を法則にしたもので、果たすと `must` を外す |
| `domain/backend/description/` | 同じく、まだ事実と突き合わせていないもの。`lean` は本体の部品の役割、`contribution` は変更の出し方、`trial` は検査器を速くするための試行と記録の形式。`trial_contribution` と `lean_trial` は 2 つを結ぶ解釈 |
| `library/standard/ライブラリ名/` | 標準ライブラリ。言語が携えるもの。中身は下の表 |
| `library/primitive/ライブラリ名/` | 意味を言語の辞書が与えるライブラリ。`number` と `variable`。標準ライブラリも、これには依ってよい |
| `library/取得元/ライブラリ名/` | ほかから取ってきたライブラリ |
| `cscl/backend/` | Lean で書いた本体。ディレクトリは、データの類をたどった道（`Text/Exchange/Order/` など）。どの部品がどこに立つかは、`domain/backend/description/lean/` に CSCL で書いた役割から決まる |
| `cscl/dict/` | 言語の辞書 |
| `cscl/cases/` | 検査のテストケース。ディレクトリは、`domain/backend/requirement/layout/` に CSCL で書いた類と種差の定義をたどった道。`input` は与えるもの（`unit` は原稿 1 つ、`integration` は領域で、`program` は書き出して動かし、`analysis` は書き出さない。`analysis` のうち `reading` は読むだけ、`question` は質問する）。`expectation` は出るべきもの（`exact` は同じであること、`bound` は上限以下であること）。`question/領域名/` に置いた質問は、そのまま聞かれる |
| `cscl/template/` | `new` が写すひな形の原稿。根と同じ並びで、`program` という名前を新しい名前に置き換える。`observation` は、動かして見た結果を文にする形で、見た値の入る所が穴になっている。本体には、ひな形の語は書かれていない |
| `cscl/tool/` | フックと検査の道具（Rust）。ターンの終わりに変更をカノンと照らさせる問いは `src/review.txt`、関係が入力か結果かを宣言を伏せて聞く問いは `src/role.txt`、直さない理由が場所についての根拠かを聞く問いは `src/ground.txt`。疑いの記録は `memory/doubts.jsonl` |
| `memory/` | 作業の記録。目的と規範（カノン）は `domain/backend/requirement/canon/` にあり、他の領域と同じように参照できる。CSCL で書いてある。PR ごとの記録は `memory/proposals/` に分けて置く |

領域がどこに立ち、何に依ってよいかは、`domain/backend/requirement/layout/` に CSCL で書いてあります。ディレクトリの名前も、そこに書いた類と種差の定義から決まります（`backend` は `domain` の種なので `domain/backend/`、`standard` は `library` の種なので `library/standard/`）。`layout` 自身の場所も、そこに書いてあります（`layout = backend { locates(_, _) }`）。道具は決まった場所から読み始め、読んだ定義が同じ場所を指さなければエラーにします。自分の領域はライブラリに依ってよく、ライブラリは自分の領域に依れません。標準ライブラリは、意味を辞書が与えるライブラリ（`library/primitive/`）のほかには、どのライブラリにも依れません。言語自身を説明する `domain/backend/` には、プログラムもライブラリも依れません。`configuration/` には、何も依れません。構成が依る領域に、ライブラリの解釈が 2 つ以上あるとき（`os` には `os_linux` と `os_windows` がある）、構成はそのどれか、または自分で書いた解釈を使わなければなりません。使っていなければエラーにし、選べる解釈を `one_of` に出します。CPU の命令のように、ファイルの中身を直接言う領域は除きます。同じ名前の領域は、2 か所に置けません。テストケースのディレクトリでは、1 つの類を分ける軸（射）は 1 つだけで、その個数のどれもがちょうど 1 つの種に入ることも確かめます。別の軸で分けるときは、もう 1 段下げます。

標準ライブラリは、OS を替えたら変わるか、CPU を替えたら変わるかで分けてあります。両方で変わるもの（終わる依頼の番号など）は、どちらの領域にも入れず、解釈に置きます。

| ライブラリ | 言うこと |
|---|---|
| `os` | OS と、プログラムが OS に頼むこと。どの OS かは出ない |
| `calling` | OS を呼ぶことと、値をどのレジスタで渡すかの規約。どの OS にも共通 |
| `os/linux`、`os/windows` | `os` の種。その OS の依頼。CPU の上での呼び方や、プログラムの始め方は、同じライブラリの中の解釈に置く |
| `file` | ファイルと、その中のバイト。何バイトかに分けて置く値と、その並べ方（リトルエンディアンとビッグエンディアン）。どちらの並べ方かは、ここでは決めない。CPU も OS も出ない |
| `storage` | 記憶域。書くと何が変わり、書かないときと電源断のあとに何が残るか。種は、名前で見つかるか（`file` と `memory`。`memory` は番地で直接読め、読んだときの中身が得られる）、書ける場所があるか（`writable` と `read_only`）、電源断を越えて残るか（`durable` と `volatile`）で分かれる。`ram` と `rom` はその組み合わせ |
| `cpu`、`assembly` | CPU の働きと、命令 |
| `executable` | 実行ファイルの形。その下に `elf`（Linux の ELF）と `portable`（Windows の PE） |
| `execution` | 動かして見たこと |
| `bits` | ビット列。いちばん下のビット（`sets`）と、それを除いた残りの列（`rests_on`）で表し、1 を足すとそれぞれがどうなるかを言う。幅は残りの列をたどれる回数（`octet` は 8、`double` は 16）。大小は、2 つの列を下のビットから順に引いたときの借り（`borrows`）で表す。最後の桁でも上から借りる必要があれば、引かれる側が小さい。符号は `octet` のいちばん上のビットで決まる（`negative` と `nonnegative`）。2 つの列は、下に来る列と上に来る列を言って 1 つにつなぐ（`concatenation`）。数も CPU も出ない。記憶域の番地と中身をビット列で表す解釈（`storage_bits`。中身は 1 バイト、隣の場所の番地は 1 を足したもの）も、同じライブラリに置く |
| `node` | 行き先が高々 1 つの節（`next`）。行き先は重なってよい。飛び先や、残りの桁のような関係が、これを類にする |
| `sequence` | 列と、その項目。ほかの領域の「次」「属する」「最後」の関係が、これを類にする。前後は互いに高々 1 つ（`precedes`）、属する列（`part_of`）、列の最後（`last_of`） |

意味を辞書が与えるライブラリ（`library/primitive/`）は、次の 2 つです。

| ライブラリ | 言うこと |
|---|---|
| `number` | 数。次の数（`successor`）と大小（`magnitude`）を、辞書が Lean のものに結ぶ |
| `variable` | 出来事と、それが受け取る値（入力）・生む値（結果）。どの関係で入力・結果と読むかを、辞書が `role` で言う。使うのは解釈だけ |

ライブラリの中に置けるのは、次の 3 種類のディレクトリだけです。

- ライブラリと同じ名前の領域（`library/standard/os/linux/linux`）
- その領域から依存先の領域への解釈。名前は `相手_自分`（`library/standard/os/linux/os_linux`）
- その領域の種を言うライブラリ（`library/standard/os/linux`）

種は、類のライブラリの中に置きます。何の種かは、類への解釈に、自分と同じ名前の語を類と種差で定義して言います（`os_linux` の `linux = os.os { offers(_, linux.service) }`）。解釈の相手はいくつあってもかまいませんが、類は 1 つだけです。どの種でもない領域は、自分と同じ名前の `object` を持ちます（`os = object`）。どちらも無ければ、類の書き忘れとしてエラーになります（`genus_told`）。両方あってもエラーになります（`told_once`）。類の外に置いた種も、種でないのに中に置いたライブラリもエラーになります。

ライブラリと同じ名前の領域は、自分の `object` を 1 つ以上宣言し、`morphism` の始域か終域の少なくとも片方は、自分の `object` でなければなりません。始域も終域もほかの領域の `object` である `morphism` は、解釈に置きます。ライブラリが宣言する `morphism` は、どれも、その領域の法則の少なくとも 1 つに使われていなければなりません。法則が何も言わない `morphism` で概念を分けても、何も違いが出ないからです。自分の領域ではエラーにせず、`idle` に出します。

解釈は、名前の両側の領域に、実際に依っていなければなりません。どれかを破るとエラーになります。

## このリポジトリで作業する

決まりは [CLAUDE.md](CLAUDE.md) にあります。人にも AI にも同じです。変えたら、push の前に検査を全部通します。最後が `failed:0` なら通っています。

```bash
sh .claude/hooks/cscl.sh check
```

## ライセンス

[MIT](LICENSE)
