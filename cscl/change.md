# 遷移系の構文の案（レビュー用、未実装）

状態系の記号をそのまま使い、中心になる記号を 1 つ足す。

| 記号 | 読み | 側 |
|---|---|---|
| `a : b` | a は b である | 状態 |
| `a -> b` | a が b になる | 遷移 |

遷移は、状態の記述から状態の記述への対応。左右は状態系の種差で書く。
左は「起きるために成り立っていること」、右は「起きた後に成り立つこと」。右で触れないことは、そのまま残る。

## 例: ログイン

状態の側。今の構文でそのまま書ける。失敗は数の欄ではなく、「失敗した試み」が何個あるかで書く。

```
account, password, attempt, session = object
opened_by = morphism(account, password)
failed    = morphism(attempt, account)
of        = morphism(session, account)
tried     = morphism(attempt, password)

locked = account { failed[3..](attempt, _) }
inside = account { of(session, _) }
```

射は、日本語では動詞になる。辞書に動詞を 1 つ登録すると、両側からの読みが出る（下は翻訳器の出力。辞書は試しの物）。

| 射 | 左の端から言う | 右の端から言う |
|---|---|---|
| `opened_by` | 合言葉が開く口座 | 口座を開く合言葉 |
| `failed` | 口座に失敗した試み | 試みが失敗した口座 |
| `of` | 口座に属する接続 | 接続が属する口座 |
| `tried` | 合言葉を使った試み | 試みが使った合言葉 |

`locked` は「少なくとも3つの試みが失敗した口座」、`inside` は「ある接続が属する口座」になる。

`tried` を消すと、`attempt` と `session` は名前でしか区別できないとして拒まれる（`automorphism`）。
実際に 2 つを分けているのは「失敗で増えるか、成功で生まれるか」という遷移なので、遷移系ができたら、遷移も区別の材料に入れる。

遷移の側。

```
enter = change(account, password)
enter = account { opened_by(_password), failed[..2](attempt, _) } -> inside { failed[0](attempt, _) }
miss  = account { opened_by[0](_password) }                       -> account { failed[+1](attempt, _) }
login = enter | miss
```

- `change(account, password)` は、何が変わり、何が渡されるか。`morphism(a, b)` と同じ書き方。
- `_password` は、渡されたその 1 つを指す。`password` と書くと「ある合言葉」になる。
- `[+1]` は「今より 1 つ多い」。`->` の右だけで使える。

## 右に書いたことの意味

変わるのは、書いたことを成り立たせるのに要る分だけ。ほかは残る。

- **残るのは射だけ。** `locked` のような定義した語は、変わった後の射から計算し直す。だから `locked` が古いまま残ることはない。
- **合成を全部広げてから、残りを決める。** 遷移ごとに「ほかは変わらない」と決めてから合わせると、`&` で必ず矛盾する。
- **後の状態が 1 つに決まらない書き方は拒む。** 右に書けるのは `[0]`（全部なくす）、`[+1]`（新しく 1 つ増やす）、`[1..]`（なければ 1 つ作る）など。`[..2]` は、どれをなくすかが決まらないので書けない。
- **残るものと、変えるものを必ず知らせる。** 書き忘れは、残ることの一覧にしか現れないため。

```
[INFO] change:miss / changes:[failed] / keeps:[opened_by, of, tried]
[INFO] morphism:failed / changed_by:[enter, miss]
```

## どちらかが起きる: `|`

- どの左にも当たらない状態があれば拒む。何も起きないなら、`a -> a` と書く。
- 左が重なる所では、どちらでも同じ結果になると証明できれば通し、できなければ拒む。並べる順番に意味は無い。

上の `login` は「合言葉は正しいが 3 回失敗している口座」が漏れているので拒まれ、次を足すことになる。

```
barred = locked { opened_by(_password) } -> locked { failed[+1](attempt, _) }
login  = enter | miss | barred
```

## 続けて `;`、同時に `&`

```
renew = login ; leave
both  = miss & count
```

- `a ; b`: a の後（残るものも含む）が、b の前を満たすと証明できなければ拒む。
- `a & b`: どちらを先にしても、もう一方が起きられ、同じ結果になると証明できなければ拒む。
- どちらも 1 つの遷移になる。始まりと終わりが 1 つずつで、`&` の中の全部が終わるまで先へ進まない。
- 裏で走らせ続けるもの（スレッドの起動）は書けない。錠も書かない。
- `[+1]` どうしは `&` にできる。2 つの失敗が同時なら 2 つ増える。`[+1]` と `[0]` は順番で変わるので拒む。

どちらが先に届くかが外で決まるもの（2 人が同時にログインするなど）は、届いた順の並びを、渡されるものとして書く。
決まっていないことは外にあり、遷移の中には無い。

## 起きることについての主張

```
stays_locked = login(locked)[all] : locked      # 締め出された口座は、login の後も締め出されたまま
```

## 不変条件: 成り立ってはならないことを証明する

前提を事実として書き、あってはならないことを問う。試験と違い、書いた前提を満たす全ての場合について答える。

| 場面 | 例 | 今 |
|---|---|---|
| 状態の不変条件 | 締め出された口座に接続は無い | できる。`samples/static/invariant.cscl` |
| 前提どうしの矛盾 | 前提に反する事実を書いた | 拒む。証明が見つかる範囲で |
| 1 つの遷移が不変条件を保つ | 締め出された口座は、login の後も締め出されたまま | 旧い案の書き方で、できる。`samples/login.cscl` |
| 仕組み全体が保つ | どの順で何回動いても破れない | この案で書ける。未実装 |
| 同じものを 2 度指す条件 | 申請した本人が、その申請を承認してはならない | できる。`samples/approval.cscl` |
| 破れる例を見せる | 証明できない時に、例を 1 つ出す | できる。1 種類につき 4 個までの範囲で探す |
| いつか必ず起きる | 申請は、いつか必ず処理される | 対象外 |

仕組み全体には、新しい記号は要らない。全部の遷移を `|` で並べ、始まりで成り立つことと、どの遷移も壊さないことを言う。

```
system = login | logout | expire
start  = account[all] : safe           # 始まりで成り立つ
kept   = system(safe)[all] : safe      # どの遷移も壊さない
```

## 問うこと

```
is_inside = account -> inside?
```

何も変えずに答えを返す遷移。答えと変化の両方を持つ遷移は書けない。両方要るなら `;` で分ける。

## 層の間の対応（機械語）

読み替えは、対象を対象に、遷移を遷移に写す関手。写してから動かした結果と、動かしてから写した結果が同じになることを証明する。

```
on_cpu = functor(account, x86.cpu) { login = login_code }
```

## 根拠にした歴史

| 決めたこと | 過去に分かったこと | 出典 |
|---|---|---|
| 書かないことは残る | 全部書かせると、手続きの合成と継承が壊れる。「ほかは変わらない」は「別に述べない限り」と読み、合成を広げた後で適用すると望む意味になる | [Borgida・Mylopoulos・Reiter 1995](https://www.cs.toronto.edu/kr/papers/ieee-tse.pdf) 2.4 節、4 節 |
| 射ごとに、変えるものを出す | 「何を変えないか」ではなく「これを変えうるのは何か」を述べる方が短く、事後条件から機械的に作れる場合がある | 同 3 節 |
| 残るものを知らせる | TLA+ は残るものを書かせる。冗長に見えるが、値の書き忘れを見つけるのに役立つ、というのが設計者の反論 | [Lamport](https://www.microsoft.com/en-us/research/wp-content/uploads/2006/04/Chapter-in-Software-Specification-Methods.pdf) 7.7 節 |
| 漏れと重なりを機械が拒む | 航空機の要求仕様で、独立した 2 班の点検が見落とした漏れ 17 件と重なり 57 件を、検査器が数分で見つけた。見つけやすいはずの表で書かれていた | [Heitmeyer ほか 1998](https://homepages.laas.fr/kader/Heitmeyer.pdf) |
| 漏れは「何もしない」ではない | どの条件も成り立たない `if` は異常終了とする | [Dijkstra 1975](https://www.cs.utexas.edu/~EWD/transcriptions/EWD04xx/EWD472.html) |
| 並べる順番に意味は無い。重なっても同じ結果ならよい | `x ≥ y` と `y ≥ x` の両方で書いた最大値のように、重なりを許すと対称に書ける。Dijkstra は結果が違っても許すが、ここではカノンの `one_way` により許さない | 同 |
| `[+1]` は「今より」で書く | 値の代入として書くと、2 を足すことと 3 を足すことが同時に起きた時に矛盾になる。同じ 2 を 2 回なら 1 回分になる | [Gurevich・Tillmann](https://web.eecs.umich.edu/~gurevich/Opera/156.pdf) 1 節 |
| スレッドを書かせない | 専門家の点検と 100% の網羅率の試験を通ったコードが、4 年後に止まった。決まった結果には決まった手段を使い、決まらないことは要る所だけに明示する | [Lee 2006](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2006/EECS-2006-1.pdf) 4 節、結論 |
| `&` は全部終わるまで出ない | 裏で走るものを許すと、呼んだ側から何が終わったか分からなくなる。旧い手段を残すと保証が崩れる | [Smith 2018](https://vorpus.org/blog/notes-on-structured-concurrency-or-go-statement-considered-harmful/) |
| 問いは変えない | 命令と問い合わせを分ける原則（Meyer）。原著は未確認 | [Fowler の解説](https://www.martinfowler.com/bliki/CommandQuerySeparation.html) |

「後の状態が 1 つに決まらない右を拒む」は、カノンの `one_way` から導いたもので、先例から借りたものではない。
