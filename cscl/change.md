# 遷移系の構文の案（レビュー用、未実装）

状態系の記号をそのまま使い、足す記号を 1 つに抑える。

| 記号 | 読み | 側 |
|---|---|---|
| `a : b` | a は b である | 状態 |
| `a -> b` | a が b になる | 遷移（足すのはこれだけ） |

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

`tried` を消すと、`attempt` と `session` は名前でしか区別できないとして拒まれる（`automorphism`）。
実際に 2 つを分けているのは「失敗で増えるか、成功で生まれるか」という遷移なので、遷移系ができたら、遷移も区別の材料に入れる。

遷移の側。

```
enter = change(account, password)
enter = account { opened_by(password), failed[..2](attempt, _) } -> inside { failed[0](attempt, _) }
miss  = account { opened_by[0](password) }                       -> account { failed[+1](attempt, _) }
login = enter | miss
```

- `change(account, password)` は、何が変わり、何が渡されるか。`morphism(a, b)` と同じ書き方。
- 左右の `password` は、渡されたその 1 つを指す。
- `[+1]` は「今より 1 つ多い」。`->` の右だけで使える。

## どちらかが起きる: `|`

カノンの `one_way`（どの状態も高々 1 つの状態に移る）を、ここで確かめる。

- 左が重なる遷移を `|` で並べたら拒む。上から順に試す、という暗黙の順番は作らない。
- どの左にも当たらない状態があれば知らせる。上の例では「合言葉は正しいが、3 回失敗している口座」が漏れていて、次を足すことになる。

```
barred = locked { opened_by(password) } -> locked { failed[+1](attempt, _) }
login  = enter | miss | barred
```

## 続けて、同時に

```
renew = login ; leave        # 続けて
both  = login & count        # 同時に
```

- `;` は射の合成。左の遷移の「後」が、右の遷移の「前」を満たさなければ拒む。
- `&` は、どちらを先にしても同じ結果になると証明できた時だけ通る。スレッドや並列は、この証明がある所にだけ許す。だから、錠や競合の扱いを書き手に任せない。
- 同じ口座への 2 つの `login` は、順番で結果が変わるので `&` にできない。別々の口座なら通る。

## 起きることについての主張

状態系の `:` で書ける。遷移も語なので、主張の左に置ける。

```
stays_locked = login(locked)[all] : locked      # 締め出された口座は、login の後も締め出されたまま
```

## 問うこと

問いは、状態を変えずに答えを返す遷移。

```
is_inside = account -> inside?
```

答えは「はい」「いいえ」「証明が見つからない」の 3 つ。最後の 1 つが返りうる問いは、実行する原稿では拒む。

## 層の間の対応（機械語）

読み替えは、対象を対象に、遷移を遷移に写す関手。

```
on_cpu = functor(account, x86.cpu) { login = login_code }
```

写してから動かした結果と、動かしてから写した結果が同じになることを証明する。

## 決めてほしいこと

1. **`->` の右で触れないことは残る**、でよいか。もう一つの案は、残ることも全部書かせる方法。安全だが、機械語では毎回すべてのレジスタを書くことになる。勧めるのは前者。
2. **漏れ**（どの左にも当たらない状態）は、警告か、拒否か。勧めるのは拒否。「何も起きない」のも、書いて選ぶべきことなので。
3. **`[+1]`** という書き方。もう一つの案は、試みを 1 つ加えると書く `+ attempt { failed(_) }`。種差だけで書けるが、長い。勧めるのは前者。
