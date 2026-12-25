# プログラマのための CSCL 入門: 認証を例に

> 文中の `samples/` は、もう置いていない。git の `6797b3e` にある。

CSCL でまず書くのは、処理ではなく**仕様**です。データモデルと「常に成り立つべきこと」を書くと、抜けている仕様を反例で返します。
テストは選んだ入力だけを試しますが、`[YES]` と出たものは、書いた前提を満たす**全ての場合**で成り立ちます。


## 先に: ここに書くのはプログラムではない

状態の側には、実行されるものが 1 つもありません（実行されるのは遷移で、6 で扱います）。書くのは「何があり、何が成り立つか」だけです。記号はプログラムに似ていますが、意味は違います。

| 見た目 | プログラムなら | CSCL では |
|---|---|---|
| `belongs_to(_, account)` | 関数を呼ぶ | 「アカウントに属する」。何も呼ばず、何も返さない |
| `locked = ...` | 変数に代入する | 言葉を定義する。後から変わらない |
| `account { ... }` | 値を作る、ブロックを実行する | 「…であるアカウント」。何も作らない |
| `belongs_to[1]` | 1 番目の要素 | ちょうど 1 つ |
| 行の順番 | 上から実行する | 使う言葉を先に書くだけ。時間の順ではない |
| 書いていないこと | 無い、または初期値 | **分からない**。あるともないとも言っていない |

一番間違えやすいのは最後です。`opens` を 1 つも書かなくても「開くパスワードは無い」ことにはなりません。無いなら `[0]` と書きます。
近いのは、コードよりも SQL のスキーマと制約です。下の対応も、とっかかりのたとえに過ぎません。

知っているものとの対応はこうです。

| CSCL | SQL なら | 型で言えば |
|---|---|---|
| `account = object` | テーブル | 型（中身は空） |
| `belongs_to = morphism(session, account)` | 中間テーブル（多対多） | 組の集合 `Set<[Session, Account]>` |
| `session { belongs_to(_, account) }` | `WHERE EXISTS (...)` で絞ったビュー | 絞り込んだ型 |
| `session[all] : session { belongs_to[1](_, account) }` | `NOT NULL` の外部キー列 `account_id` | フィールド `account: Account` |

列や `NULL` はありません。関係は全部 `morphism` で、多対多から始まり、制約を足して狭めます。
`true` と `false` もありません。`belongs_to` は、呼ぶと真偽を返す関数ではなく、「属する」という関係そのものです。成り立つかどうかは、書いた前提から証明します。

## 1. データモデルを書く

`auth.cscl` を作り、テーブルを考えるつもりで書きます。

```
account, password, session, failure = object
belongs_to  = morphism(session, account)     # セッションは、アカウントに属する
used        = morphism(session, password)    # セッションは、パスワードを使って始めた
opens       = morphism(password, account)    # パスワードは、アカウントを開く
happened_on = morphism(failure, account)     # 失敗は、アカウントに起きた

one_owner    = session[all] : session { belongs_to[1](_, account) }
one_password = session[all] : session { used[1](_, password) }
```

失敗の回数は、数の列ではなく「`failure` が何件あるか」で書きます。

## 2. 条件に名前を付ける

コードなら `isLocked(account)` を書くところです。

```
locked = account { happened_on[3..](failure, _) }     # 失敗が 3 件以上起きたアカウント
```

読み方は「`account` のうち、`{ }` の条件を満たすもの」です。`_` は、いま説明しているもの（ここではアカウント）です。
かっこの中の順は宣言どおり（失敗, アカウント）で、アカウントの位置に `_` を置きます。

## 3. 保証したいことを問う

「ロックされたアカウントに、生きているセッションは無い」はずです。問います。

```
sh cscl/try.sh auth.cscl 辞書 'locked[all] : account { belongs_to[0](session, _) }'
```

```
[UNPROVED] ... / fails_when:[happened_on(failure.1, account.1), happened_on(failure.2, account.1), happened_on(failure.3, account.1), belongs_to(session.1, account.1), ...]
```

反例は「失敗が 3 件あるのに、`session.1` が属している」です。ログイン中に、別の場所から 3 回失敗されるとこうなります。
**ロックした時に既存のセッションを切るのか**を、まだ決めていなかったわけです。切ると決めたなら、書き足します。

```
cut_off = locked[all] : account { belongs_to[0](session, _) }
```

切らないと決めたなら、この保証のほうが間違いです。どちらにするかは、書く側が決めます。

## 4. 起きてはならない状態を書く

次は「別のアカウントのパスワードで始めたセッション」です。モデルでは防げているでしょうか。

```
stolen = session { belongs_to(_, account { opens[0](password { used(_session, _) }, _) }) }
```

入れ子は、コードを内側に辿るのと同じ順に読みます。

| 部分 | 意味 |
|---|---|
| `session { belongs_to(_, account { ... }) }` | 次のようなアカウントに属するセッション |
| `account { opens[0](password { ... }, _) }` | 次のようなパスワードが、1 つも開かないアカウント |
| `password { used(_session, _) }` | **その**セッションが使ったパスワード |

`_session` は、外側の `session` を指します。クロージャで外の変数を使うのと同じです。
ただの `session` は「どれかのセッション」で、内側で同じ名前の新しい変数を作ったことになります。

`session[all] : not(stolen)` を問うと、これも反例が返ります（`opens` が 1 つも無いのに、`used` がある）。照合の規則を書いていなかったので、足します。

```
right_password = session[all] : not(stolen)
```

## 5. 足した規則から何が言えるか

```
[NO]  あるセッションは、ロックされたアカウントに属する             / from:[cut_off]
[YES] どのセッションも、失敗が 2 件以下のアカウントに属する        / from:[one_owner, cut_off]
[YES] どのセッションも、パスワードが開くアカウントに属する         / from:[one_owner, right_password]
```

（読みは短くしています。）`from` は根拠にした規則です。規則を 1 つ消すと、何が言えなくなるかが分かります。
`hold_together:yes` は、規則どうしが矛盾していないことを表します。`[UNPROVED]` で反例も出ないときは、何も分かっていません。

## 6. 処理を書く

ここから先の `login` の書き方は**保留中の案で、まだ動きません**（`change.md`）。今の案ではこうなります。

```
login = change(account, password)
right = account { opens(_password, _), happened_on[..2](failure, _) } -> account { belongs_to[+1](session, _), happened_on[0](failure, _) }
wrong = account { opens[0](_password, _) }                            -> account { happened_on[+1](failure, _) }
login = right | wrong
```

`前の状態 -> 後の状態` で、書かなかったものは変わりません。目指しているのは、ここで 3 と 4 の規則を破る処理を拒むことです。
この `wrong` は、3 回目の失敗でセッションを切っていないので `cut_off` を破ります。

## 書くときの順番

1. データモデルを書く（`object` と `morphism`、外部キーに当たる制約）
2. `isXxx` に当たる条件に名前を付ける
3. 保証したいことを問い、反例を見る
4. 反例が困るものなら規則を足す。困らないものなら、保証のほうを直す
5. 3 に戻る

完成品は `samples/auth.cscl`、辞書（読みの日本語）は `samples/auth.ja.cscl`、構文の一覧は `state.md` です。
具体的な行を並べて `{ }` を作らせる `draw.sh` もあります（例は `samples/approval.scene`）。
