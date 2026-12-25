# 証明を書く構文（案・レビュー待ち）

探して見つけさせるのではなく、筆者が段を書き、道具は段ごとに確かめる。**新しい記号は要らない。** 記憶と同じ `because` と `saying` を使う。
この書き方を読む道具は、まだ無い。下の段は、中身を 1 つずつ別の仕組みで Lean に確かめさせたもの。

## 1 段の形

```
locked_kept = step { because(need_6), because(locked_safe), saying(change { starts_at(_, locked) }[all] : kept), opening(kept) }
```

- `because`: この段が使ってよい文。書いていない文は使われない。
- `saying`: この段で言えること。次の段の `because` になる。
- `opening`: 定義まで開いて見る語。書いていない語は、名前のまま扱う。

## 実例: ログイン

「安全な状態から始まる遷移は、どれも安全な状態で終わる」。安全 = 失敗の回数が 3 を超えていない。`need_4` などは `samples/login/need.cscl` の要求。

```
over   = integer { next(integer { next(integer { next(integer { next(integer, _) }, _) }, _) }, _) }
safe   = state { counts[0](_, over) }
near   = state { counts[0](_, 3), counts[0](_, over) }
grown  = state { counts(_, integer { next(integer { counts(near, _) }, _) }) }
kept   = change { ends_at(_, safe) }
usable = change { starts_at(_, safe), starts_at[0](_, locked) }
```

| 段 | 言えること | 使う文 | 開く語 | 結果 |
|---|---|---|---|---|
| `clear_safe` | `clear[all] : safe` | `need_5` | clear safe over next integer | 通る |
| `locked_safe` | `locked[all] : safe` | `need_5` | locked safe over next integer | 通る |
| `grown_safe` | `grown[all] : safe` | `need_5` | grown near safe over next integer | **通らない** |
| `locked_kept` | `change { starts_at(_, locked) }[all] : kept` | `need_6` `locked_safe` | kept | 通る |
| `right_kept` | `passing { starts_at[0](_, locked) }[all] : kept` | `need_8` `clear_safe` | kept | 通る |
| `wrong_fails` | `usable { takes[0](_, password { opens(_, account { acts_on(_change, _) }) }) }[all] : failing` | `need_4` | usable failing | 通る |
| `wrong_grown` | `failing { starts_at(_, near) }[all] : change { ends_at(_, grown) }` | `need_1` `need_7` | failing rising locked grown near | 通る |
| `wrong_kept` | `failing { starts_at(_, near) }[all] : kept` | `wrong_grown` `grown_safe` | kept | 通る |
| `usable_near` | `usable[all] : change { starts_at(_, near) }` | `need_1` | usable near locked safe | 通る |
| `usable_kept` | `usable[all] : kept` | `right_kept` `wrong_fails` `usable_near` `wrong_kept` | usable passing | 通る |
| `stays_safe` | `change { starts_at(_, safe) }[all] : kept` | `locked_kept` `usable_kept` | usable | 通る |

- **場合分けに専用の書き方は要らない。** `usable_kept` は、正しいときの文と違うときの文を理由に並べただけ。どちらかを抜くと拒まれる（両方試した）。
- 途中の文が長いと、規範の「一度に使う語は 7 まで」で拒まれる。途中の形に名を付けることになる。

## まだ言えないこと

1. **数は、0 か、何かの次である。** `grown_safe` に要る。
2. **最初で成り立ち、1 つ進めても成り立つなら、何回目でも成り立つ。** 「何回失敗しても」に要る。

2 つは別のもの。Lean で確かめた。

- 1 があれば、`grown_safe` は数を探さずに出る。
- 1 から 2 は出ない。0 から始まる列の横に「自分の次が自分」のものを 1 つ置くと、どれも「0 か、何かの次」なのに、0 から進んでもそこには着かない。
- 2 に要るのは「どの数にも、0 から次へ進んで着く」。これがあれば 1 も出るので、足すなら 2 の方だけでよい。

## 確かめ方で分かったこと

自動で探させると、使える事実を 1 つ余分に渡しただけで、通っていた段が通らなくなった。
そのため、理由ごとに「いま話しているものに当てはまる／当てはまらない」の 2 つに分け、それから組み合わせる、と手順を決めた。ただし、組み合わせるところには Lean の `grind` をまだ使っている。
