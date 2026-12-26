# 証明を書く

> 文中の `samples/` は、もう置いていない。git の `6797b3e` にある。

**理由は書かない。言えることだけを書く。** 理由が 1 通りに決まるので、道具が出す。決まらなければ拒む。

## Lean と比べる

同じ 1 段「ロック中から始まる遷移は、安全な状態で終わる」。

```lean
-- Lean: 何を、どれを使って、どう示すかを書く
theorem locked_kept : ∀ c, (∃ s, starts c s ∧ locked s) → kept c :=
  fun c h => let ⟨s, e, l⟩ := need_6 c h; ⟨s, e, locked_safe s l⟩
```

```
# 初めの案: 使う文と開く語を書く。Lean の `unfold kept; grind only [need_6, locked_safe]` を写しただけ
locked_kept = step { because(need_6), because(locked_safe), saying(change { starts_at(_, locked) }[all] : kept), opening(kept) }

# 今: 言えることだけを書く
locked_kept = change { starts_at(_, locked) }[all] : kept
```

| | Lean | CSCL |
|---|---|---|
| 証明とは | 成り立つと言える道が 1 つ**ある** | 成り立つ理由が 1 組**だけである** |
| 理由 | 書く。ほかの理由があっても何も言わない | 書かない。決まるので道具が出す。2 組あれば拒む |
| 要求が 1 つ余っている | 気づかない（使わなくても通る） | 分かる |
| 同じことを 2 か所で要求している | 気づかない | 両方の名を挙げて拒む |
| 要求を 1 つ変えたら | 通らなくなった証明が分かる | 崩れる結論と、崩れ方の例が先に分かる |
| 途中のものに名を付ける | 取り出すたびに付け、同じものだと示す段も要る | 付けない。`[1]` のものは「それ」で 1 つに決まる |

## 理由が 1 組だけであることの確かめ方

要求を 1 つだけ抜き、ほかは全部残して、結論が崩れる例を描く。

- 描けたら、その要求はどんな理由の組にも必ず入る（それ抜きでは、残り全部を使っても出ないから）。
- 必ず入るものだけで結論が出るなら、それより小さい組も、ほかの組も無い。理由は 1 組に決まる。
- 必ず入るものだけでは出ないなら、2 通り以上ある。同じことが 2 か所で要求されている。

`login/need.cscl` の `need_1`〜`need_8` で「安全な状態から始まる遷移は、安全な状態で終わる」を試した。

| 抜いた要求 | 描けた崩れ方 |
|---|---|
| なし | 下の 6 つは、どれも拒まれた |
| `need_1` 始まりは 1 つ | 0 回と 5 回の両方から始まり、6 回で終わる |
| `need_4` パスワードは 1 つ | パスワードを受けずに、0 回から 4 回になる |
| `need_5` 回数は 1 つ | 終わりの状態が、0 回でも 4 回でもある |
| `need_6` ロック中はロックのまま | 3 回から 4 回になる |
| `need_7` 違えば 1 つ増える | 0 回から 4 回になる |
| `need_8` 合えば 0 に戻る | 合っているのに 4 回になる |

`need_2`（終わりは 1 つ）と `need_3`（口座は 1 つ）は、この結論の理由ではない。Lean に手で書いた証明も、この 2 つを使わない。
`need_6` と重なる要求 `again`（3 回から、3 回でない所で終わらない）を足すと、理由が `[need_6]` と `[need_2, again]` の 2 組になり、拒まれる。`again` は「終わりは 1 つ」と合わさって初めて `need_6` の代わりになる。

## 書く体験

1. 言えるはずの文を書く。要求（`.cscl`）と分けて `.why` に書く。
2. 道具の答えは 4 つ。

| 答え | 意味 | 筆者がすること |
|---|---|---|
| 理由は [...] | 1 組に決まった | 何もしない |
| 崩れる例 | 出ない | 要求を足すか、文を直す |
| 理由が 2 組 | 同じことが 2 か所にある | どちらかを消す |
| 決められない | 例も描けず、出ることも確かめられない | 間に入る文を 1 つ書く |

筆者が「証明を書く」のは、最後の「間に入る文」だけになる。

## 動かし方

```bash
sh cscl/domain.sh 領域 en 'why "文", "文"'
```

`文.why` に、言えるはずの文を 1 行に 1 つ書く。上の行で確かまった文は、下の行で使われる。

```
[YES] why:"every change which starts at a locked state is a kept change" / reason:[need_5, need_6]
[FAIL] why:"every change is a kept change" / code:does_not_follow / case:[..., counts(state.1, 5), counts(state.2, 6)]
[FAIL] why:"every change which starts at a locked state is a change which ends at a locked state" / code:more_than_one_reason / reasons:[[need_2, again], [need_6]]
[OPEN] why:"..." / in_every_reason:[...]
```

例は `samples/login/safe.cscl`（途中の形の名前）と `safe.why`（文）。11 の文で「安全な状態から始まる遷移は、安全な状態で終わる」まで通る。理由は 1 つも書いていない。
崩れる例の数も、道具が選ぶ。

## 道具がしていること

1. 要求を 1 つずつ抜き、**その要求が破れている例**を描く。「安全でない」は「回数が 4 以上」のように言い換え、数は境目から選ぶ。描けた例は、残りの要求すべてと突き合わせる。
2. 例が描けた要求だけを理由にして、Lean に証明を確かめさせる。通れば、理由はその 1 組だけに決まる。
3. どの語の定義を開くかも決まる。1 か所にしか出ない語は、名前のままでは何ともつながらないので開く。あとは、理由が何について言っているかを開き、外側から 1 層ずつ開く。

`YES` は Lean が確かめた証明。`does_not_follow` は、要求をすべて満たす例が実際にあるということ。`OPEN` は何も言っていない。

## 何回目でも

```
first = state { reached_at(_, 0) }[all] : safe
kept  = change { starts_at(_, safe) }[all] : change { ends_at(_, safe) }
came  = state { reached_at(_, integer { next(integer, _) }) }[all] : state { ends_at(change { taken_at(_, integer { next(_, integer { reached_at(_state, _) }) }) }, _) }
went  = change { taken_at(_, integer) }[all] : change { starts_at(_, state { reached_at(_, integer { taken_at(_change, _) }) }) }
```

`came`: 後の回に着く状態には、その 1 つ前の回に行われた遷移が着く。`went`: 遷移は、それが行われた回に着いている状態から始まる。
これと「1 つだけ」の要求 3 つから、`state { reached_at(_, integer) }[all] : safe`（何回目に着く状態も安全）が出る（`samples/login/run.why`）。

- 帰納法を書く構文は無い。CSCL の数は Lean の自然数に結んであり、「どの数にも 0 から着く」は初めから意味に入っている。足した決まりは無い。
- 遷移に何が入ってきたかは、どの要求にも書いていない。だから、何が入ってきても成り立つ。
- 回を遷移の側に持たせたのは、状態の中に状態を入れ子にすると、`_state` が内側を指すため。`went` と `came` に分ければ、「その状態」は 1 つに決まる。

## 確かめた文を、理由の代わりに使う

ログインの要求（`need.cscl`）にこの回の要求（`turns.cscl`）を足すと、「何回目に着く状態も安全」まで出る。

```
[YES] why:"every state which is reached at a number is a safe state" / reason:[need_2, first, one_time, one_turn, came, went, 'every clear state is a safe state', 'every change which starts at a safe state is a kept change']
```

`' '` の中は、上の行で確かまった文。それぞれの理由は、その行に出ている。どの文を使うかは道具が決める（要求だけでは崩れる例を描き、その例が破っている文を足す）。
こうすると、1 つの結論を読むときに見るのは、その行の理由だけで済む。
ここでの「1 組」は、確かまった文をそのまま使ったときに 1 組ということ。要求まで戻したときに 1 組かは見ていない。

## 命令の働きから

`samples/processor/effects.cscl`（命令が何をするか、21 の要求）からも出る。

```
[YES] why:"every reading step which reads 3 is a step which gets a (number which a (cell which is placed at 3) contains)" / reason:[need_1, need_3, need_11, need_12]
```

場所 3 を読む命令が得る数は、場所 3 にある数である（`gets.why`）。試した値だけでなく、どの数でも成り立つ。

書かれなかったセルは、前の命令が残した同じ場所のセルの数を持つ（`keeps.why`）。

```
untouched[all] : untouched { holds(_, integer { holds(cell { placed(_, integer { placed(_untouched, _) }), left_by(_, step { after(step { left_by(_untouched, _) }, _) }) }, _) }) }
```

理由は `need_4`・`need_7`・`need_8`・`need_9`。場所を「この場所と同じ」とだけ言うので、場所がいくつあっても 1 文で足りる。命令と場所の組ごとに「変わらない」と書かなくてよい。

## まだできないこと

- 命令の並び全体から、ログインの要求を出すこと。今は 40 通りを試しただけで、証明ではない。1 つの命令の働き（上の 2 文）は出たので、次は、それを並びの順につなぐ。
- 間に入る文は筆者が書く。何を書けばよいかは、まだ示せない。
- 「どれも」の文だけを扱う。「ある…」の文は理由にも結論にもできない。
- 証明の中の組み合わせには、Lean の `grind` を使っている。通らないことが、成り立たないことを意味しないのはそのため。
