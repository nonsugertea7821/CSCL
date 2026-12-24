# 記法の案（レビュー用）

> 状態系の構文の今の形は `state.md`。この文書の状態系の節は、そこに至る途中の記録。

原稿（`.cscl`）は CSCL だけで書く。`Front.lean` が原稿を読み、Lean に直し、検査して動かす。
原稿に Lean は書けない。一意性の要請が効く保証が無いため。Lean に結ぶ語は、バックエンドの辞書 `Dict.lean` だけに置く。

実例は `samples/`、その出力の検査は `Samples.lean`。

## ログインの例

`samples/login.cscl` の全文。

```
-- What there is.
thing account "口座" has password "合言葉" text, failures "失敗" number, limit "期限" number

-- What can hold (state side).
concept locked is account with failures (number with at_least 3)
ask inside of account at number when limit more at

-- What can happen (transition side). What is not named stays as it was.
change login of account by text at number
  when password equal by, no failures at_least 3
  then failures 0, limit at + 30
  else failures + 1

-- What must follow from the above, for every account, word and time.
claim login of locked gives locked

run account with password "himitsu", failures 0, limit 0 do
  inside at 0,
  login "aaa" at 0,
  login "himitsu" at 0,
  inside at 29,
  inside at 30,
  login "a" at 30, login "b" at 30, login "c" at 30,
  login "himitsu" at 30,
  inside at 30
```

動かした結果（一部）。

```
[OK] claim:login / of:locked / gives:locked
[STEP] step:login / by:"himitsu" / at:0 / password:himitsu / failures:0 / limit:30 / locked:false
[OK] step:inside / at:29
[NO] step:inside / at:30
[STEP] step:login / by:"c" / at:30 / password:himitsu / failures:3 / limit:30 / locked:true
[STEP] step:login / by:"himitsu" / at:30 / password:himitsu / failures:4 / limit:30 / locked:true
```

`claim` の行は、すべての口座、合言葉、時刻についての証明。失敗の回数を見る条件を消した原稿では `not_proved` になる（`samples/refused/no_lock.cscl`）。

## 文法（EBNF）

```
source    = { use | thing | concept | relation | ask | change | code | read | claim | run } ;
use       = "use" string "as" name ;

(* 状態の側: 何が成り立つか *)
thing     = "thing" name text "has" name text name { "," name text name } ;
concept   = "concept" name [ text ] "is" name [ "with" diff { "," diff } ] ;
diff      = [ count ] name target | [ count ] target name "it" | [ "no" ] name "itself" ;
count     = "no" | "least" number | "most" number ;
target    = name | number | "(" name "with" diff { "," diff } ")" ;
relation  = "relation" name { text } [ "turned" text text ] "from" name "to" name "with" line { "," line } ;
line      = [ "no" ] name end { end } ;
end       = "from" | "to" | "other" ;
ask       = "ask" name places "when" cond { "," cond } ;

(* 遷移の側: 何が何になるか *)
change    = "change" name places [ "when" cond { "," cond } ]
            "then" put { "," put } [ "else" put { "," put } ]
          | "change" name "of" name "does" name { "," name } ;
code      = "code" name string ;
put       = name value | name "+" number | name name [ "+" number ] | name name { value } ;

(* 二つの側をつなぐ *)
claim     = "claim" name "of" name "gives" [ "no" ] name | "claim" name "beside" name "of" name
          | "claim" name "as" name [ "when" cond { "," cond } ] ;
read      = "read" name "as" name "through" name "with" part { "," part } ;
part      = ( name | "by" | "at" ) name ;
run       = "run" name "with" name literal { "," name literal } "do" step { "," step } ;

places    = "of" name [ "by" name ] [ "at" name ] ;
cond      = [ "no" ] ( name [ name ] [ value ] | name name name | "at" name value ) ;
value     = number | "by" | "at" [ "+" number ] ;
step      = name [ string ] [ "at" number ] ;
literal   = number | string ;
text      = 二重引用符で囲んだ日本語 ;
```

## x86 から積み上げたログイン

`samples/x86/` では、計算機と命令も CSCL で書く。下から順に次の層になる。

| 層 | 原稿 | 内容 |
|---|---|---|
| 機械語 | `code` の文 | 命令 1 つごとのバイト列 |
| 計算機 | `cpu.cscl` | レジスタを部分に持つ `thing cpu` と、命令ごとの `change` |
| 命令列 | `login.cscl` の `login_code` | 命令の `change` を `does` で並べたもの |
| 口座 | `login.cscl` の `login` | 計算機に触れない書き方 |

```
change lea_r8_si_30 of cpu then r8 si + 30
code lea_r8_si_30 "4C 8D 46 1E"

change check_pin of x86.cpu does x86.cmp_di_ax, x86.cmovne_r8_dx, x86.cmovne_r10_r9
change login_code of x86.cpu does prepare, check_pin, check_lock, store

read account as x86.cpu through x86.stands with pin x86.ax, failures x86.cx, limit x86.dx, by x86.di, at x86.si
claim login as login_code when no failures at_least 18446744073709551615, no at at_least 18446744073709551586
```

`read` は名前空間の間の読み替え。口座のどの部分を、どのレジスタが表すかを書く。
`claim … as …` は、読み替えてから命令列を動かした結果と、`login` の結果を読み替えたものが同じになることの証明。

動いたことは、本物の CPU で確かめる（`rebuild/check.sh`）。命令と命令の組 19 種と `login_code` を、2,000 通りずつの値で走らせ、`cpu.cscl` の意味と全 40,000 回で一致した。

| 分かったこと | 根拠 |
|---|---|
| 上の層の証明は、下の層にそのまま届かない | 「ロックは解けない」は口座の層で証明できる。64 ビットの層では失敗の回数が 2^64 で 0 に戻り、解ける（`round.cscl`、実機でも確認） |
| 読み替えには条件が要る | 条件を外した `claim` は `not_proved` |
| 同じ名前を層ごとに使い分けられる | 数の `at_least` と、語の `x86.at_least` |
| 命令をレジスタの組ごとに書くことになる | 部分の名前を引数に取る書き方が無い |
| 部分の名前に毎回 `x86.` が付く | `read` では計算機の側と決まっているので省ける |
| 命令列は手で書いている | `login` から命令列を作る処理は未着手 |

## 状態の側と遷移の側

| | 状態の側 | 遷移の側 |
|---|---|---|
| 文 | `thing` `concept` `relation` `ask` | `change` |
| Lean での形 | 命題（成り立つかどうか） | 関数（前のものから後のもの） |
| 書かなかったこと | 何も言わない | 元のまま |
| 種差 | 類を狭める条件 | 変わる部分とその条件 |

側を取り違えると `code:wrong_side`（`samples/refused/side.cscl`）。

## 構造の評価

| 観点 | 結果 | 根拠 |
|---|---|---|
| 継承（概念） | できる | 広い概念で成り立つ `claim` が、狭い概念でも通る（`shop.cscl` の `barred`） |
| 継承（もの） | できない | `thing` に部分を足した別の `thing` は、元の `change` を受け取らない。部分として持たせる |
| 合成 | できる | `shop` が `account` を部分に持ち、`owner login by at` で部分の変化を使う |
| 同時実行の判定 | できる | `claim f beside g` は、どちらの順でも結果が同じことの証明 |
| 競合の検出 | できる | `login` と `login` は `not_proved`（`samples/refused/race.cscl`） |
| 読んでから書くまでの割り込み | 書けない | `change` は 1 回で前から後へ移る。途中の状態を表す記法が無い |
| 実際の並列実行、待ち合わせ、通信 | 無い | `run` は 1 つずつ動かす |
| 語数の増加 | 語数の 2 乗に近い | 50 語 1.6 秒、100 語 2.8 秒、200 語 6.6 秒。新しい語を全部の語と比べ、空かどうかも調べるため |

`not_proved` は「順序で結果が変わる」ことの証明ではなく、証明が見つからなかったという意味。

長期で効くのは次の 3 つ。

1. 変わる部分が `change` に名前で書かれているので、並べて動かせる組を原稿から判定できる。後から足すのは難しい性質。
2. 1 つの `change` が触れるのは 1 つのものだけ。口座から口座への移動は、2 つを部分に持つものを作って書く。
3. 語の比較は、類が同じ語に絞らないと、1000 語の規模で重くなる。

まだ無いもの: 繰り返し、ものの集まり、原稿から別の原稿を使うこと、`change` と `ask` の日本語。

## 意味

| 記法 | Lean での中身 |
|---|---|
| `is g` | `g x ∧ …` |
| `r t` | `∃ y, r x y ∧ t y` |
| `t r it` | `∃ y, r y x ∧ t y` |
| `r itself` | `r x x` |
| `no r t` | `¬ ∃ y, r x y ∧ t y` |
| `least 2 r t` | 異なる 2 つの `y` がある |
| `most 1 r t` | 2 つあれば等しい |
| `relation` の `from`、`to`、`other` | 1 つ目の項、2 つ目の項、間にある 1 つのもの |

## 概念の例

題材は文字の並び。ここの `given` は、辞書の側で使う形。すべて `rebuild/Examples.lean` で動かし、出力も検査している。

### 語を Lean に結ぶ `given`

```
given string "文字列" : List Char → Prop := fun _ => True
given sentence "文" : List Char → Prop := fun s => ∃ t, s = t ++ ['。']
given letter "字" : List Char → Prop := fun s => ∃ c, s = [c]
given space "空白" : List Char → Prop := fun s => s = [' ']
given part "の中にある" "の中にもない" turned "を含む" "も含まない"
  : List Char → List Char → Prop := fun a b => a <:+: b
given longer "より長い" "より長くもない" turned "より短い" "より短くもない"
  : List Char → List Char → Prop := fun a b => a.length > b.length
given reverse "を逆に読んだ" "を逆に読んでもいない"
  : List Char → List Char → Prop := fun a b => a = b.reverse
```

関係には、肯定の形と否定の形を書く。`turned` の後の 2 つは、反対の端から見た形。

### 状態の側の概念 `concept`

| 記法 | 作られる日本語 |
|---|---|
| `concept piece "断片" is string with part sentence, no space part it` | ある文の中にあるどの空白も含まない文字列 |
| `concept unused is string with no part sentence` | どの文の中にもない文字列 |
| `concept varied is string with least 2 letter part it` | 少なくとも2つの字を含む文字列 |
| `concept uniform is string with most 1 letter part it` | 高々1つの字を含む文字列 |
| `concept palindrome "回文" is string with reverse itself` | 自分を逆に読んだ文字列 |
| `concept inner is palindrome with part palindrome` | ある回文の中にある回文 |
| `concept long is string with longer (sentence with no space part it)` | ある「どの空白も含まない文」より長い文字列 |

`part sentence` は「文の中にある」、`sentence part it` は「文を含む」。`it` は、定義している側が関係の 2 つ目の項に立つことを示す。

Lean での中身（`piece`）:

```
fun x => (string x ∧ ∃ y, part x y ∧ sentence y) ∧ ¬ ∃ y, part y x ∧ space y
```

そのまま Lean で証明に使える。「しんぶんし」は `palindrome` に当てはまり、「しんぶん」は当てはまらないことを、例の中で証明している。

### 関係 `relation`

```
relation together from piece to piece with sentence other, part from other, part to other
relation apart from piece to piece with no part from to, no part to from
```

- `together`: 2 つの断片が、同じ 1 つの文の中にある。`other` がその文。
- `apart`: 2 つの断片の、どちらも他方の中にない。

```
together = fun a b => (piece a ∧ piece b) ∧ ∃ o, (sentence o ∧ part a o) ∧ part b o
```

### 日本語から戻す

```
#read "ある文の中にあるどの空白も含まない文字列"   [OK] readings:1 / word:Cscl.Examples.piece
#read "ある断片を含む文"                           [OK] readings:1 / word:none
#read "断片を含む文"                               [FAIL] code:readings / count:0
```

2 つ目は、1 通りに読めるが、まだ語になっていない概念。3 つ目は「ある」が無いので読めない。

### 拒まれる例

| 書いたもの | 出力 |
|---|---|
| `concept token is string with no space part it, part sentence` | `code:same_content / as:piece` |
| `given shorter … := fun a b => b.length > a.length` | `code:turned_content / as:longer` |
| `given mixed … := fun s => piece s ∧ s = ['a']` | `code:given_uses_words / words:[piece]` |
| `concept piece_sentence "断片文" is sentence with piece part it` | `code:text_made_of_other_texts` |

### 今の語彙との対応

| 今の書き方 | 案 |
|---|---|
| `word: {extends: …, mod: {of: [v_compose, from], with: sentence}}` | `concept word is … with part sentence` |
| `mod: {of: [v_compose, to], with: sentence}` | `… with sentence part it` |
| `mod: {of: [v, from], with: x, neg: true}` | `… with no v x` |
| `mod: {of: [v, from], with: x, at: {count: {gt: 1}}}` | `… with least 2 v x` |
| `v_agree: {…, holds: [{is: refer, from: from, to: new}, {is: refer, from: to, to: new}]}` | `relation agree from … to … with refer from other, refer to other` |

## 区別の役に立たない語への警告

いつも成り立つ語と、決して成り立たない語は、何かを区別する役に立たない。宣言は要らず、語を作るときに Lean の証明で見つける。

| 語 | いつも成り立つとは | 警告 |
|---|---|---|
| 関係 | どの 2 つの間でも成り立つ | `says_nothing` |
| 概念 | 類に当てはまれば必ず当てはまる（種差が空） | `says_nothing` |
| 語 | 何にも当てはまらない（種差が互いに矛盾する） | `never_holds` |
| 型を決めた 1 項の語（`number`、`thing`） | 型がそのまま中身になる | なし |
| 上の警告が出た語を使った語 | | `built_on_empty` |

| `samples/warned/refers.cscl` | 出力 |
|---|---|
| `concept vague is decision with refers number` | `says_nothing`、`built_on_empty` |
| `concept later is vague with order (number with at_least 3)` | `built_on_empty` |
| `concept ordered is decision with order number` | `says_nothing`（どの決定にも順番がある） |
| `concept third is decision with order (number with at_least 3)` | 警告なし |

| `samples/warned/never.cscl` | 出力 |
|---|---|
| `concept torn is locked with no failures (number with at_least 2)` | `never_holds`（3 回以上で、2 回以上でない） |
| `concept edge is number with more 5, no at_least 6` | `never_holds` |
| `concept near is locked with no failures (number with at_least 4)` | 警告なし（ちょうど 3 回） |
| `claim clear of torn gives near` | `holds_of_nothing`（矛盾した概念については何でも証明できる） |

警告は、証明が見つかった語に出る。

## 拒むもの

| code | 理由 |
|---|---|
| `same_content` | 既にある語と中身が同じ |
| `turned_content` | 既にある関係の両端を入れ替えたもの |
| `not_given`、`given_uses_words` | Lean の核にも語にも無い。`given` に語が混ざる |
| `uses_too_many`、`reaches_too_many` | 直に使う語が 8 個以上、たどって着く語が 60 個以上 |
| `text_made_of_other_texts` | 日本語の語が、他の語をつないだものになる |
| `breaks_earlier_word` | 後から足した語が、前の語の文の読みを 2 通りにする |
| `wrong_side` | 状態の側と遷移の側の取り違え |
| `not_cscl` | CSCL の文でない（Lean の直書きを含む） |
| `not_proved` | `claim` の証明が見つからない |
| `readings` | 作った文の読みが 0 通りか、2 通り以上ある |

## 限界

- 日本語の文を作るのは `concept`。`relation` には自分で文を書き、`ask` と `change` は記法のまま読む。
- `given` の中の数や型の意味は、Lean の側に任せる。

## 記録（静的な記述）

記録は、語の列に代えて、文を持つ。文は中身を持つので、同じ中身の記録・食い違う記録・もう従っている記録を、Lean の証明で見つける。

```
object source, lean_text
morphism contains
concept plain is source with no contains lean_text

record plain_source by human: every source must be plain
record round by me from processor: some shown is not run
record long_entry by me: whether some entry is not (entry with most 1 made_of morpheme)
ask some source must be (source with contains lean_text)
```

- `outside` は Lean の外にあるもの（人・書類・出来事）。知られているのは、CSCL で言ったことだけ。
- `must be` は規範、`is` は事実。二つは別々に扱う。規範に合わない事実は `code:breaks` の警告になる。
- `from` は何で見たか。`whether` は、主張を伴わない問い。
- 記録の種類は、上の形の違いだけで分ける。名前だけの区別は、自然言語の語感に頼るため。
- 任意で `because`（理由）、`replaces`（置き換え）、`answers`（答え）を続ける。

日本語は、文法の語も含めて `dict/ja.cscl` と記録ごとの辞書にあり、1項目が1形態素。`check.sh` は、名前をすべて無意味な文字列に替えた版でも判定が同じになることを確かめる。

### 記録の次の案（レビュー待ち・未実装）

```
morphism containing: source to lean_text
record plain_source by human: every source must be containing no lean_text
record review by human: every (push using force) must be seen_by human
record one_morpheme by human: every entry must be made_of most 1 morpheme
```

- `is` / `must be` の後に、語のほか、つながり（`morphism`）を直接書く。類の繰り返しを省く。
- 数と打ち消しは、つながりの後、相手の前に置く。
- つながりには両端の類を書く。補完の候補と、類の取り違えの検出に使う。
- 試しで見つけた穴: 「どの送信も（原稿の一種）でなければならない」が通る。理由の記録が置き換えられても、それを理由とする記録に知らせが出ない。

### 記憶を状態系の語として書く（方針）

記憶専用の構文 `record … by … from …` は廃止へ向かう。記憶の種類も、一つ一つの記録も、ふつうの `concept` で書く（`samples/static/node.cscl`）。

```
concept decision is record with saying norm
concept plain_source is decision with by me
```

定義した語は行の先頭に立てる（未実装）。次の行は、上の 2 行目と同じ意味になる。

```
decision plain_source with by me
```

残る課題: 文そのものを相手にする書き方（`saying` の先に `every … must be …` を置く）、置き換えなどの働きを法則として書くこと、「書いてある記録がすべて」という前提の置き方。

### 予約語を辞書の語へ下ろす（方針）

「どの」「ある」「どれも…ない」「ねばならない」は、ほかの語と同じく辞書で Lean に結ぶ（`Reserved.lean` で確認）。構文に残すのは形だけにする。

```
plain: source, contains none lean_text
```

`名前: 類, 種差, 種差` の `:` と `,`、まとまりの `( )`、数字。残る課題は、関係の両端の指し方（`from` `to` `it` `itself` `other`）と、`outside` が裏で番号を振って区別していること。

### Lean 側の辞書の縛り

1 つの語は、Lean の 1 つの語にだけ結ぶ。2 語以上でできた右辺は複合語なので、CSCL で類と種差を書く。今は `code:more_than_one_word` の警告で知らせる。

```
relation more from number to number with at_least from to, no equal from to
```

残る課題: 型の中に隠れた類（`number` と `text` はどちらも `True` で、違いは型だけにある）、Lean の 1 語が裏で別の語の言い換えである場合（`≥` は `≤` の向き違い）、長さや逆順のような計算の語。

### 記号で形を示す書き方（案・`Shape.lean` で動く）

自然言語として読めてしまう書き方は、読む側が語感で補う。記号に役割を 1 つずつ持たせ、形で読ませる。

| 記号 | 役割 |
|---|---|
| `=` | 名前を付ける |
| `{ }` | 種差の並び。すべて成り立つ。順序は意味に影響しない |
| `( )` | 語を当てる相手 |
| `[ ]` | いくつか。`[0]` `[1]` `[1..]` `[..3]` |
| `:` | 左のものは右のものである。左には `[all]` か `[1..]` を必ず書く |

例は `samples/static/shape.cscl`、拒む例は `samples/static/shape_refused.cscl`。文は `saying(must(…))` のように種差の相手に置ける。そこでは言及であり、主張ではない。食い違う言及は `code:disagrees` で知らせる。

問うことは遷移である。前の状態は「まだ答えの無い問い」、後の状態は「証明の付いた答え」。記述する構文から外し、`#shape "…" in "…" ask "push[all] : …"` として呼ぶ。遷移の側の構文ができるまでの仮の置き場所である（`samples/static/shape.ask`）。`YES` は記録から中身の証明が見つかった、`NO` は打ち消しの証明が見つかった、`OPEN` はどちらも見つからなかったことを表す。`OPEN` は「記録からは決まらない」と「証明を見つけられなかった」を区別していない。

（旧）`outside` の定義は `kind n`（種類）と `link n`（つながり）で、`n` は宣言した順の番号、`kind` と `link` は中身を伏せた Lean の定数である。測って見つけた穴のうち、両端の宣言と、種類どうしが別物であることは、Lean の中身に入れた（`kind n x` は「x の種類は n」）。名前だけが違う 2 語が別の語として通る穴は残る。旧定義の要請との対応は `uniqueness.md`。

## 外の圏

Lean の外にあるものは、CSCL とは別の圏である。その対象と射に、圏論の語で名を付ける。

```
human, source = object                  # 対象
seen_by       = morphism(source, human) # 射。関数ではなく、両端の間の関係
```

圏の法則は `Category.lean` で仮定なしに証明した。

| 圏論 | 中身 | CSCL での位置 |
|---|---|---|
| 恒等射・合成・結合 | 圏の定義。関係がこれを満たす | 種差の入れ子 `a { f(b { g(c) }) }` は、射の合成と同じ（`nested`） |
| 恒等と逆の一意 | どちらも 1 つしか無い | 関手や同型を語る土台 |
| 同型 | 反射・対称・推移。関手で保たれる | 同じ対象を 2 語で指すことに当たる。構文からの検出は未実装 |
| 対象の自己同型 | 群をなす | 同上 |
| 米田の補題 | 対象は、入ってくる射で同型を除いて決まる | 対象の意味は、つながりの中の位置で決まる |
| 宣言全体の自己同型 | 宣言を保ったまま名前を動かす写し方 | 動く語は名前でしか区別できないので `code:automorphism` で拒む |

対象どうしの同型と、宣言全体の自己同型は別のもの。射の無い `human, person` は、同型ではないが、入れ替えても宣言は変わらない。
自己同型は、2 語の入れ替え、組ごとの入れ替え、3 語以上を回すものを同じ手順で探す。
定義は略記なので、定義を増やしても区別は増えない。区別を増やすのは、射の両端と、事実や規範の主張だけである。
