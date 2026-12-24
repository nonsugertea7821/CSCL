# 記法の案（レビュー用）

`rebuild/Notation.lean` が実装、`rebuild/Examples.lean` が実例、`rebuild/Trial.lean` が数を題材にした追加の例。

## 文法（EBNF）

```
statement = given | concept | relation | change ;
given     = "given" name { text } [ "turned" text text ] [ ":" lean_type ] ":=" lean_term ;
concept   = "concept" name [ text ] "is" name [ "with" diff { "," diff } ] ;
diff      = [ count ] name target | [ count ] target name "it" | [ "no" ] name "itself" ;
count     = "no" | "least" number | "most" number ;
target    = name | "(" name "with" diff { "," diff } ")" ;
relation  = "relation" name "from" name "to" name "with" line { "," line } ;
change    = "change" name "from" name "to" name "pre" line { "," line } "post" line { "," line } ;
line      = [ "no" ] name end { end } ;
end       = "from" | "to" | "other" ;
text      = 二重引用符で囲んだ日本語 ;
```

## 意味

| 記法 | Lean での中身 |
|---|---|
| `given n := t` | `t` そのもの。使えるのは Lean の核にあるものだけ |
| `is g` | `g x ∧ …` |
| `r t` | `∃ y, r x y ∧ t y` |
| `t r it` | `∃ y, r y x ∧ t y` |
| `r itself` | `r x x` |
| `no r t` | `¬ ∃ y, r x y ∧ t y` |
| `least 2 r t` | 異なる 2 つの `y` がある |
| `most 1 r t` | 2 つあれば等しい |
| `relation` の `from`、`to`、`other` | 1 つ目の項、2 つ目の項、間にある 1 つのもの |
| `change` の `pre`、`post` | 前の状態で成り立つこと、後の状態で成り立つこと |

## 実例

題材は文字の並び。すべて `rebuild/Examples.lean` で動かし、出力も検査している。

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
given present : (List Char → Prop) → List Char → Prop := fun state s => state s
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

### 遷移の側の概念 `change`

```
change design from string to string pre present from, no present to post present to
```

前の状態に `from` があり `to` が無い。後の状態に `to` がある。`s` が前の状態、`t` が後の状態。

```
design = fun s t a b => (((string a ∧ string b) ∧ present s a) ∧ ¬ present s b) ∧ present t b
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
| `v_design: {…, pre: [{is: exists, from: to, neg: true}], post: [{is: exists, from: to}]}` | `change design from … to … pre no present to post present to` |

## 拒むもの

| code | 理由 |
|---|---|
| `same_content` | 既にある語と中身が同じ |
| `turned_content` | 既にある関係の両端を入れ替えたもの |
| `not_given`、`given_uses_words` | Lean の核にも語にも無い。`given` に語が混ざる |
| `uses_too_many`、`reaches_too_many` | 直に使う語が 8 個以上、たどって着く語が 60 個以上 |
| `text_made_of_other_texts` | 日本語の語が、他の語をつないだものになる |
| `readings` | 作った文の読みが 1 通りにならない |

## 限界

- `relation` と `change` には、まだ日本語の文が無い。
- `change` は、書かなかったことが変わらないとは言わない。
- 辞書に後から語を足したとき、前に作った文の読みを調べ直す処理が無い。
- `given` の中の数や型の意味は、Lean の側に任せる。
