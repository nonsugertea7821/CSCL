# 記法の案（レビュー用）

`rebuild/Notation.lean` が実装、`rebuild/Trial.lean` が例（出力も検査する）。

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
