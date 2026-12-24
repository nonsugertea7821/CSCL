# 旧定義の要請と、新しい構文の対応

旧定義の求める法則のうち、一意性に関わるものを、新しい状態系の構文で実際に試した結果。

| 旧定義の要請 | 中身 | 新しい側 | 状態 |
|---|---|---|---|
| `one_structure` | 名前を外して同じなら 1 つ | `code:same_content` で拒む。種差の順、入れ子、`[1..]` の省略が違っても同じと見る | 組んだ語は対応、外の語は `code:automorphism` で対応 |
| `one_mod` `one_form` | 同じ種差を重ねて書かない | 重ねても 1 つ書いた語と同じ中身と見る | 対応 |
| `int_no_synonym` | 同じものを 2 語で指さない | `same_content` | 組んだ語は対応、外の語は `code:automorphism` で対応 |
| `ok_syn`（観測で同じ） | 書き方が違っても見分けが付かなければ同じ | 類の根・つながり・述べる文が同じ語どうしで、同値の証明を探す。見つかれば `code:same_by_proof` で拒む。探して見つからない同値は残る | 対応（証明が見つかる範囲） |
| `int_no_polysemy` | 1 語が 2 つを指さない | 同じ名前の再定義を拒む。読みが 2 通りの文を拒む | 対応 |
| `int_total` `int_total_ind` | どの概念にも語がある | 辞書に項目の無い外の語を、宣言の所で `code:no_text` で拒む | 対応 |
| `int_word_text` `one_spelling` | 1 つの表記は 1 つの語 | `code:same_text` `code:entry_twice` で拒む | 対応 |
| `mod_fits_from` `mod_fits_to` | 種差の相手が種類に合う | `code:wrong_kind` `code:different_kinds`。両端は Lean の中身にも入る | 対応 |
| `deny_below_*` `deny_above_*` | 上位の打ち消しに背く下位を拒む | 何にも当てはまらない語を `code:never_holds` で、類に何も足さない語を `code:says_nothing` で拒む | 対応 |
| `acyclic` | 定義が自分に戻らない | 後の語を使えないので起きない | 含まれる |
| `one_name` `parents_unordered` `monotone` | 複数の類・種差の名付けの整合 | 類は 1 つ、種差に名前が無いので起きない | 含まれる |
| `narrow_from` `narrow_to` | 下位のつながりは両端を狭める | 射の両端は宣言で決まり、下位の射という書き方が無いので起きない | 含まれる |
| `n_*`（規範） | 理解に要る範囲を広げない | 語ごとに、一度に知る語は 7、辿って知る語は 59 までに限る。述べる文の中も数える | 対応 |
| `mem_decision_reaches_root` | 決定は根拠に届く | 規範 `decision { because(record) }` を書き、記録に照合する。語は前の語しか使えないので、辿れば根拠で終わる | 対応 |
| `x_function` | 同じ前からは同じ後 | 遷移は関数なので起きない | 含まれる |
