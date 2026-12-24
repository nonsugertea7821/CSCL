# 法則の写しを 1 つにまとめる

`rebuild/laws_survey.md` が挙げた写しの組を、1 つの型につき 1 つの法則にまとめた。中身は `rebuild/Schema.lean`。

## 結論

- 359 個の法則は、型 44 個（35 の表、177 行）と、固有の形をした 85 個、合わせて 129 個になる。
- 前提と頭の数の合計は、1410 から 627 に減る。動詞や位置を 1 つ増やす費用は、表の 1 行になる。
- まとめた法則が元の法則と同じことを言うことを、すべての事実の集合について証明した。公理は Lean の標準の 3 つだけ。
- `Law.lean` の言語に加えた組み込みは 0 個。

## 言語

| 欲しいもの | 書き方 | 組み込みの追加 |
|---|---|---|
| 動詞・位置を変数にする | `r(a, b)` を `said(r, a, b)` と読む。引数の数は `Law.lean` でもともと自由 | 0 |
| 型に入る動詞の指定 | 表。例: `slot(k)`、`sub(R, S)`。表は法則と一緒に渡す有限の行 | 0 |
| 閉包 | `sub(R, Q)` と `comp(R, Q, Q)` の 2 行。推移は `comp(R, R, R)` の 1 行 | 0 |
| n 個以上の異なるもの | `atLeast n`。`Law.lean` にもとからある。≠ だけで書くと、≠ の数が n の 2 乗で増える | 0（既存を使う） |
| 偽（前提 ⇒ 偽） | 頭を `"" ≠ ""` と書く | 0（書き方だけ） |

- 条件は 1 つ加わる。動詞の変数は、必ず表が値を決める（`verbsBound`、計算で判定する）。これで否定を読む順序が、動詞ごとに定まる。
- 評価は、表の行で変数を埋めて `Law.lean` の法則に戻し、その評価器で行う。必ず止まり、結果はまとめた法則のただ 1 つの意味と一致する。

## 証明したこと

E は任意の事実の集合、「元」は YAML の法則、「まとめ」は `merged` と `rest`。

- `world_iff`: まとめの安定した意味（否定と個数を結果そのもので読む最小不動点）は、ちょうど 1 つある。
- `world_eval`: 評価器の結果はその意味と一致する。
- `same_relations`・`same_eval`: `Ordered E` のとき、数え上げの内部の関係（`n_c_*`・`n_r_lt`）を除くすべての文が、元とまとめで同時に成り立つ。
- `same_requirements`・`same_violations`: 加えて E に `n_r_ok` の文が 0 個のとき、まとめた要求が満たされることと、その写しすべてが満たされることが同じ。
- `all_requirements`: 元の要求 79 個は、どれもまとめた要求の写し。

`Ordered E` は次の 3 つ。

1. `n_succ` をたどって自分に戻ることが 0 回。
2. `refer` の先のどの異なる 2 つも、`n_succ` をたどって前後が決まる。
3. `n_c_*`・`n_r_lt`・`n_r_reach` の文が入力に 0 個。

1 と 2 は、`n_succ` が「重なりを除いた並びの隣どうし」で、並びが `refer` の先をすべて含めば成り立つ（`ordered_of_list`）。`tc_o.rs` は、この並びを作っている。

## 組ごとの結果

| 写しの組 | 前 → 後 | 結果 |
|---|---|---|
| 数え上げ n_f_*・n_r_c*・n_r_limit・n_lt_* | 72 → 2 | 証明済み（`Ordered` のもとで） |
| x_base_*・mem_rel_*・mem_reach_direct | 15 → 1（`stated`） | 証明済み |
| 包含、閉包の「直接」の段 | 30 → 1（`sub`） | 証明済み |
| 推移、閉包の「続き」の段、合成 | 25 → 1（`compose`） | 証明済み |
| mem_diff_* | 12 → 1（`open_differ`、頭が 2 つ） | 証明済み |
| 逆向き（overlap, differ, mod_differ, pair, def_back） | 5 → 1 | 証明済み |
| 片側だけの性質（verb, qualified, with, ternary, closed ほか） | 12 → 2 | 証明済み |
| mod_lacks_*、vpart_* | 12 → 2 | 証明済み |
| role_*（8）、placed_by_mod_*（6） | 14 → 4 | 証明済み |
| inherit_*、kind_up_by_form_*、defined_by_fact_*、closed_under（3 つずつ） | 12 → 4 | 証明済み |
| verb_ref_with_verb_*、mod_fits_*、mod_with_fits_*、narrow_* | 8 → 4 | 証明済み |
| 一意（4）、逆の一意（3）、反対称（3）、非対称（2） | 12 → 4 | 証明済み |
| 要求の包含（must_sub, must_sub1, end_exists） | 8 → 3 | 証明済み |
| kpart_*・kdep_*（mod と fact）、above_by_fact | 13 → 4 | 証明済み |
| *_exempt_*、mem_closed_by_*、int_obs と ok_obs、反射、mod_part と mod_whole、残りの小さな組 | 23 → 10 | 証明済み |
| deny_*（6） | 6 → 6 | まとめずに残した。上下を 1 つにするには逆向きの関係を足す必要があり、減る数は 3 |
| そのほかの固有の法則 | 79 → 79 | 関係の名と定数を番号に置き、前提の順も入れ替えて比べ、同じ形の組は 0 個（前提 6 個以下どうしの試験） |
| self_same_exists | 1 → 0 | 下で述べる理由で外した |

- `mem_exempt_record_self` と `_below` は 2 つに残した。1 つにすると `r_below` を読むことになり、`r_below` は `is` もたどるので、導く範囲が広がる。
- 試験: `ExecCheck.lean` の実行の語についての 705 個の事実でも、元とまとめが導く 4635 個の文が一致し、違反はどちらも 109 個（評価して比べた）。

## 残っていた 2 つの点

- `n_r_ok`: 偽の形で置き換えられる（`denial_met`）。同じ仲間は 6 個: n_nothing_never、deny_below_same、deny_above_same、deny_below_all、deny_above_all、mod_new_no_with。mod_new_no_with は、前提と、その前提の否定を同時に求めているので、「前提が成り立つことは 0 回」と同じ。
- `self_same_exists`: 余分なので外せる。Rust の評価器は、変数の値が決まる前の `x = x` を捨てるので、発火は 0 回。書いた通りに読むと、すべての名前が在ることになり（`self_same_all`）、`exists` を読む法則の意味が壊れる。

気づいたこと: `r_isverb` は `r_two_ends` と同じ定義。`same`・`r_shallow`・`r_t_role`・`r_isverb`・`x_r_halted`・`ok_r_ext`・`ok_r_syn` は、導くだけで、読む法則が 0 個。

## 決めてほしいこと

1. YAML の法則を、表と型の形に書き直すか。書き直すなら、表の行は「この動詞は推移的」のような動詞の性質として、動詞の側に置くのを勧める。
2. `atLeast` を YAML でも使い、`n_succ` と数え上げの 72 個を消すか。
3. 「前提 ⇒ 偽」の書き方を YAML に入れ、`n_r_ok` を消すか。
4. `self_same_exists` と、読む所が 0 の関係を消すか。

## 確かめ方

```
cd rebuild; D=$(mktemp -d)
lean -o $D/Law.olean Law.lean
LEAN_PATH=$D lean -o $D/Laws.olean Laws.lean
LEAN_PATH=$D lean Schema.lean   # 約 45 秒
```
