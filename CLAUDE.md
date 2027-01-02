# CSCL

- カノン（目的と規範）: `domain/backend/requirement/canon/canon.cscl`。記録: `memory/log.cscl` と `memory/proposals/*/log.cscl`。どれも CSCL で書く。書き方は `README.md`。
- セッション開始のフックが、カノンと、まだ果たされていない目標（`open_aim`）を出す。フックが働いていないときは、`domain/backend/requirement/canon/canon.cscl` を読み、`sh cscl/run.sh memory` を実行する。
- 人の発言を受けたら、その理解を `interpretation` で、作業をしたら、その内容を `report` で、自分の PR のディレクトリ（`memory/proposals/番号_ブランチ名/`）の `log.cscl` に足す。`memory/log.cscl` には足さない。新しい語は、同じディレクトリの `words.en.cscl` と `words.ja.cscl` に書く。書くには `sh cscl/run.sh note 種類 名前 根拠 "英語の文"` を使う。目標を果たした報告には `meeting(目標)` を付ける。`note` は、足す場所を自分で選ぶ。新しい `object`・`morphism` の行は末尾でなく `log.cscl` の冒頭（宣言の並びの最後）に入れる。終わりのフックが確かめる。
- 作業の順番・設計の決定・分かった問題は、自然言語のメモにせず、初めから CSCL で書く。順番は `domain/backend/requirement/feature/feature.cscl` に置く。未達の目標がそこ（`…_feature`）に無いと、検査がエラーにする。設計の細かい条件は、その目標と同じ領域に `must` で、名前を目標の名前で始めて置く（`outcome_told` なら `outcome_…`）。達成したかどうかは検査が決める: 事実がすべて合ったのに `must` が残っていても、`must` が残ったまま達成と書いても、エラーになる。
- ターンの終わりに、フックがカノンとそのターンの変更だけを `canon-reviewer`（Haiku）に渡させ、カノンに反する行を指摘させる。`not_reviewed` が出たら `canon-reviewer` を動かす（渡す文はフックが差し替えるので、変更の説明を書いても届かない。この種類のエージェントが無いと言われたら、`general-purpose` に `canon-reviewer` とだけ書いて渡す）。変更が関係を入力か結果と宣言したときは、もう 1 つ問いが出る（`to_ask` が 1 つ増える）。宣言を伏せて、その関係だけを見せ、出来事の前に決まるか、出来事が生むかを答えさせる。宣言との比較は道具がする。`breaks_the_canon` が出たら変更を直す。指摘は「理由」と「疑った場所」に分けて扱う: 理由が誤っていても、その場所がなぜ疑われたかを 1 度調べる。直さないものは、`sh .claude/hooks/cscl.sh doubt 場所の番号 "根拠"` に、その場所で規範が守られていると言える根拠（法則・定義・試した結果）を書き、もう一度 `canon-reviewer` を動かす。理由への反論だけの根拠は通らない（`ground_shows:reason`）。根拠が通ったものは、規範の名前・ファイル名・根拠を利用者への返事にも書く。疑いは、フックが採らなかったもの（規範に無い名前、足していない行）も含めて `memory/doubts.jsonl` に残り、同じ場所が 2 回、同じ種類が 3 回になると、採らなかったものも調べる対象になる。このファイルはフックが書く。手で直さない。残った指摘は、フックが利用者の画面にも直接出す。
- バックエンドの領域に法則を足したら `sh cscl/run.sh examples new` で例を書き出す（例は `cscl/cases/input/unit/examples.txt`、満たすか破れるかは `cscl/cases/expectation/exact/unit/examples.txt` の同じ行）。法則ごとに、満たす例 1 つと、条件を 1 つずつ破る例がある。法則を変えると古い例との食い違いがエラーになる。弱めていないことを確かめてから、その法則の行だけを両方から消して書き出し直す。
- 発言の原文は、リポジトリに入れない（公開されているため）。
- push の前に `sh .claude/hooks/cscl.sh check` を通す。main への push・マージ・強制 push は、人がする。
- コミットの 1 行目は、コマンドの出力と同じ形の英語にする: `[BREAKING|EXTENDING|KEEPING] of:対象 / key:value / key:[a, b]`。保証が減る変更と、通っていたものが断られる変更は `BREAKING`。記憶は、それを生んだ変更と同じコミットに入れる。push のときにフックが形を確かめる。ライブラリと配置の規範については、種類が実際の変更より弱くないかも確かめる（`sh cscl/run.sh compare origin/main library`）。
- 道具は Lean（`cscl/backend/Text/Exchange/Order/`）か Rust で書く。シェルは入口（`cscl/run.sh`・`cscl/run.cmd`）だけにする。原稿に Lean を直接書かない。
- 計算量は、今ある例での値ではなく、入力の大きさに対する増え方（比例係数）で測って判断する（カノンの `scaled`）。大きさを何段階か変えて測り、効果が今は小さいことだけを理由に見送らない。
- 検査（`check`）は、バックエンドが読む部分を変えたときは 15〜20 分（8 割は書き出しの 45 回）、それ以外は変えた領域とそれに依存する領域だけをやり直すので、20 秒から数分かかる。結果は、答えを決めるもの全部（本体・辞書・領域の中身・質問）のハッシュをキーとするキャッシュ（`.cache/kept`）に残る。最初からやり直すときは、このディレクトリを消す。裏で動かし、その間はリポジトリのファイルを変えない。
