# 実験V 結果: 閉世界の形を言語で書く構文（issue #27）

## 調べたこと
現在の文法に、完備化・モデル選択・関係ごとの閉鎖を書く形を足したとき、3つの検査（type_checker、test_worlds、sig_class 設定の type_checker）が通るか。通らないとき、何が理由か。法則が否定を使う関係の数。判定はしない。

## 世界の作り方・資料
現在のリポジトリ（main）の複製に、syntax.yaml と runtime.yaml の事実を書き換える変更を当てた。変形は、案 A・B・C（事前登録）と、結果を見たあとに足した A2・C2（A、C が one_name・式がない で落ちたため。元の A、C の行は残す）。「文法だけ」は syntax.yaml・runtime.yaml のみ、「コードも」は type_checker.py の KEYWORDS と runtime.py の WORLDS に語を足す変更を加える。

## 規模
法則の規則 213 本のうち、否定を assume に含むものが 54 本。否定される関係は 25 種類（neg 22 本、same 6、r_end_new_kind 5、その他 22 種類は各 1〜2 本）。

## 語ごとの答え
0 = 通る、1 = 失敗。3検査は type_checker / test_worlds / sig_class。

| 変形 | 文法だけ | コードも（足した行数） |
|---|---|---|
| base（現状） | 0/0/0 | — |
| A（world に completion_world、perfect_world を足す） | 1/0/1 | 1/0/1（2 行） |
| B（動詞 v_close を足し、runtime が neg を閉じる） | 1/0/1 | **0/0/0（1 行）** |
| C（model_kind と動詞 v_select を足す） | 1/0/1 | 1/0/1（1 行） |
| A2（A の世界の語に val の軸を足して区別） | 1/0/1 | 1/0/1（2 行） |
| C2（C の語に val: {model: …} を足す） | 1/0/1 | 1/0/1（1 行） |

失敗の理由（type_checker の出力から）:
- A: 3つの世界の語（closed_world、completion_world、perfect_world）が同じ式（extends world、val {truth: false}）を持つので、法則 one_name（同じ式を持つ組は別名なので置かない）に反する。
- A2: val の軸 scope・model が定義されていない（「軸 scope が未定義」）。法則 single（1 ノードが足せる限定は 1 つだけ）にも反する（truth と scope の 2 つを足したため）。
- B: 文法だけでは、grammar.use_word（検査器が名前で読む語）と文法の語が違う、の 1 件のみ。検査器の KEYWORDS に v_close を足すと通る。
- C: perfect_model、stable_model に式がない（区別する mod・val がない）。C2: val の軸 model が未定義。さらに model_kind が world と同じ式を持つ（one_name）。

## 読めること
- test_worlds は全変形で通る（実行器は、領域 runtime が選ぶ世界が WORLDS にあれば動く。runtime.yaml は closed_world を選んだまま）。
- B だけが、足した語を検査器の名前表に 1 行加えるだけで 3 検査すべてを通った。ただし、B の v_close の事実は、検査器・実行器が読んでいない（presume と違い、意味を持たない）。通ったのは、書ける、ということだけである。
- A・C 系は、新しい語を区別する式（mod か val の軸）が、現在の文法では足りない。val の軸を足すには、軸の定義が要る（A2、C2 の失敗）。軸の定義の足し方は、まだ試していない。
- 法則 world_rule は「否定を使う規則の領域は closed_world を presume する」。B の関係ごとの閉鎖を採ると、この法則は、否定される関係ごとに v_close を求める形に変わる（25 種類）。この変更は試していない。

## 限界
- 案 B が通ったのは、v_close に意味がないため。検査器が v_close を読んで関係ごとの閉鎖を実際に検査する変更は、作っていない。
- 完備化・完全モデルの意味（P6 の完全モデル、安定モデルの特徴づけ）と、構文の対応は、この実験では扱っていない。
- A2、C2 は、軸の定義を足す変形を試していない。落ちた理由が軸の未定義だけかは、判定できなかった。
- 3つの案の良し悪しは判定していない。

## 記録の場所
ブランチ exp/v-closed-world-syntax、experiments/v_closed_world_syntax/（README、run.py、results/summary.json、results/summary_A2_C2.json、results/proposals.md）。
