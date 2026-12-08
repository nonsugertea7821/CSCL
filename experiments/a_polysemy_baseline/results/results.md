# 実験A 結果（手順は README.md、事前登録は c65a916）

nltk==3.8.1（3.10 は omw-1.4 を読めず、版を固定した。手順の変更ではなく実行環境の固定）。

## eng.n
- 語 119034、多義語 15446（13.0%）、対 57556
- 語あたりの synset 数: {'1': 103588, '6+': 831, '5': 1697, '2': 10024, '3': 2894}
- 共通の上位語までの段数 d: {'5+': 43872, '4': 5861, '3': 3616, '2': 2321, '1': 1886}
- LCH の深さ: {'1': 33317, '2': 5885, '3': 7264, '4': 4783, '5+': 6307}
- 参考（段数≤3 かつ LCH の深さ≥3）: 12.4%

## eng.v
- 語 11531、多義語 5251（45.5%）、対 51075
- 語あたりの synset 数: {'6+': 649, '1': 6280, '3': 1094, '2': 2536, '5': 972}
- 共通の上位語までの段数 d: {'none': 45261, '3': 1202, '5+': 464, '1': 1710, '2': 1808, '4': 630}
- LCH の深さ: {'none': 45261, '1': 4773, '2': 565, '3': 257, '5+': 79, '4': 140}
- 参考（段数≤3 かつ LCH の深さ≥3）: 0.8%

## jpn.n
- 語 66031、多義語 17453（26.4%）、対 69760
- 語あたりの synset 数: {'2': 10036, '1': 48578, '5': 2592, '6+': 1121, '3': 3704}
- 共通の上位語までの段数 d: {'5+': 43287, '3': 5711, '1': 7896, '2': 5367, '4': 7499}
- LCH の深さ: {'1': 34777, '2': 8007, '4': 7038, '3': 8553, '5+': 11385}
- 参考（段数≤3 かつ LCH の深さ≥3）: 24.8%

## jpn.v
- 語 15346、多義語 7357（47.9%）、対 50814
- 語あたりの synset 数: {'6+': 980, '3': 1641, '5': 1413, '2': 3323, '1': 7989}
- 共通の上位語までの段数 d: {'none': 38679, '2': 3462, '1': 5705, '3': 1630, '5+': 566, '4': 772}
- LCH の深さ: {'none': 38679, '1': 8720, '2': 1537, '3': 1015, '4': 553, '5+': 310}
- 参考（段数≤3 かつ LCH の深さ≥3）: 3.4%

## CSCL の表示語（日本語 WordNet、完全一致）
- 表示語 267、載っている 66（24.7%）、載っていない 201
- 載っている語の synset 数: {'6+': 23, '1': 19, '2': 9, '3': 1, '5': 14}

載っている語:
- 動く（ja_basic.j_go、13意味）
- 置く（ja_basic.j_put、10意味）
- 続ける（ja_basic.j_keep、9意味）
- ではある（ja_basic.j_be、1意味）
- 発語（ja_basic.j_say、2意味）
- ご覧になる（ja_basic.j_see、2意味）
- 向かわせる（ja_basic.j_send、1意味）
- 動物（ja_basic.j_animal、1意味）
- 発明（ja_basic.j_invention、6意味）
- 科学（ja_basic.j_science、3意味）
- 修得（ja_basic.j_learning、1意味）
- 方策（ja_basic.j_step、4意味）
- 白墨（ja_basic.j_chalk、1意味）
- 場所（ja_basic.j_position、10意味）
- 食肉（ja_basic.j_meat、1意味）
- 添（ja_basic.j_addition、2意味）
- 握っていること（ja_basic.j_grip、1意味）
- 点数（ja_basic.j_mark、5意味）
- 引力（ja_basic.j_attraction、8意味）
- 経験（ja_basic.j_experience、2意味）
- 導因（ja_basic.j_cause、1意味）
- 呼称（ja_basic.j_name、1意味）
- 軍用地図（ja_basic.j_map、1意味）
- 行う（ontology.v_perform、14意味）
- 引き起こす（ontology.v_trigger、4意味）
- 質（ontology.quality、7意味）
- 大きさ（ontology.magnitude、7意味）
- 過程（ontology.process、4意味）
- 推論（ontology.inference、6意味）
- 種類（ontology.kind、11意味）
- 同じである（ontology.same、1意味）
- 属する（ontology.is、7意味）
- 何でも（signature.any、1意味）
- 仮説（std.hypothesis、5意味）
- 人工物（std.artifact、1意味）
- 重み（std.weights、5意味）
- モデル（std.model、9意味）
- 動かす（std.v_vary、14意味）
- 実験（std.experiment、4意味）
- 適用範囲（std.scope、1意味）
- 状態（syntax.state、7意味）
- 語（syntax.word、2意味）
- 述べる（syntax.v_refer、10意味）
- 一致する（syntax.v_agree、1意味）
- 文（syntax.sentence、5意味）
- 役割（syntax.role、5意味）
- 自然言語（syntax.natural_language、1意味）
- 言語（syntax.language、2意味）
- 情報（syntax.information_entity、5意味）
- 定義（syntax.definition、1意味）
- 概念（syntax.concept、2意味）
- 測る（syntax.v_measure、4意味）
- 体系（syntax.system、6意味）
- 文章（syntax.passage、4意味）
- 軸（syntax.axis、5意味）
- 値（syntax.value、9意味）
- 説明文（syntax.gloss、1意味）
- 位置（syntax.position、7意味）
- 法則（syntax.laws、5意味）
- 導く（syntax.v_derive、15意味）
- 変数（syntax.variable、2意味）
- 掛かる（syntax.v_govern、17意味）
- 関数（syntax.function、2意味）
- 個体（syntax.individuals、1意味）
- 領域（syntax.domain、13意味）
- 使う（syntax.v_use、6意味）

載っていない語の例（seed=0, 20個）:
- もう一方の端の指定（syntax.with）
- 後ろには置かれない相手（ontology.not_later_target）
- 成り立つ状態の指定（syntax.holds）
- 複数を許す指定（syntax.many）
- 比べた結果（syntax.rel）
- 実行の記録が選び方を与える（runtime.recorded）
- 関係づけるへ述べる（始点）（syntax.refer_from_p）
- 始点に来るもの（ontology.s）
- 終点の位置（syntax.to）
- 書き換えの規則（syntax.rewrite_rule）
- 固定する（std.v_freeze）
- 修飾の中の値の指定（syntax.at）
- 止まった状態（runtime.halted）
- 当てはまるとみなす条件（runtime.progress）
- 前に置かれるもの（ontology.earlier_one）
- 前に置かれる相手（ontology.earlier_target）
- 行う（終点）（ontology.perform_to）
- 後の状態の指定（syntax.post）
- 成り立つことを求める（syntax.v_require）
- 後の状態の作り方（runtime.post_rule）

共通の上位語から遠い対の例 eng.n（語, synset a, synset b, d, LCH深さ）:
- ['imago', 'imago.n.01', 'imago.n.02', 10, 0]
- ['dross', 'impurity.n.01', 'slag.n.01', 5, 1]
- ['wheel', 'steering_wheel.n.01', 'wheel.n.03', 10, 0]
- ['trip', 'trip.n.01', 'trip.n.07', 6, 4]
- ['cheat', 'chess.n.01', 'swindle.n.01', 12, 0]
- ['nose', 'nose.n.02', 'nose.n.05', 8, 0]
- ['earth', 'earth.n.01', 'earth.n.04', 6, 2]
- ['flat', 'flat.n.05', 'flat.n.06', 6, 4]

共通の上位語から遠い対の例 jpn.n（語, synset a, synset b, d, LCH深さ）:
- ['額縁', 'picture_frame.n.01', 'proscenium.n.01', 5, 4]
- ['牆壁', 'barrier.n.03', 'rampart.n.01', 5, 3]
- ['しなやかさ', 'elasticity.n.01', 'pliability.n.02', 4, 2]
- ['欲情', 'possessiveness.n.01', 'prurience.n.01', 6, 2]
- ['合流', 'union.n.04', 'union.n.07', 6, 1]
- ['禍害', 'calamity.n.01', 'catastrophe.n.02', 7, 1]
- ['係り', 'connection.n.02', 'relation.n.01', 4, 1]
- ['変形', 'deformity.n.01', 'version.n.02', 9, 1]

共通の上位語から遠い対の例 jpn.v（語, synset a, synset b, d, LCH深さ）:
- ['強める', 'enhance.v.02', 'inspire.v.01', None, None]
- ['備える', 'bear.v.01', 'own.v.01', None, None]
- ['演奏+する', 'play.v.03', 'play.v.13', None, None]
- ['仕だす', 'originate.v.02', 'set_about.v.01', None, None]
- ['終える', 'carry_through.v.01', 'eat_up.v.01', None, None]
- ['挿す', 'insert.v.02', 'tuck.v.01', None, None]
- ['聚合+する', 'gather.v.01', 'meet.v.07', None, None]
- ['おちゃらかす', 'pull_the_leg_of.v.01', 'tease.v.08', 6, 1]
