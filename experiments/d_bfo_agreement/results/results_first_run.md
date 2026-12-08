# 実験D 結果（自動生成。解釈は含まない）

BFO の公理 344 件を読み、314 件は型に当たらなかった。

BFO の関係名に about・refer・denot・represent を含むもの: なし

## CSCL `same`
CSCL の法則の形: reflexive_iff_exists（self_same_exists/導く）

## CSCL `above`
CSCL の法則の形: asymmetric（above_asymmetric/要求）, transitive（above_transitive/要求）
- BFO `instance-of`: 引数の個数 {3: 548}、公理 212 件に出る。性質: 取り出せた性質なし

## CSCL `exists`
CSCL の法則の形: reflexive_iff_exists（exists_self_same/導く）
- BFO `exists-at`: 引数の個数 {2: 127}、公理 77 件に出る。性質: 取り出せた性質なし

## CSCL `refer`
CSCL の法則の形: 基礎の関係だけの法則に出る性質なし

## CSCL `depend`
CSCL の法則の形: existence_propagation（depend_end_exists/要求）
- BFO `specifically-depends-on`: 引数の個数 {2: 16}、公理 11 件に出る。性質: inverse[1]
- BFO `generically-depends-on`: 引数の個数 {3: 8}、公理 7 件に出る。性質: inverse[1]

## CSCL `part`
CSCL の法則の形: transitive（part_transitive/導く）, antisymmetric（part_antisymmetric/要求）
- BFO `continuant-part-of`: 引数の個数 {3: 59}、公理 34 件に出る。性質: inverse[1], reflexive[1]
- BFO `occurrent-part-of`: 引数の個数 {2: 42}、公理 26 件に出る。性質: inverse[1], reflexive[1], transitive[1]

## CSCL `after`
CSCL の法則の形: transitive（after_transitive/導く）, asymmetric（after_asymmetric/要求）
- BFO `precedes`: 引数の個数 {2: 50}、公理 22 件に出る。性質: inverse[1], asymmetric[1], transitive[1]

## CSCL `involve`
CSCL の法則の形: existence_propagation（involve_end_exists/要求）
- BFO `participates-in`: 引数の個数 {3: 19}、公理 11 件に出る。性質: inverse[1]
- BFO `has-participant`: 引数の個数 {3: 4}、公理 3 件に出る。性質: 取り出せた性質なし
