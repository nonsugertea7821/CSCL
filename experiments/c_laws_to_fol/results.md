# 実験C 結果

## 方法
`translate.py` を1回走らせた。法則 213 件のうち、使う関係がすべて基礎の関係（same・above・exists・refer・depend・part・after・involve）の法則は 10 件、
それ以外の関係（`mod`・`of`・`r_ancestor`・`r_parent` など、体系自身の構造を述べる関係）を含む法則は 203 件。

## 基礎の関係だけの法則 10 件（変換結果）
```
[ontology] exists_self_same（在るものは自分と同じである）
    exists(var1)  →  導く: same(var1,var1)
[ontology] self_same_exists（自分と同じであるものは在る）
    same(var1,var1)  →  導く: exists(var1)
[ontology] part_transitive（部分であることは推移的）
    part(var1,var3) ∧ part(var3,var2)  →  導く: part(var1,var2)
[ontology] after_transitive（後ろにあることは推移的）
    after(var1,var3) ∧ after(var3,var2)  →  導く: after(var1,var2)
[ontology] part_antisymmetric（部分であることは反対称的）
    part(var1,var2) ∧ part(var2,var1)  →  要求: same(var1,var2)
[ontology] after_asymmetric（後ろにあることは非対称的）
    after(var1,var2)  →  要求: ¬after(var2,var1)
[ontology] depend_end_exists（依存する始点が在れば終点も在る）
    exists(var1) ∧ depend(var1,var2)  →  要求: exists(var2)
[ontology] involve_end_exists（関わられる始点が在れば終点も在る）
    exists(var1) ∧ involve(var1,var2)  →  要求: exists(var2)
[syntax] above_asymmetric（上位の逆は上位でない）
    above(var1,var2)  →  要求: ¬above(var2,var1)
[syntax] above_transitive（上位の上位は上位である）
    above(var1,var2) ∧ above(var2,var3)  →  要求: above(var1,var3)
```

## 会話で示した表との突合せ
| 関係 | 表で述べたこと | 法則の変換結果 | 一致 |
|---|---|---|---|
| above | 強い半順序（推移的・非対称的） | 非対称（要求）、推移的（**要求**） | 一致。ただし推移性は「導く」でなく「要求」 |
| after | 強い半順序（推移的・非対称的） | 推移的（導く）、非対称（要求） | 一致 |
| part | 強い半順序で、反対称的 | 推移的（導く）、反対称的（要求） | **表の書き方が誤り。** 反対称的で推移的なのは、反射的な半順序の公理で、強い半順序（非対称的）ではない。反射性の法則は無い |
| exists | 存在述語（自由論理） | `exists(x) → same(x,x)` と `same(x,x) → exists(x)`（同値） | 一致。自由論理での存在の定義（x が在る、は x = x）と同じ形 |
| same | 等号。どの述語でも置き換えられる | 反射的であることは存在と同値。対称性・推移性・置き換えの法則は、基礎の関係だけの法則には無い | **表の書き方が強すぎる**（19件の識別子の一意性などの法則は、`mod` などを含み、別の群） |
| depend | `depend(x,y) → ∀t.(E(x,t) → E(y,t))`（時点つき） | `exists(x) ∧ depend(x,y) → exists(y)`。時点なし | **表の書き方が、法則にない時点を足している** |
| involve | `E(e) → E(c)` | `exists(x) ∧ involve(x,y) → exists(y)` | 一致。**depend と式の形が同じ（関係の名前以外）** |
| refer | 文の引用と真偽述語が要る | 基礎の関係だけの法則は0件 | 法則による根拠なし（`layered` など、他の関係を含む法則にしか出ない） |

## 読めること
- 基礎の関係だけで書かれた法則は、213 件中 10 件で、残りの 203 件は体系自身の構造（概念の式・上位の鎖・限定など）についての法則。
- `depend` と `involve` の法則は、関係の名前以外が同じ。この群の法則だけでは、2つは区別されない（区別は、始点・終点の種類（持続体・生起体）の宣言による）。
- 推移性の扱いが関係ごとに違う: `part`・`after` は「導く」（閉包を自動で作る）、`above` は「要求」（事実がすでに推移的であることを求める）。
- `same` の基礎の関係だけの法則は、`exists` との同値だけ。

## 限界
- 変換は、前提の連言と結論を全称量化した含意として読む規則で、`v_derive`（導く）と `v_require`（要求）の違いは、式では区別せず、ラベルで残した。
- 他の 203 件は、基礎の関係と、体系自身の構造を述べる関係を混ぜて使っていて、述語論理の式には変換したが、基礎の関係の表との突合せには使っていない。
- 事前登録はなく、探索的に行った。
