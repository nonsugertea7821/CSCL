"""記憶ドメインの検査（cscl.yaml の checkers から呼ばれる）。
  1. 事実の端点（from・to）が、個体かノードとして解決できる（型検査器は、解決できない端点の事実を、法則の世界から黙って落とす）。
  2. 記録（種類が m_ で始まる個体）の表示語が、領域の中で一意（キーとして引くため）。
  3. 記録が本文（val.text）を持つ。
"""
import collections
import sys

import yaml

import type_checker as TC


def check(T, O, Dm):
    if "memory" in Dm:
        name, X = Dm["memory"]
    else:   # library の層として読まれているとき（法則が働く置き方）は、ファイルを直接読む
        name = "cscl/library/memory/memory.yaml"
        X = yaml.safe_load(open(TC.SPEC / name, encoding="utf-8"))
    inds, facts = X.get("individuals") or {}, X.get("facts") or []
    for j, f in enumerate(facts):
        if not isinstance(f, dict):
            continue
        for end in ("from", "to"):
            e = f.get(end)
            if isinstance(e, str) and e not in T.I and e not in T.N and not T.resolve(e, "memory"):
                TC.err(f"{name} facts[{j}]: {end} の {e} が、個体にもノードにも解決できない（事実が法則の世界から落ちる）")
    # 4. 報告（m_report）が写したカノンの本文は、今のカノンの本文と等しい。等しくなければ、報告のあとカノンが変わっている。
    #    報告のないカノンは、未報告として数える（最初の報告は、人を呼ぶ時に作る）。
    kind = lambda x: str(x.get("is", "")).split(".")[-1]
    reported = {}
    for j, f in enumerate(facts):
        if isinstance(f, dict) and str(f.get("is", "")).split(".")[-1] == "v_refer":
            a, c = f.get("from"), f.get("to")
            if a in inds and kind(inds[a]) == "m_report" and c in inds and kind(inds[c]) in ("m_canon", "m_index"):
                reported[c] = reported.get(c, []) + [a]
                if (inds[a].get("val") or {}).get("text") != (inds[c].get("val") or {}).get("text"):
                    TC.err(f"{name}: 報告 {a} が写した本文が、カノン {c} の今の本文と違う（報告のあとカノンが変わった。人へ報告し、新しい報告を作る）")
    canon = [i for i, x in inds.items() if kind(x) in ("m_canon", "m_index")]
    shown = collections.defaultdict(list)
    for iid, x in inds.items():
        if str(x.get("is", "")).split(".")[-1].startswith("m_"):
            shown[x.get("display")].append(iid)
            text = (x.get("val") or {}).get("text")
            if not isinstance(text, str) or not text.strip():
                TC.err(f"{name} {iid}: 記録は本文（val.text）を持つ")
    for disp, ids in shown.items():
        if len(ids) > 1:
            TC.err(f"{name}: 記録の表示語 {disp} が重複している（{', '.join(ids)}）")
    return {"記録": sum(len(v) for v in shown.values()), "カノン": len(canon), "未報告のカノン": len([c for c in canon if c not in reported])}
