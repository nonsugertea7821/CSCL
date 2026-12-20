"""記憶ドメインの検査（cscl.yaml の checkers から呼ばれる）。
  1. 事実の端点（from・to）が、個体かノードとして解決できる（型検査器は、解決できない端点の事実を、法則の世界から黙って落とす）。
  2. 記録（種類が m_ で始まる個体）は、自然言語（表示語 display、本文 val.text）を持たない。記録は、解釈の結果として、概念と他の記録を識別子で参照する。
  3. 記録は、参照先（v_refer の終点。畳み込み v_fold も参照）を 1 つ以上持つ。
"""
import collections
import hashlib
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
    # 5. 記録の val は、軸（axes）の値。軸が未定義、値が軸の型（数・文字列・列挙）に合わなければ誤り（m_report の sig は、カノンの版の要約で、軸でない）。
    for iid, x in inds.items():
        if str(x.get("is", "")).split(".")[-1].startswith("m_") and isinstance(x.get("val"), dict):
            for axis, v in x["val"].items():
                if axis != "sig":
                    T.check_value(axis, v, f"{name} {iid}.val")
    # 4. 報告（m_report）が写したカノンの版（val.sig）は、今のカノンの版と等しい。等しくなければ、報告のあとカノンが変わっている（人へ報告し直す）。
    #    カノンの版 = 参照先の識別子（整列したもの）の短い要約。報告のないカノンは、未報告として数える（最初の報告は、人を呼ぶ時に作る）。
    kind = lambda x: str(x.get("is", "")).split(".")[-1]
    refs = collections.defaultdict(list)
    for f in facts:
        if isinstance(f, dict) and str(f.get("is", "")).split(".")[-1] in ("v_refer", "v_fold"):   # v_fold は v_refer の一種（畳み込み）
            refs[f.get("from")].append(f.get("to"))
    sig = lambda c: hashlib.sha256("|".join(sorted(str(t) for t in refs[c])).encode()).hexdigest()[:12]
    reported = {}
    for j, f in enumerate(facts):
        if isinstance(f, dict) and str(f.get("is", "")).split(".")[-1] == "v_refer":
            a, c = f.get("from"), f.get("to")
            if a in inds and kind(inds[a]) == "m_report" and c in inds and kind(inds[c]) in ("m_canon", "m_index"):
                reported[c] = reported.get(c, []) + [a]
                if (inds[a].get("val") or {}).get("sig") != sig(c):
                    TC.err(f"{name}: 報告 {a} が写したカノンの版が、カノン {c} の今の版 {sig(c)} と違う（報告のあとカノンが変わった。人へ報告し直す）")
    canon = [i for i, x in inds.items() if kind(x) in ("m_canon", "m_index")]
    n_rec = 0
    for iid, x in inds.items():
        if kind(x).startswith("m_"):
            n_rec += 1
            if "display" in x or "text" in (x.get("val") or {}):
                TC.err(f"{name} {iid}: 記録は自然言語（display・val.text）を持たない。概念の識別子で参照する")
            if kind(x) != "m_report" and not refs[iid]:
                TC.err(f"{name} {iid}: 記録は、参照先（v_refer の終点）を 1 つ以上持つ")
    return {"記録": n_rec, "カノン": len(canon), "未報告のカノン": len([c for c in canon if c not in reported])}
