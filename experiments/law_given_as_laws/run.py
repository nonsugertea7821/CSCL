"""#228 law_given 5 本を案 A・B・C の書き方で法則として書く実験。手順は README。
使い方: python3 experiments/law_given_as_laws/run.py same_census
  same_census: 手順 1 の準備。この世界（型検査器の syntax_facts）を、元の評価で閉じたとき、`same` の文が何件あり、
               名前の違う組が何件あるかを数える（unique_names の意味が効く範囲の測定）。
"""
import contextlib
import io
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "cscl/bootstrap/type_checker"), str(ROOT / "cscl/bootstrap/runtime")]
with contextlib.redirect_stdout(io.StringIO()):
    import type_checker as tc


def closed_world():
    """型検査器と同じ世界を、元の評価（same の前提は名前が同じこと）で閉じる。"""
    with contextlib.redirect_stdout(io.StringIO()):
        T, O, Dm = tc.build()
    V = tc.variables(T.O)
    rules = tc.law_rules(T.O)
    F = tc.Facts(T.syntax_facts())
    base = {rel: len(xs) for rel, xs in F.by.items()}
    viol = tc.evaluate(rules, F, V)
    return T, rules, F, base, viol


def same_census():
    T, rules, F, base, viol = closed_world()
    same = F.by.get("same", set())
    refl = {xs for xs in same if len(xs) == 2 and xs[0] == xs[1]}
    out = {
        "law_rule": len(rules),
        "facts_before": sum(base.values()),
        "facts_after": sum(len(v) for v in F.by.values()),
        "violations": len(viol),
        "same_before": base.get("same", 0),
        "same_after": len(same),
        "same_reflexive": len(refl),
        "same_distinct_names": len(same) - len(refl),
        "same_distinct_sample": sorted(xs for xs in same if xs[0] != xs[1])[:10],
        "laws_with_same_in_assume": sorted(lid for lid, l in rules if any(tc.atom(f)[1] == "same" for f in l["assume"])),
        "laws_with_same_in_derive": sorted(lid for lid, l in rules if any(tc.atom(f)[1] == "same" for f in l["derive"])),
        "laws_with_same_in_require": sorted(lid for lid, l in rules if any(tc.atom(f)[1] == "same" for f in l["require"])),
    }
    print(json.dumps(out, ensure_ascii=False, indent=1))
    return out


def rename_same(rules, new="same_r"):
    """法則の前提・導く文・求める文の `same` を、ふつうの関係 same_r に替えた写し（same の文を引く読み）。"""
    import copy
    out = []
    for lid, l in rules:
        l2 = copy.deepcopy(l)
        for part in ("assume", "derive", "require"):
            for f in l2[part]:
                if isinstance(f, dict) and f.get("is") == "same":
                    f["is"] = new
        out.append((lid, l2))
    return out


def reflexive_rules(F, rels, var_x="var1", var_y="var2"):
    """同じ世界に現れる各関係 r について、r(x,y) → same_r(x,x) ∧ same_r(y,y)（引数が 1 つの関係は r(x) → same_r(x,x)）。"""
    out = []
    for rel in sorted(rels):
        ar = len(next(iter(F.by[rel])))
        if ar == 1:
            out.append((f"refl_{rel}", {"assume": [{"is": rel, "from": var_x}], "derive": [{"is": "same_r", "from": var_x, "to": var_x}], "require": []}))
        elif ar == 2:
            out.append((f"refl_{rel}", {"assume": [{"is": rel, "from": var_x, "to": var_y}],
                                       "derive": [{"is": "same_r", "from": var_x, "to": var_x}, {"is": "same_r", "from": var_y, "to": var_y}], "require": []}))
    return out


def equiv_same():
    """unique_names（前提の same は名前が同じこと）を、same の文を引く読みに替えたとき、元と同じ結果になるか。
    V0 元（型検査器の評価）、V1 same_r を引く読み（反射の文は exists_self_same だけ）、V2 V1 に、各関係に反射の規則を足した形、V3 V2 から self_same_exists を除いた形。"""
    T, rules, F0, base, viol0 = closed_world()
    V = tc.variables(T.O)
    keep = lambda F: {r: set(xs) for r, xs in F.by.items() if r != "same"}
    orig = keep(F0)
    res = {"V0": {"laws": len(rules), "facts": sum(len(v) for v in F0.by.values()), "violations": len(viol0)}}
    for name, extra in (("V1", False), ("V2", True), ("V3", True)):
        rs = rename_same(rules)
        if name == "V3":   # V2 から、元の評価で一度も当たらない法則 self_same_exists を除いた形
            rs = [(lid, l) for lid, l in rs if lid != "self_same_exists"]
        facts = tc.Facts(T.syntax_facts())
        if extra:
            rels = {r for r in facts.by if r != "same_r" and facts.by[r]}
            rs = rs + reflexive_rules(facts, rels)
        viol = tc.evaluate(rs, facts, V)
        got = {("same" if r == "same_r" else r): set(xs) for r, xs in facts.by.items()}
        got_other = {r: xs for r, xs in got.items() if r != "same"}
        diff = {r: (len(orig.get(r, set()) - got_other.get(r, set())), len(got_other.get(r, set()) - orig.get(r, set())))
                for r in set(orig) | set(got_other) if orig.get(r, set()) != got_other.get(r, set())}
        vset0 = {(l, tuple(sorted(b.items())), str(f)) for l, b, f in viol0}
        vset = {(l, tuple(sorted(b.items())), str(f)) for l, b, f in viol}
        res[name] = {"laws": len(rs), "facts": sum(len(v) for v in facts.by.values()), "violations": len(viol),
                     "same_facts": len(got.get("same", ())), "relations_differ": len(diff),
                     "diff_sample(missing_in_variant,extra_in_variant)": dict(sorted(diff.items(), key=lambda kv: -sum(kv[1]))[:8]),
                     "violations_only_variant": len(vset - vset0), "violations_only_original": len(vset0 - vset)}
    print(json.dumps(res, ensure_ascii=False, indent=1))
    return res


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else ""
    if cmd == "same_census":
        same_census()
    elif cmd == "equiv_same":
        equiv_same()
    else:
        print(__doc__)
        sys.exit(2)
