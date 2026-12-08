"""ライブラリの法則（law_rule）を述語論理の式に機械的に変換する。使い方: python translate.py
変換の規則: 法則 L の v_assume の原子の連言を前提とし、v_derive の原子を「導く結論」、v_require の原子を「満たすべき結論」とする。
neg: true の原子は否定。変数は var1 などの名前のまま、全称量化されているものとみなす。"""
import collections
import glob
import json
import yaml

BASE = {"same", "above", "exists", "refer", "depend", "part", "after", "involve"}
laws = collections.OrderedDict()
disp = {}
for f in sorted(glob.glob("cscl/library/*/*.yaml")):
    d = yaml.safe_load(open(f, encoding="utf-8"))
    for sec in ("individuals", "nodes"):
        for k, v in (d.get(sec) or {}).items():
            if isinstance(v, dict) and v.get("is") == "law_rule":
                disp[k] = v.get("display")
    for fa in d.get("facts") or []:
        if isinstance(fa, dict) and fa.get("is") in ("v_assume", "v_require", "v_derive"):
            laws.setdefault(fa["from"], {"assume": [], "derive": [], "require": [], "file": f.split("/")[2]})
            laws[fa["from"]][fa["is"][2:]].append(fa["to"])


def atom(a):
    if not isinstance(a, dict):
        return str(a)
    args = [str(a[s]) for s in ("from", "to") if s in a]
    extra = {k: v for k, v in a.items() if k not in ("is", "from", "to", "neg")}
    s = f"{a.get('is')}({','.join(args)})" + ("{" + json.dumps(extra, ensure_ascii=False) + "}" if extra else "")
    return ("¬" if a.get("neg") else "") + s


def rels(L):
    return {a.get("is") for k in ("assume", "derive", "require") for a in L[k] if isinstance(a, dict)}


def fol(L):
    pre = " ∧ ".join(atom(a) for a in L["assume"]) or "⊤"
    out = []
    if L["derive"]:
        out.append("導く: " + " ∧ ".join(atom(a) for a in L["derive"]))
    if L["require"]:
        out.append("要求: " + " ∧ ".join(atom(a) for a in L["require"]))
    return f"{pre}  →  " + " ／ ".join(out)


base_only = [n for n, L in laws.items() if rels(L) <= BASE]
print("法則", len(laws), "基礎の関係だけ", len(base_only), "それ以外を含む", len(laws) - len(base_only))
for n in base_only:
    print(f"[{laws[n]['file']}] {n}（{disp.get(n)}）\n    {fol(laws[n])}")
