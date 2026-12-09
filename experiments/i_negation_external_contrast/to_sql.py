"""実験I I3: 求める法則54件を SQL の問いに翻訳し、SQLite で、4つの世界の違反を数える。
使い方: python to_sql.py <作業ディレクトリ> <出力する md>"""
import collections
import json
import sqlite3
import sys
from pathlib import Path

D = Path(sys.argv[1])
W = json.load(open(D / "world.json"))
rels, same = W["rels"], W["rels"].index("same")
laws = [r for r in W["rules"] if r["require"]]
arity = {}
for r in W["rules"]:
    for k in ("assume", "derive", "require"):
        for a in r[k]:
            arity[a["r"]] = len(a["a"])
for f in W["seed"] + W["py"]:
    arity.setdefault(f[0], len(f) - 1)


def expr_of(x, env):
    return str(x) if x >= 0 else env.get(-x - 1)


def build(r):
    """前提を満たす束縛の FROM/WHERE と、変数の式を作る。束縛がありえなければ None。"""
    frm, where, env, n = [], [], {}, 0
    for a in r["assume"]:
        negish = a["n"] == 1 or a["c"] is not None
        if a["r"] == same:
            x, y = a["a"]
            X, Y = expr_of(x, env), expr_of(y, env)
            if not negish:
                if X is not None and Y is not None:
                    where.append(f"{X} = {Y}")
                elif X is not None or Y is not None:
                    v = (-x - 1) if X is None else (-y - 1)
                    env[v] = X if X is not None else Y
                else:
                    return None
            elif X is not None and Y is not None:
                where.append(f"{X} <> {Y}")
            continue
        conds = []
        for i, x in enumerate(a["a"]):
            e = expr_of(x, env)
            if e is not None:
                conds.append((i, e))
        if a["c"] is not None:
            op, k = a["c"]
            cmp = {"eq": "=", "gt": ">", "ge": ">=", "lt": "<", "le": "<="}.get(op)
            if cmp:
                w = " AND ".join(f"c.c{i} = {e}" for i, e in conds) or "1"
                where.append(f"(SELECT COUNT(*) FROM q{a['r']} c WHERE {w}) {cmp} {k}")
        elif a["n"] == 1:
            w = " AND ".join(f"n.c{i} = {e}" for i, e in conds) or "1"
            where.append(f"NOT EXISTS (SELECT 1 FROM q{a['r']} n WHERE {w})")
        else:
            al = f"t{n}"
            n += 1
            frm.append(f"q{a['r']} {al}")
            for i, x in enumerate(a["a"]):
                if x >= 0:
                    where.append(f"{al}.c{i} = {x}")
                elif (-x - 1) in env:
                    where.append(f"{al}.c{i} = {env[-x - 1]}")
                else:
                    env[-x - 1] = f"{al}.c{i}"
    return frm, where, env


def violation_sql(r, j):
    b = build(r)
    if b is None:
        return None
    frm, where, env = b
    a = r["require"][j]
    conds = [(i, expr_of(x, env)) for i, x in enumerate(a["a"]) if expr_of(x, env) is not None]
    if a["r"] == same:
        x, y = a["a"]
        X, Y = expr_of(x, env), expr_of(y, env)
        if a["n"] == 0:
            viol = f"{X} <> {Y}" if X is not None and Y is not None else "1"   # 一方が束縛されなければ、型検査器の評価は、満たす束縛を見つけない
        else:
            viol = f"{X} = {Y}" if X is not None and Y is not None else "0"
    elif a["c"] is not None:
        op, k = a["c"]
        cmp = {"eq": "=", "gt": ">", "ge": ">=", "lt": "<", "le": "<="}.get(op)
        w = " AND ".join(f"c.c{i} = {e}" for i, e in conds) or "1"
        viol = f"NOT ((SELECT COUNT(*) FROM q{a['r']} c WHERE {w}) {cmp} {k})" if cmp else "0"
    else:
        w = " AND ".join(f"z.c{i} = {e}" for i, e in conds) or "1"
        ex = f"EXISTS (SELECT 1 FROM q{a['r']} z WHERE {w})"
        viol = f"NOT {ex}" if a["n"] == 0 else ex
    frm_s = ", ".join(frm) if frm else "(SELECT 1) one"
    return f"SELECT COUNT(*) FROM {frm_s} WHERE " + " AND ".join(["1"] + where + [viol])


def run(facts):
    db = sqlite3.connect(":memory:")
    for r, k in arity.items():
        db.execute(f"CREATE TABLE q{r} ({', '.join(f'c{i} INTEGER' for i in range(k))})")
    by = collections.defaultdict(list)
    for f in facts:
        by[f[0]].append(tuple(f[1:]))
    for r, rows in by.items():
        db.executemany(f"INSERT INTO q{r} VALUES ({','.join('?' * arity[r])})", rows)
    for r, k in arity.items():
        for i in range(k):
            db.execute(f"CREATE INDEX i{r}_{i} ON q{r}(c{i})")
    out = {}
    for r in laws:
        n = 0
        for j in range(len(r["require"])):
            s = violation_sql(r, j)
            if s:
                n += db.execute(s).fetchone()[0]
        out[r["id"]] = n
    return out


worlds = [("M", W["py"], "res_world.json"),
          ("M⁺ᵁ（= M⁺、実験H）", json.load(open(D / "res_world_posU.json"))["facts"], "res_world_posU.json"),
          ("比較対象（after(0,1)、after(1,0) を足した世界）", json.load(open(D / "res_world_ctrl.json"))["facts"], "res_world_ctrl.json")]
md = ["# 実験I I3 結果（自動生成）\n", f"求める法則 {len(laws)} 件（求める文の数 {sum(len(r['require']) for r in laws)}）を SQLite に翻訳した。\n"]
for name, facts, resf in worlds:
    sql = run(facts)
    lean = collections.Counter(v["law"] for v in json.load(open(D / resf))["g3"])
    ne = {k: (sql[k], lean.get(k, 0)) for k in sql if sql[k] != lean.get(k, 0)}
    md += [f"## 世界: {name}", f"文 {len(facts)}。SQL の違反の総数 {sum(sql.values())}、違反を持つ法則 {sum(1 for v in sql.values() if v)} 件: "
           f"{ {k: v for k, v in sql.items() if v} }。Lean の違反の総数 {sum(lean.values())}。",
           f"SQL と Lean で数が違う法則: {len(ne)} 件" + (f" {ne}" if ne else ""), ""]
open(sys.argv[2], "w", encoding="utf-8").write("\n".join(md) + "\n")
print("\n".join(md))
