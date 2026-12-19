#!/usr/bin/env python3
"""実行を CSCL の法則として定義する（exec 層）と、小さな実行の記録（exec_world 層）を書く。
使い方: python3 experiments/execution_def/build_exec.py   （リポジトリの根から）

実行の定義（記号。名前は辞書が付ける）:
  歩み t は、前の状態 σ、後の状態 σ′、書き換え規則 o を持つ。規則 o は、前提の文 π(o)、加える文 α(o)、取り除く文 δ(o) を持つ。
  H(σ, φ): 状態 σ で文 φ が成り立つ。最小の関係として導く。
  D1 初期: φ ∈ σ ⇒ H(σ, φ)
  D2 後の状態: t = (σ → σ′, o), φ ∈ α(o) ⇒ H(σ′, φ)
  D3 frame: t = (σ → σ′, o), H(σ, φ), φ ∉ δ(o) ⇒ H(σ′, φ)
  D4 次がある: t = (σ → …) ⇒ Next(σ)。D5 止まった: σ が状態で ¬Next(σ) ⇒ Halt(σ)
  Q9 前提: t = (σ → …, o), φ ∈ π(o) ⇒ H(σ, φ)（step）
  Q10 経路: 1 つの状態から出る歩みは 1 つ（記録が選び方を与える）
  Q11 関数: 1 つの歩みの後の状態は 1 つ
  Q12 期待: 状態 σ で成り立つべき文は、H(σ, φ)
"""
from pathlib import Path
import yaml

ROOT = Path(__file__).resolve().parents[2]
A, V, R = "v_assume", "v_derive", "v_require"
at = lambda is_, f, t=None, neg=False: {"is": is_, "from": f, **({"to": t} if t is not None else {}), **({"neg": True} if neg else {})}
BASE = ["before", "after", "by", "pre", "pos", "neg", "in", "want"]
DERIVED = {"holds": "状態で文が成り立つ", "has_next": "状態から出る歩みがある", "halted": "止まった状態である"}


def definition():
    d = yaml.safe_load(open(ROOT / "cscl/library/exec/exec.yaml", encoding="utf-8"))
    ind = {"exec": {"is": "domain", "display": "実行の定義"}}
    facts = [f for f in d["facts"] if f["is"] == "v_use"] + [{"is": "v_presume", "from": "exec", "to": "closed_world"}]
    rels = [(f"x_r_{b}", f"{b} の文が基礎の事実にある") for b in BASE] + [(f"x_r_{k}", v) for k, v in DERIVED.items()]
    for k, disp in rels:
        ind[k] = {"is": "law_relation", "display": disp}
    laws = {}

    def law(name, disp, assume, derive=None, require=None):
        ind[name] = {"is": "law_rule", "display": disp}
        facts.extend({"is": A, "from": name, "to": a} for a in assume)
        if derive: facts.append({"is": V, "from": name, "to": derive})
        if require: facts.append({"is": R, "from": name, "to": require})
    for b in BASE:   # 基礎の文（領域の事実）を、2 項の関係に直す
        law(f"x_base_{b}", f"{b} の事実は、2 項の関係",
            [at("fact_verb", "var3", f"exec.v_x_{b}"), at("fact_from", "var3", "var1"), at("fact_to", "var3", "var2")], derive=at(f"x_r_{b}", "var1", "var2"))
    H = lambda s, p: at("x_r_holds", s, p)
    law("x_init", "最初の状態に含まれる文は成り立つ", [at("x_r_in", "var1", "var2")], derive=H("var1", "var2"))
    law("x_post", "歩みの後の状態で、規則が加える文は成り立つ", [at("x_r_after", "var1", "var2"), at("x_r_by", "var1", "var3"), at("x_r_pos", "var3", "var4")], derive=H("var2", "var4"))
    law("x_frame", "規則が取り除かない文は、歩みの前の状態から後の状態へ残る",
        [at("x_r_before", "var1", "var2"), at("x_r_after", "var1", "var3"), at("x_r_by", "var1", "var4"), H("var2", "var5"), at("x_r_neg", "var4", "var5", neg=True)], derive=H("var3", "var5"))
    law("x_next", "歩みの前の状態には、次がある", [at("x_r_before", "var1", "var2")], derive=at("x_r_has_next", "var2"))
    law("x_halt", "次がない状態は止まっている", [at("r_ind_kind", "var1", "state"), at("x_r_has_next", "var1", neg=True)], derive=at("x_r_halted", "var1"))
    law("x_step", "歩みの前の状態で、規則の前提の文は成り立つ", [at("x_r_before", "var1", "var2"), at("x_r_by", "var1", "var3"), at("x_r_pre", "var3", "var4")], require=H("var2", "var4"))
    law("x_path", "1 つの状態から出る歩みは 1 つ", [at("x_r_before", "var1", "var3"), at("x_r_before", "var2", "var3")], require=at("same", "var1", "var2"))
    law("x_function", "1 つの歩みの後の状態は 1 つ", [at("x_r_after", "var1", "var2"), at("x_r_after", "var1", "var3")], require=at("same", "var2", "var3"))
    law("x_expect", "状態で成り立つべき文は、成り立つ", [at("x_r_want", "var1", "var2")], require=H("var1", "var2"))
    for v in ("pre", "pos", "neg", "in", "want"):   # 1 つの始点が複数の文を持つので、終点の種類は many である情報
        d["nodes"][f"v_x_{v}"]["to"] = "information_entity"
    return {"domain": "exec", "nodes": d["nodes"], "individuals": ind, "facts": facts}


def world():
    ind = {"exec_world": {"is": "domain", "display": "実行の記録の例"}}
    for s in "pqrs": ind[f"xw_{s}"] = {"is": "sentence", "display": f"文 {s}"}
    for o in ("o1", "o2"): ind[f"xw_{o}"] = {"is": "rewrite_rule", "display": f"規則 {o}"}
    for i in range(3): ind[f"xw_s{i}"] = {"is": "state", "display": f"状態 {i}"}
    for i in (1, 2): ind[f"xw_t{i}"] = {"is": "run", "display": f"歩み {i}"}
    F = lambda v, a, b: {"is": f"exec.v_x_{v}", "from": f"xw_{a}", "to": f"xw_{b}"}
    facts = [{"is": "v_use", "from": "exec_world", "to": d} for d in ("syntax", "runtime", "exec")]
    facts += [F("in", "s0", "p"), F("in", "s0", "s"),
              F("pre", "o1", "p"), F("pos", "o1", "q"), F("neg", "o1", "p"),
              F("pre", "o2", "q"), F("pos", "o2", "r"), F("neg", "o2", "q"),
              F("before", "t1", "s0"), F("after", "t1", "s1"), F("by", "t1", "o1"),
              F("before", "t2", "s1"), F("after", "t2", "s2"), F("by", "t2", "o2"),
              F("want", "s2", "r"), F("want", "s2", "s")]
    return {"domain": "exec_world", "individuals": ind, "facts": facts}


if __name__ == "__main__":
    dump = lambda d, p: yaml.safe_dump(d, open(ROOT / p, "w", encoding="utf-8"), allow_unicode=True, sort_keys=False, width=200)
    dump(definition(), "cscl/library/exec/exec.yaml"); dump(world(), "cscl/library/exec_world/exec_world.yaml")
    c = yaml.safe_load(open(ROOT / "cscl.yaml"))
    for x in ("cscl/library/exec/*.yaml", "cscl/library/exec_world/*.yaml"):
        if x not in c["library"]: c["library"].append(x)
    yaml.safe_dump(c, open(ROOT / "cscl.yaml", "w"), allow_unicode=True, sort_keys=False)
    print("ok")
