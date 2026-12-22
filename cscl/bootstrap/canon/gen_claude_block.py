#!/usr/bin/env python3
"""カノン（目的・規範・記憶の定義と、記憶のキーの一覧）を、CLAUDE.md の生成区画に書く。SSoT は cscl/toolchain/memory/memory.yaml。
CLAUDE.md は、圧縮のあとも、コンテキストウインドウの先頭に原文のまま読み込まれる。
使い方: python3 cscl/bootstrap/canon/gen_claude_block.py           区画を書き直す
        python3 cscl/bootstrap/canon/gen_claude_block.py --check   区画が memory.yaml のカノンと一致するか（終了コード 0 = 一致）"""
import re, subprocess, sys
from pathlib import Path
import yaml

ROOT = Path(__file__).resolve().parents[3]
B, E = "<!-- canon:begin（生成: cscl/bootstrap/canon/gen_claude_block.py。直接書き換えない。SSoT は cscl/toolchain/memory/memory.yaml） -->", "<!-- canon:end -->"


def definitions():
    """目的・規範・記憶の定義（CSCL の法則を、表示語なしで書き出したもの）。experiments/acceptance_def/explain_all.py の出力。"""
    out = subprocess.run([sys.executable, str(ROOT / "experiments/acceptance_def/explain_all.py"), "--stdout"], cwd=ROOT, capture_output=True, text=True, check=True).stdout
    body = out.split("\n", 1)[1].strip("\n")                      # 先頭の題の行を除く
    return re.sub(r"^## ", "### ", body, flags=re.M)


def keys(I, facts):
    """カノンに載せる入口: どの畳み込み（v_fold）にも畳まれていない記録（最上位の畳み込みと、畳まれない記録）と、記録が参照する概念。
    全記録は、入口から v_fold・v_refer の連鎖で届く（experiments/memory_index、案 A+B）。引くのは recall.py（KEY・about）。"""
    rec = {k: v for k, v in I.items() if str(v.get("is", "")).split(".")[-1].startswith("m_")}
    folded = {f["to"] for f in facts if f.get("is") == "v_fold"}
    refs = {f["to"] for f in facts if f.get("is") in ("v_refer", "v_fold") and f["from"] in rec}
    ents = [f"- {v['is']}  {k}" for k, v in rec.items() if k not in folded]
    cons = sorted(t for t in refs if t not in rec)
    return ents + ["", "概念（記録が参照する。`recall.py about 概念` で、その概念を参照する記録を引く）: " + ", ".join(cons)]


def block():
    D = yaml.safe_load(open(ROOT / "cscl/toolchain/memory/memory.yaml", encoding="utf-8"))
    return "\n".join([B, "## カノン（目的・規範・記憶の定義。毎ターン従う）",
                      "定義は CSCL の法則で、表示語を使わずに書く。出典の人の原文は、`cscl/toolchain/memory/memory.yaml` の mem_q_obj（目的）、mem_q_norm（規範）、mem_r_root（根）。",
                      "", definitions(), "", "### 記憶の入口（種類・識別子。最上位の畳み込みと、畳まれない記録。他の記録は `python3 experiments/memory_domain/recall.py KEY` で引く）", *keys(D["individuals"], D["facts"]), E])


def main():
    p = ROOT / "CLAUDE.md"
    s = p.read_text(encoding="utf-8")
    pat = re.compile(re.escape(B[:14]) + r".*?" + re.escape(E), re.S)
    new = block()
    cur = pat.search(s)
    if "--check" in sys.argv:
        ok = bool(cur) and cur.group(0) == new
        print("CLAUDE.md の区画は memory.yaml のカノンと一致" if ok else "CLAUDE.md の区画が、memory.yaml のカノンと違う（gen_claude_block.py を実行する）")
        sys.exit(0 if ok else 1)
    if cur:
        s = s[:cur.start()] + new + s[cur.end():]
    else:   # 見出しの次の行（先頭）に入れる
        head, rest = s.split("\n", 1)
        s = head + "\n\n" + new + "\n" + rest
    p.write_text(s, encoding="utf-8")
    print("区画を書いた")


if __name__ == "__main__":
    main()
