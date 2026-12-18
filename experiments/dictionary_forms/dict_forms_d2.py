"""追加 2: 辞書の項目を CSCL の個体・文で書く（案 D2）。使い方: python -I dict_forms_d2.py（リポジトリの根から）。
出力: results/d2.json と、検査器の出力（results/d2_*.log）。"""
import os, sys, json, shutil, subprocess, tempfile, time, statistics
import yaml
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import dict_forms as D

HERE = os.path.dirname(os.path.abspath(__file__))
# 最初の実行（refer のみ）は results/d2_first/ に残す。refer は基礎の関係で、文の動詞に置けず（検査器: 「refer は動詞でない」）、動詞 v_refer（述べる）を足して再実行した。
VERBS = ["refer", "v_refer"]
DEFAULT_DOMS = ["ontology", "syntax", "runtime", "std", "ja_basic", "en_basic"]


def dom_of(path): return os.path.basename(os.path.dirname(path))


def build(dst, docs, stage, mode="share", verb="refer", ref_style="qual"):
    """dst に cscl/ を複製し、display を id: に置換、ja_dict 領域を足す。戻り値: (個体数, 文の数)"""
    shutil.copytree(os.path.join(D.ROOT, "cscl"), os.path.join(dst, "cscl"))
    v1 = D.strip_v1(docs)
    for path, d in v1.items():
        yaml.safe_dump(d, open(os.path.join(dst, path), "w", encoding="utf-8"), allow_unicode=True, sort_keys=False)
    es = D.entries({p: docs[p] for p in docs})
    inds, facts = {"ja_dict": {"is": "domain", "display": "日本語の辞書"}}, [{"is": "v_use", "from": "ja_dict", "to": d} for d in ("syntax", "ontology", "std", "runtime", "ja_basic")]
    words = {}
    for dom, sec, k, w, v in es:
        if dom not in DEFAULT_DOMS + ["signature"]: continue
        if sec == "nodes": pass
        elif sec == "individuals" and stage == "b": pass
        else: continue
        # ref_style "qual": 領域.識別子（追加 2〜追加 3 の 4 回目）。"bare": 個体と signature の概念は識別子だけ、ほかのノードは 領域.識別子（追加 3 の 5 回目。型検査器の世界で、個体と根のノード any は領域の接頭辞を持たない）
        ref = k if (dom == "ja_dict" or (ref_style == "bare" and (sec == "individuals" or dom == "signature"))) else f"{dom}.{k}"
        key = f"w_{dom}_{k}" if mode == "separate" else f"w_{abs(hash(w)) % (10**9)}_{len(words)}" if False else None
        if mode == "share":
            wid = words.setdefault(w, f"w{len(words)}")
        else:
            wid = f"w_{dom}_{sec[0]}_{k}"
        inds[wid] = {"is": "word", "val": {"text": w}}
        facts.append({"is": verb, "from": wid, "to": ref})
    d = {"domain": "ja_dict", "individuals": inds, "facts": facts}
    os.makedirs(os.path.join(dst, "cscl/library/ja_dict"), exist_ok=True)
    yaml.safe_dump(d, open(os.path.join(dst, "cscl/library/ja_dict/ja_dict.yaml"), "w", encoding="utf-8"), allow_unicode=True, sort_keys=False)
    c = yaml.safe_load(open(os.path.join(D.ROOT, "cscl.yaml")))
    c["library"] = c["library"] + ["cscl/library/ja_dict/*.yaml"]
    yaml.safe_dump(c, open(os.path.join(dst, "cscl.yaml"), "w"), allow_unicode=True)
    return len(inds) - 1, len(facts) - 5


def run(dst):
    t = time.time()
    r = subprocess.run([sys.executable, "-I", os.path.join(dst, "cscl/bootstrap/type_checker/type_checker.py")], cwd=dst, capture_output=True, text=True)
    return r.returncode, (r.stdout + r.stderr).strip().splitlines(), time.time() - t


def main():
    docs = D.load_lib(); out = {}
    for verb in VERBS:
      for stage in ("a", "b"):
        for mode in ("share", "separate"):
            with tempfile.TemporaryDirectory() as dst:
                ni, nf = build(dst, docs, stage, mode, verb)
                ts, code, lines = [], None, None
                for _ in range(5):
                    code, lines, dt = run(dst); ts.append(dt)
                out[f"{verb}/{stage}-{mode}"] = {"individuals": ni, "facts": nf, "code": code, "median_sec": round(statistics.median(ts), 2), "output_head": lines[:6], "output_lines": len(lines)}
                open(os.path.join(HERE, "results", f"d2_{verb}_{stage}_{mode}.log"), "w", encoding="utf-8").write("\n".join(lines) + "\n")
    # 基準の実行時間（表示語を戻した元のライブラリ）
    with tempfile.TemporaryDirectory() as dst:
        shutil.copytree(os.path.join(D.ROOT, "cscl"), os.path.join(dst, "cscl")); shutil.copy(os.path.join(D.ROOT, "cscl.yaml"), dst)
        ts = [run(dst)[2] for _ in range(5)]
        out["base_median_sec"] = round(statistics.median(ts), 2)
    json.dump(out, open(os.path.join(HERE, "results", "d2.json"), "w", encoding="utf-8"), ensure_ascii=False, indent=1)
    print(json.dumps(out, ensure_ascii=False, indent=1))


if __name__ == "__main__":
    main()
