"""作業の終了時の適合検査（Exit check）。目的（記述・解釈・実行の一意性）と規範（理解に必要な範囲を、規模に 2 乗して増やさない）に、
作業の結果（head = カレントのリポジトリ）が合っているかを、基準（base = 既定は origin/main）と比べて、合否で返す。
使い方: python3 exit_check.py [--base REF] [--json 出力]   （リポジトリの根で実行）
検査:
  目的 C1.1 型検査器が成功 / C1.2 辞書の字面の一意性（同じ字面を持つ 2 つ以上の概念）に、base から増えた違反が 0 件 / C1.3 ノードの式の類の数 = ノードの数 / C1.4 実行の検査（test_worlds.py）が成功
  規範 C2.1 理解の範囲（参照の閉包）の最大が、base 以下 / C2.2 閉包の総和 T の傾き（log T / log N）が 2 より小さい（N が変わらなければ T が base 以下）/ C2.3 展開した式の最大が、base 以下 / C2.4 ADR の参照の推移的な閉包の最大が、base 以下
  文書 C3.1 変えた結果の文書（experiments/**/results*.md と docs/adr/*.md）が、限界の検査と否定形の検査に通る / C3.2 変えた Lean ファイルが `autoImplicit false` を持つ / C4.1 目的・規範・記憶を参照した記録があり、目的・規範のカノンに、人へ報告していない変更が無い（turn_ref.py --check。head にその script があるとき）
  カノン C4.1 目的・規範・記憶を参照した記録があり、目的・規範のカノンに、人へ報告していない変更が無い / C4.2 カノンに従うフック（SessionStart の compact を含む、UserPromptSubmit、Stop）が登録されている / C4.3 フックの検査が合格
閾値は置かない。規範は、基準との比較（傾きの 2 は、人の記述の数）。"""
import time, sys, os, re, json, glob, math, shutil, subprocess, tempfile, collections, argparse, importlib
def sh(cmd, cwd): return subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)

def measure(root):
    """root の木の量を測る。別の process で呼ぶ（型検査器が、root のものを読み込まれる）。"""
    sys.path.insert(0, root + "/cscl/bootstrap/type_checker"); sys.setrecursionlimit(100000)
    T = importlib.import_module("type_checker"); import yaml
    TT, O, Dm = T.build(); N = O["nodes"]; drop = ("gloss",)
    def occ(x, out):
        if isinstance(x, str):
            if x in N: out.append(x)
        elif isinstance(x, dict):
            for v in x.values(): occ(v, out)
        elif isinstance(x, list):
            for v in x: occ(v, out)
    def toks(x):
        if isinstance(x, dict): return sum(toks(v) + 1 for v in x.values())
        if isinstance(x, list): return sum(toks(v) for v in x) or 1
        return 1
    occs, local = {}, {}
    for n, v in N.items():
        b = {k: w for k, w in v.items() if k not in drop}; o = []; occ(b, o); occs[n] = [m for m in o if m != n]; local[n] = toks(b)
    gr = {n: set(occs[n]) for n in N}
    def clos(s):
        seen = set(); st = [s]
        while st:
            x = st.pop()
            for y in gr.get(x, ()):
                if y not in seen and y != s: seen.add(y); st.append(y)
        return seen
    cl = [len(clos(n)) for n in N]; memo = {}
    def U(n, path):
        if n in memo: return memo[n]
        tot = local[n]; cyc = False
        for m in occs[n]:
            if m in path: cyc = True; continue
            u, c = U(m, path | {n}); tot += u - 1; cyc = cyc or c
        if not cyc: memo[n] = (tot, False)
        return tot, cyc
    us = [U(n, frozenset())[0] for n in N]
    by = collections.defaultdict(list)   # 辞書で、同じ字面を持つ概念（辞書の法則 int_no_polysemy と int_word_text が見つける形）
    if hasattr(TT, "names"):
        for c, t in TT.names().items():
            by[t].append(c)
    else:   # 比べる側が、display を持つ旧い版（ADR 0018 より前）のとき。領域内で同じ display を持つ概念
        for p in sorted(glob.glob(root + "/cscl/library/*/*.yaml") + glob.glob(root + "/cscl/toolchain/*/*.yaml") + glob.glob(root + "/cscl/generated/*/*.yaml")):
            d = yaml.safe_load(open(p, encoding="utf-8")) or {}
            for sec in ("nodes", "individuals"):
                for k, v in (d.get(sec) or {}).items():
                    if isinstance(v, dict) and v.get("display"): by[(d.get("domain"), v["display"])].append(k)
        by = {f"{dom}:{w}": ids for (dom, w), ids in by.items()}
    dups = sorted(f"{t}:{'/'.join(sorted(cs))}" for t, cs in by.items() if len(cs) > 1)
    cls = T.sig_classes(N)
    txt = {os.path.basename(p)[:4]: open(p, encoding="utf-8").read() for p in sorted(glob.glob(root + "/docs/adr/0*.md"))}
    adr = {n: {m.zfill(4) for m in re.findall(r"ADR\s*0*(\d{1,4})", t)} - {n} for n, t in txt.items()}; adr = {n: {m for m in s if m in txt} for n, s in adr.items()}
    def aclos(s):
        seen = set(); st = [s]
        while st:
            x = st.pop()
            for y in adr.get(x, ()):
                if y not in seen and y != s: seen.add(y); st.append(y)
        return seen
    return {"N": len(N), "T": sum(cl), "理解の最大": max(cl), "Uの最大": max(us), "表示語の重複": dups, "類の数": len(set(cls.values())),
            "ADR 推移の最大": max([len(aclos(n)) for n in txt] or [0]), "ADR の数": len(txt)}

def main():
    ap = argparse.ArgumentParser(); ap.add_argument("--base", default="origin/main"); ap.add_argument("--json"); ap.add_argument("--measure"); ap.add_argument("--head", default=".")
    a = ap.parse_args()
    if a.measure: print(json.dumps(measure(os.path.abspath(a.measure)), ensure_ascii=False)); return 0
    head = os.path.abspath(a.head); me = os.path.abspath(__file__); rows = []
    def row(i, what, ok, detail): rows.append({"検査": i, "内容": what, "結果": "合格" if ok else "FAIL", "詳細": detail})
    tmp = tempfile.mkdtemp(); base = tmp + "/base"; os.makedirs(base)
    ar = subprocess.run(f"git archive {a.base} | tar -x -C {base}", cwd=head, shell=True, capture_output=True, text=True)
    if ar.returncode: print("base を取り出せませんでした:", ar.stderr); return 2
    mh = json.loads(sh([sys.executable, me, "--measure", head], head).stdout); mb = json.loads(sh([sys.executable, me, "--measure", base], base).stdout)
    r = sh([sys.executable, "cscl/bootstrap/type_checker/type_checker.py"], head); row("C1.1", "型検査器が成功", r.returncode == 0, (r.stdout + r.stderr).strip().splitlines()[-1][:100])
    new = sorted(set(mh["表示語の重複"]) - set(mb["表示語の重複"])); known = sorted(set(mh["表示語の重複"]) & set(mb["表示語の重複"]))
    row("C1.2", "辞書の字面の一意性（同じ字面を持つ 2 つ以上の概念）に、base から増えた違反が 0 件", not new, f"新規 {len(new)} 件 {new[:3]}。base にもある違反 {len(known)} 件 {known[:2]}")
    row("C1.3", "ノードの式の類の数 = ノードの数", mh["類の数"] == mh["N"], f"類 {mh['類の数']}、ノード {mh['N']}")
    r = sh([sys.executable, "cscl/bootstrap/runtime/test_worlds.py"], head); row("C1.4", "実行の検査（test_worlds.py）が成功", r.returncode == 0, ((r.stdout + r.stderr).strip().splitlines() or [""])[-1][:100])
    row("C2.1", "理解の範囲（参照の閉包）の最大が、base 以下", mh["理解の最大"] <= mb["理解の最大"], f"head {mh['理解の最大']}、base {mb['理解の最大']}")
    if mh["N"] != mb["N"] and mb["T"] > 0 and mh["T"] > 0:
        sl = math.log(mh["T"] / mb["T"]) / math.log(mh["N"] / mb["N"]); row("C2.2", "閉包の総和 T の傾き（log T / log N）が 2 より小さい", sl < 2, f"N {mb['N']}→{mh['N']}、T {mb['T']}→{mh['T']}、傾き {sl:.2f}")
    else: row("C2.2", "N が変わらないとき、T が base 以下", mh["T"] <= mb["T"], f"N {mh['N']}、T {mb['T']}→{mh['T']}")
    row("C2.3", "展開した式の最大が、base 以下", mh["Uの最大"] <= mb["Uの最大"], f"head {mh['Uの最大']}、base {mb['Uの最大']}")
    row("C2.4", "ADR の参照の推移的な閉包の最大が、base 以下", mh["ADR 推移の最大"] <= mb["ADR 推移の最大"], f"head {mh['ADR 推移の最大']}（ADR {mh['ADR の数']} 本）、base {mb['ADR 推移の最大']}（{mb['ADR の数']} 本）")
    ch = sh(["git", "diff", "--name-only", a.base], head).stdout.split() + sh(["git", "ls-files", "--others", "--exclude-standard"], head).stdout.split()
    ch = [l for l in dict.fromkeys(ch) if os.path.exists(os.path.join(head, l))]
    docs = [f for f in ch if f.endswith(".md") and (re.search(r"experiments/.+/results.*\.md$", f) or re.match(r"docs/adr/0\d+", f))]
    bad = []
    for f in docs:
        for s in ("check_limits.py", "check_adr_negation.py"):
            x = sh([sys.executable, f"cscl/bootstrap/limits/{s}", f], head)
            if x.returncode: bad.append(f"{f}:{s}")
    row("C3.1", "変えた結果の文書が、限界の検査と否定形の検査に通る", not bad, f"対象 {len(docs)} 件、不合格 {bad[:3]}")
    lean = [f for f in ch if f.endswith(".lean")]; nol = [f for f in lean if "autoImplicit false" not in open(os.path.join(head, f), encoding="utf-8").read()]
    row("C3.2", "変えた Lean ファイルが `set_option autoImplicit false` を持つ", not nol, f"対象 {len(lean)} 件、不足 {nol[:3]}")
    tr = os.path.join(head, "cscl/bootstrap/canon/turn_ref.py")   # C4.1 人を呼ぶ受け入れ条件（2026-12-19）: 参照の記録があり、目的・規範のカノンに、報告していない変更が無い
    if os.path.exists(tr):
        x = subprocess.run([sys.executable, tr, "--check"], capture_output=True, text=True)
        row("C4.1", "目的・規範・記憶を参照した記録があり、目的・規範のカノンに、人へ報告していない変更が無い", x.returncode == 0, (x.stdout.strip().splitlines() or ["出力なし"])[-1])
    hk = os.path.join(head, ".claude/hooks/canon_hook.py")   # C4.2・C4.3 カノンに従うフック: 登録されていて、受け入れ条件の通り・落ちが動く
    if os.path.exists(hk):
        st = json.load(open(os.path.join(head, ".claude/settings.json"), encoding="utf-8")).get("hooks", {})
        reg = lambda ev: any("canon_hook.py" in h.get("command", "") for g in st.get(ev, []) for h in g.get("hooks", []))
        comp = any("compact" in g.get("matcher", "") for g in st.get("SessionStart", []))
        miss = [ev for ev in ("SessionStart", "UserPromptSubmit", "Stop") if not reg(ev)] + ([] if comp else ["SessionStart の compact"])
        row("C4.2", "カノンに従うフック（SessionStart の compact を含む、UserPromptSubmit、Stop）が登録されている", not miss, f"不足 {miss}")
        x = subprocess.run([sys.executable, "cscl/bootstrap/canon/test_canon_hook.py"], capture_output=True, text=True, cwd=head)
        row("C4.3", "フックの検査（参照なしで止まる、書き換えで止まる、報告後は通る）が合格", x.returncode == 0, f"不合格 {[l for l in x.stdout.splitlines() if l.startswith('不合格')][:2]}")
    gb = os.path.join(head, "cscl/bootstrap/canon/gen_claude_block.py")   # C4.4 カノンはコンテキストウインドウの先頭（CLAUDE.md の生成区画）にある
    if os.path.exists(gb):
        x = subprocess.run([sys.executable, gb, "--check"], capture_output=True, text=True, cwd=head)
        row("C4.4", "CLAUDE.md の生成区画（定義と記憶のキー）が、memory.yaml と explain_all.py の今の出力と一致", x.returncode == 0, (x.stdout.strip().splitlines() or ["出力なし"])[-1])
    hb = os.path.join(head, "cscl/bootstrap/canon/heartbeat_prompt.py")   # C4.5 ハートビートの本文: 固定の短い文で、生成した本文と、置いてある本文が一致する
    if os.path.exists(hb):
        x = subprocess.run([sys.executable, hb, "--check"], capture_output=True, text=True, cwd=head)
        row("C4.5", "ハートビートの本文（heartbeat_prompt.txt）が、生成した本文と一致", x.returncode == 0, (x.stdout.strip().splitlines() or ["出力なし"])[-1][-60:])
    rr = os.path.join(head, "cscl/bootstrap/canon/check_reread.py")   # C2.5 規範を毎回読む文に当てる: 保証と重複する行が 0、規則の一覧が CLAUDE.md と整合
    if os.path.exists(rr):
        x = subprocess.run([sys.executable, rr, head], capture_output=True, text=True)
        row("C2.5", "毎回読む文: 保証する仕組みと重複する行が 0 件で、規則の一覧（rules_guarantee.yaml）が CLAUDE.md と整合", x.returncode == 0, " / ".join(l for l in x.stdout.splitlines() if l.startswith(("保証の重複", "規則")))[:150])
    ar = subprocess.run(["git", "ls-files", "cscl/toolchain/memory/archive"], capture_output=True, text=True, cwd=head).stdout.split()   # C4.6 人の発言の原文を残すファイルが、git の管理に入っていない（公開リポジトリのため）
    row("C4.6", "記憶の追記ファイル（archive/）が git の管理に入っていない（人の発言の原文を公開しない）", not ar, f"管理に入っているファイル {ar}")
    cr = os.path.join(head, "cscl/bootstrap/refs/check_refs.py")   # C5.1 参照（pin:・node:）がすべて解決する / C5.2 旧形式 #N の数が天井以下（移行のたびに天井を下げる）/ C5.3 参照の検査の変異検査が合格
    if os.path.exists(cr):
        x = sh([sys.executable, cr, "--json"], head)
        try: rr = json.loads(x.stdout)
        except Exception: rr = {"pin": 0, "node": 0, "legacy": 0, "unresolved": ["出力を読めない"], "changed": []}
        row("C5.1", "参照（pin:・node:）がすべて解決する（ADR 0016 の P1・P2）", not rr["unresolved"], f"pin {rr['pin']}、node {rr['node']}、解決しない {len(rr['unresolved'])} 件 {rr['unresolved'][:2]}、参照先が変わった {len(rr['changed'])} 件")
        cp = os.path.join(head, "cscl/bootstrap/refs/legacy_ceiling.txt"); ceil = int(open(cp).read().strip()) if os.path.exists(cp) else 0
        row("C5.2", "旧形式 #N の数が、天井（legacy_ceiling.txt）以下", rr["legacy"] <= ceil, f"head {rr['legacy']}、天井 {ceil}")
        t = sh([sys.executable, os.path.join(head, "cscl/bootstrap/refs/test_check_refs.py")], head)
        row("C5.3", "参照の検査の変異検査（test_check_refs.py）が合格", t.returncode == 0, ((t.stdout + t.stderr).strip().splitlines() or [""])[-1][:80])
    cl = os.path.join(head, "experiments/trichotomy/classify.py")   # C6.1 ライブラリのすべての領域が、目的・規範・記憶のどれか 1 つの柱に割り当てられている（ADR 0017 の全域性）
    if os.path.exists(cl):
        x = sh([sys.executable, cl, "--json"], head)
        try: cc = json.loads(x.stdout)
        except Exception: cc = {"unmapped": ["出力を読めない"], "total": {}}
        t = cc["total"]
        tc = sh([sys.executable, os.path.join(head, "experiments/trichotomy/test_classify.py")], head)
        row("C6.1", "ライブラリのすべての領域が、目的・規範・記憶のどれか 1 つの柱に割り当てられている（ADR 0017 の全域性。未割り当ての領域を足すと検出する変異検査つき）", not cc["unmapped"] and tc.returncode == 0, f"未割り当て {cc['unmapped']}、ノード 目的 {t.get('目的', [0,0,0])[1]}・規範 {t.get('規範', [0,0,0])[1]}・記憶 {t.get('記憶', [0,0,0])[1]}")
    print("| 検査 | 内容 | 結果 | 詳細 |\n|---|---|---|---|")
    for x in rows: print(f"| {x['検査']} | {x['内容']} | {x['結果']} | {x['詳細']} |")
    if a.json: json.dump({"head": mh, "base": mb, "rows": rows}, open(a.json, "w"), ensure_ascii=False, indent=1)
    shutil.rmtree(tmp, ignore_errors=True)
    fail = any(x["結果"] == "FAIL" for x in rows)
    if not fail:   # 全部合格した版を記録する（Stop フックが、作業ツリーが変わったターンの終わりに調べる）
        try:
            log = os.path.join(os.environ.get("CSCL_MEMORY_DIR") or os.path.expanduser("~/.claude/projects/-home-user-CSCL/memory"), "exit_checks.log")
            os.makedirs(os.path.dirname(log), exist_ok=True)
            th = subprocess.run([sys.executable, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../canon/tree_hash.py"), head], capture_output=True, text=True).stdout.strip()
            open(log, "a").write(f"time={int(time.time())} tree={th}\n")
        except Exception:
            pass
    return 1 if fail else 0
sys.exit(main())
