#!/usr/bin/env python3
"""参照の検査（ADR 0016）。文書・コード・記憶の中の参照 R が、リポジトリの内容だけから一意に解決できるかを調べる。
参照の形（種類:識別子）:
  pin:<commit の先頭 12 文字>:<パス>[#<定理名>]   commit が HEAD の祖先で、その木にパスのファイルがあり、定理名があればファイルの中に 1 つだけある。
  node:<記憶の記録の識別子>                      cscl/toolchain/memory/memory.yaml の個体にある。
  #N（旧形式。旧リポジトリの issue）               解決できない。数えて、天井（legacy_ceiling.txt）を超えないことを検査する。移行が進むたびに天井を下げる。
使い方: python3 check_refs.py [--root DIR] [--json]    DIR の木（既定は、このファイルのあるリポジトリ）を調べる。終了コード 0 = pin・node がすべて解決
        python3 check_refs.py --legacy-count             旧形式 #N の数だけを標準出力へ"""
import json, os, re, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
PIN = re.compile(r"pin:([0-9a-f]{12}):([^\s`#)）、。」\]】,;]+)(?:#([A-Za-z0-9_.']+))?")
NODE = re.compile(r"node:([A-Za-z0-9_]+)")
LEGACY = re.compile(r"(?<![&\w/])#(\d{1,4})\b")
EXT = (".md", ".py", ".yaml", ".yml", ".lean", ".txt")
SKIP_DIRS = {".git", "archive", ".cache", "__pycache__"}
SKIP_FILES = {"check_refs.py", "refs_4ea4010.json"}


def files(root):
    for dp, dn, fn in os.walk(root):
        dn[:] = [d for d in dn if d not in SKIP_DIRS]
        for f in fn:
            if f.endswith(EXT) and f not in SKIP_FILES and not f.startswith("test_"):
                yield Path(dp) / f


def git(root, *a):
    return subprocess.run(["git", *a], cwd=root, capture_output=True, text=True)


def memory_ids(root):
    import yaml
    p = Path(root) / "cscl/toolchain/memory/memory.yaml"
    if not p.exists():
        return set()
    return set((yaml.safe_load(open(p, encoding="utf-8")) or {}).get("individuals") or {})


def scan(root):
    root = Path(root)
    ids = memory_ids(root)
    has_git = git(root, "rev-parse", "--git-dir").returncode == 0
    pins, nodes, legacy, bad, changed = 0, 0, 0, [], []
    for f in files(root):
        rel = str(f.relative_to(root))
        for i, line in enumerate(f.read_text(encoding="utf-8", errors="replace").splitlines(), 1):
            legacy += len(LEGACY.findall(line))
            for m in NODE.finditer(line):
                nodes += 1
                if m.group(1) not in ids:
                    bad.append(f"{rel}:{i} node:{m.group(1)} が、記憶の個体に無い")
            for m in PIN.finditer(line):
                pins += 1
                c12, path, name = m.groups()
                where = f"{rel}:{i} pin:{c12}:{path}" + (f"#{name}" if name else "")
                if not has_git:
                    bad.append(f"{where}: git の履歴が無い木では解決できない"); continue
                full = git(root, "rev-parse", "--verify", "-q", f"{c12}^{{commit}}").stdout.strip()
                if not full:
                    bad.append(f"{where}: commit が見つからない"); continue
                if git(root, "merge-base", "--is-ancestor", full, "HEAD").returncode != 0:
                    bad.append(f"{where}: commit が HEAD の祖先でない"); continue
                blob = git(root, "rev-parse", "--verify", "-q", f"{full}:{path}").stdout.strip()
                if not blob:
                    bad.append(f"{where}: その commit の木にパスのファイルが無い"); continue
                if name:
                    txt = git(root, "cat-file", "-p", blob).stdout
                    n = len(re.findall(rf"^(?:theorem|lemma)\s+{re.escape(name)}\b", txt, re.M))
                    if n != 1:
                        bad.append(f"{where}: 定理名の数が 1 でなく {n}"); continue
                if git(root, "rev-parse", "--verify", "-q", f"HEAD:{path}").stdout.strip() != blob:
                    changed.append(where)
    return {"pin": pins, "node": nodes, "legacy": legacy, "unresolved": bad, "changed": changed}


def main(argv):
    root = Path(argv[argv.index("--root") + 1]) if "--root" in argv else HERE.parents[2]
    r = scan(root)
    if "--legacy-count" in argv:
        print(r["legacy"]); return 0
    if "--json" in argv:
        print(json.dumps(r, ensure_ascii=False)); return 1 if r["unresolved"] else 0
    print(f"参照: pin {r['pin']}、node {r['node']}、旧形式 #N {r['legacy']}。解決しない {len(r['unresolved'])} 件、参照先が変わった {len(r['changed'])} 件")
    for b in r["unresolved"]: print("  解決しない:", b)
    for c in r["changed"][:10]: print("  参照先が変わった（警告）:", c)
    return 1 if r["unresolved"] else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
