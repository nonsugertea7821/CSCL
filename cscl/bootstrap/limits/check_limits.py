"""結論が出た実験の issue の「限界」の欄を検査する（CLAUDE.md「結論が出た実験の定義」）。
使い方:
  python3 check_limits.py FILE            # FILE（- なら標準入力）の「限界」の欄を検査する
  python3 check_limits.py --pr N          # PR N の本文と、すべてのコメントの「限界」の欄を検査する（結果を PR に書いた issue 用）
  python3 check_limits.py --issue N       # issue N の本文と、すべてのコメントの「限界」の欄を検査する（gh api を使う）
「限界」の欄: 行頭の `**限界**:`（または `## 限界`、`- 限界:`）から、次の太字の見出し（`**…**:`）か `## ` の行、`---`、または中身が始まったあとの最初の空行の前まで。
1文（「。」まで）が1つの限界。次の形だけが合格:
  〇〇が限界であることを #XX で Lean を用いて証明した。   または   〇〇が限界であることを #XX で Lean を用いて証明する。
否定形（〜しない、〜ない、〜ず、未〜、不〜 など）を含む文は、否定形として落とす。否定形でなくても、上の形でない文は、形の違反として落とす。
否定形の検出は、正規表現による近似（形態素解析ではない）。偽陽性・偽陰性がありうる。人が結果を読む。"""
import json, re, subprocess, sys

OK_FORM = re.compile(r"^(?P<what>.+)が限界であることを\s*#(?P<issue>\d+)\s*で\s*Lean\s*を用いて(?P<tense>証明した|証明する)$")
NEGATIVE = [
    r"ない", r"なかっ", r"なく(?!なる)", r"ません", r"せず", r"できず", r"ず[、。]", r"ずに", r"未[測検確試登決定判]", r"不[足明可能確]",
    r"でな[いく]", r"無い", r"ありえ",
]
NEG_RE = re.compile("|".join(NEGATIVE))
HEAD_RE = re.compile(r"^(\*\*限界[^*]*\*\*[:：]?|#{1,6}\s*限界[^\n]*$|[-*・]\s*限界[:：]|限界[:：])")
NEXT_RE = re.compile(r"^(\*\*[^*]+\*\*[:：]|#{1,6}\s)")


def limit_section(text):
    """「限界」の欄の本文（見出しの同じ行の続きを含む）を返す。無ければ None。
    見出しが箇条書きの `- 限界:` のとき、欄は、その行の続きと、字下げした続きの行まで（次の箇条書きの行で終わる）。"""
    lines, out, inside, bullet = text.splitlines(), [], False, False
    for raw in lines:
        s = raw.strip()
        if not inside:
            m = HEAD_RE.match(s)
            if m:
                inside = True; bullet = bool(re.match(r"[-*・]\s*限界[:：]", s))
                rest = s[m.end():].strip()
                if rest: out.append(rest)
        else:
            if NEXT_RE.match(s) or s.startswith("---"):
                break
            if bullet and not raw.startswith((" ", "\t")):
                break
            if not s and out:   # 欄の中身が始まったあとの空行で、欄は終わる
                break
            if s: out.append(s)
    return "\n".join(out) if inside else None


def sentences(section):
    items = []
    for ln in section.splitlines():
        ln = re.sub(r"^[-*・]\s*", "", ln.strip())
        for s in re.split(r"(?<=。)", ln):
            s = s.strip()
            if s: items.append(s)
    return items


def check_text(text):
    sec = limit_section(text)
    if sec is None:
        return {"has_limit_section": False, "limits": [], "ok": True}
    rows = []
    for s in sentences(sec):
        body = s.rstrip("。")
        m = OK_FORM.match(body)
        neg = sorted({x.group(0) for x in NEG_RE.finditer(s)})
        if m and not neg:
            rows.append({"text": s, "status": "合格", "issue": int(m.group("issue"))})
        elif neg:
            rows.append({"text": s, "status": "否定形", "found": neg})
        else:
            rows.append({"text": s, "status": "形の違反（〇〇が限界であることを #XX で Lean を用いて証明した/する、の形でない）"})
    return {"has_limit_section": True, "limits": rows, "ok": all(r["status"] == "合格" for r in rows)}


def gh_json(path):
    p = subprocess.run(["gh", "api", path, "--paginate"], capture_output=True, text=True)
    if p.returncode: raise SystemExit(p.stderr)
    return json.loads(p.stdout) if p.stdout.strip().startswith("[") else json.loads("[" + p.stdout.replace("}{", "},{") + "]")


def main(argv):
    if len(argv) == 3 and argv[1] in ("--issue", "--pr"):
        n = argv[2]
        kind = "issues" if argv[1] == "--issue" else "pulls"
        body = subprocess.run(["gh", "api", f"repos/{{owner}}/{{repo}}/{kind}/{n}", "--jq", ".body"], capture_output=True, text=True).stdout
        res = {"body": check_text(body)}
        for c in gh_json(f"repos/{{owner}}/{{repo}}/issues/{n}/comments?per_page=100"):
            r = check_text(c["body"])
            if r["has_limit_section"]: res[c["html_url"]] = r
    elif len(argv) == 2:
        res = {argv[1]: check_text(sys.stdin.read() if argv[1] == "-" else open(argv[1], encoding="utf-8").read())}
    else:
        print(__doc__); return 2
    bad = 0
    for k, r in res.items():
        print(k, "限界の欄:", "あり" if r["has_limit_section"] else "なし", "合格" if r["ok"] else "不合格")
        for row in r["limits"]:
            print("  -", row["status"], "|", row["text"][:100], row.get("found", ""))
            bad += row["status"] != "合格"
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
