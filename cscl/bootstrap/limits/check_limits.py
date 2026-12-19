"""結論が出た実験の issue の「限界」の欄を検査する（CLAUDE.md「結論が出た実験の定義」）。

何のための検査か:
  限界を現在の課題として書くのは、「限界でない、こうすれば可能」という方法を見落とさないため。
  Lean で証明するのは、それが本当に限界か、構成で越えられるかを確かめるため。
  報酬は、突破口を見つけること。この検査は、そのための形の最低条件（肯定形で書く、確かめる先の issue R を持つ）だけを見る。
  合格は、限界の中身が正しいことも、突破口を探したことも示さない。合格のあとに、次の 3 点を人と自分で確かめる（出力の末尾にも出す）。
    1. 実行すれば消える限界（世界を作れば当たる、など）を置いていないか。解消法が分かっているなら、実行して解消する。
    2. Lean の命題として書ける形（何の数が、どの値で止まるか）か。検査を通すためだけの文を置かない。
    3. R で、「限界でない、こうすれば可能」の構成を探したか。見つかったら、限界の文を、その結果の文に直す。

使い方:
  python3 check_limits.py FILE            # FILE（- なら標準入力）の「限界」の欄を検査する
  python3 check_limits.py --pr N          # PR N の本文と、すべてのコメントの「限界」の欄を検査する（結果を PR に書いた issue 用）
  python3 check_limits.py --issue N       # issue N の本文と、すべてのコメントの「限界」の欄を検査する（gh api を使う）
「限界」の欄: 行頭の `**限界**:`（または `## 限界`、`- 限界:`）から、次の太字の見出し（`**…**:`）か `## ` の行、`---`、または中身が始まったあとの最初の空行の前まで。
1文（「。」まで）が1つの限界。次の形だけが合格（R は参照。上の REF）:
  〇〇が限界であることを R で Lean を用いて証明した。   または   〇〇が限界であることを R で Lean を用いて証明する。
否定形（〜しない、〜ない、〜ず、未〜、不〜 など）を含む文は、否定形として落とす。否定形でなくても、上の形でない文は、形の違反として落とす。
否定形の検出は、正規表現による近似（形態素解析ではない）。偽陽性・偽陰性がありうる。人が結果を読む。"""
import json, re, subprocess, sys

# 参照 R（ADR 0016）: pin:<commit 12 文字>:<パス>[#<定理名>]（証明した結果の場所）、node:<記憶の記録の識別子>（証明する作業の記録）。#N は旧形式（旧リポジトリの issue。移行中）。
REF = r"(?:#\d+|node:[A-Za-z0-9_]+|pin:[0-9a-f]{12}:[^\s]+)"
OK_FORM = re.compile(r"^(?P<what>.+)が限界であることを\s*(?P<ref>" + REF + r")\s*で\s*Lean\s*を用いて(?P<tense>証明した|証明する)$")
NEGATIVE = [
    r"ない", r"なかっ", r"なく(?!なる)", r"ません", r"せず", r"できず", r"ず[、。]", r"ずに", r"未[測検確試登決定判]", r"不[足明可能確]",
    r"でな[いく]", r"無い", r"ありえ",
]
NEG_RE = re.compile("|".join(NEGATIVE))

# 状態ごとの、次にすること（出力に添える）。状態の名前（合格・否定形・形の違反）は、判定の値で、test_limits.py が読む。
HINT = {
    "合格": "形の最低条件を満たした。限界が本当に限界かは、まだ示されていない。下の 3 点を確かめる。",
    "否定形": "否定形は、何が限界なのかを隠す。限界は消さず、肯定形に書き直す（〇〇に、限界の対象を肯定形で書く。例: 「軸を使うノードがないこと」でなく「軸を使うノードの数」）。確かめていないことがあるなら、確かめる issue を作り、その番号を R にする。",
    "形の違反": "限界の文は、「〇〇が限界であることを R で Lean を用いて証明した/する。」の形。R は、証明した結果の場所（pin:<commit 12 文字>:<パス>[#<定理名>]）、または、証明する作業の記録（node:<記憶の記録の識別子>。種類は m_open）。R で、その限界を越える構成を探し、本当に限界かを Lean で確かめる。文の形に合わせる前に、R で何を探すかを決める。",
}
REMINDER = [
    "実行すれば消える限界（世界を作れば当たる、など）ではないか。解消法が分かっているなら、実行して解消する（欄に残すのは、作業の回避）。",
    "Lean の命題として書ける形（何の数が、どの値で止まるか）か。検査を通すためだけの文を置かない。",
    "R で、「限界でない、こうすれば可能」の構成を探したか。見つかったら、限界の文を、その結果の文に直す。",
]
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
            rows.append({"text": s, "status": "合格", "ref": m.group("ref")})
        elif neg:
            rows.append({"text": s, "status": "否定形", "found": neg})
        else:
            rows.append({"text": s, "status": "形の違反（〇〇が限界であることを R で Lean を用いて証明した/する、の形でない）"})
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
    bad, seen, any_section = 0, set(), False
    for k, r in res.items():
        print(k, "限界の欄:", "あり" if r["has_limit_section"] else "なし", "合格" if r["ok"] else "不合格")
        any_section |= r["has_limit_section"]
        for row in r["limits"]:
            print("  -", row["status"].split("（")[0], "|", row["text"][:100], row.get("found", ""))
            bad += row["status"] != "合格"
            seen.add(row["status"].split("（")[0])
    for st in ("否定形", "形の違反"):
        if st in seen:
            print(f"[{st}] {HINT[st]}")
    if any_section:
        print(f"[確かめること] {HINT['合格'] if not bad else '形を直したあとも、下の 3 点を確かめる。'}")
        for i, t in enumerate(REMINDER, 1):
            print(f"  {i}. {t}")
    else:
        print("限界の欄なし。確かめていないことがあるなら、限界の欄に書き、確かめる issue R を作る（限界を書かないと、「こうすれば可能」を見落とす）。")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
