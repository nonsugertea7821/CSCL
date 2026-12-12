"""ADR の否定形で終わる文を検出する（docs/adr/README.md の取り決め。限界の欄も対象）。
使い方: python3 check_adr_negation.py FILE...    （1 件でもあれば終了コード 1）
文の終わり: 「。」・表のセルの終わり・箇条書きの行の終わり。終わりが否定形（ない・ず・ぬ・ません・なく・無い・未〜・不〜）なら検出する。
否定形の検出は、正規表現による近似。偽陽性・偽陰性がありうる。人が結果を読む。"""
import re, sys

NEG_END = re.compile(r"(ない|なかっ?た?|ません|ませんでした|せず|できず|ず|ぬ|なく|無い|ありえ(?:ない)?|ずに)$")
NEG_PREFIX_END = re.compile(r"(?:^|[^ぁ-んァ-ン一-龥])(?:未|不)[ぁ-んァ-ン一-龥A-Za-z0-9_]{0,4}$")
CLOSERS = "）)」』`*】 　"


def fragments(line):
    s = line.strip()
    if s.startswith("|"):
        cells = [c for c in s.strip("|").split("|")]
        for c in cells:
            yield from sentences(c)
    else:
        yield from sentences(s)


def sentences(text):
    for part in re.split(r"。|(?<=[:：])\s*$", text):
        t = part.strip().rstrip(CLOSERS)
        if t:
            yield t


def check_text(text):
    hits, in_code = [], False
    for i, line in enumerate(text.split("\n"), 1):
        if line.strip().startswith("```"):
            in_code = not in_code
            continue
        if in_code or line.startswith("#") or re.match(r"^\|[-| :]+\|$", line.strip()):
            continue
        for frag in fragments(line):
            if NEG_END.search(frag) or NEG_PREFIX_END.search(frag):
                hits.append((i, frag[-60:]))
    return hits


def main(argv):
    bad = 0
    for p in argv[1:]:
        hits = check_text(open(p, encoding="utf-8").read())
        print(f"{p}: 否定形で終わる文 {len(hits)} 件")
        for i, t in hits:
            print(f"  {i}: …{t}")
        bad += len(hits)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
