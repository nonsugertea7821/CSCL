"""ADR の否定形で終わる文を検出する（docs/adr/README.md の取り決め。限界の欄も対象）。
何のための検査か: 否定形の文は、何が成り立つのか（何が限界なのか）を隠す。限界を現在の課題として書くのは、「限界でない、こうすれば可能」という方法を見落とさないため。
検出されたら、文を消さず、成り立つことを肯定形で書き直す。限界の欄なら、「〇〇が限界であることを #XX で Lean を用いて証明する。」の形で、〇〇に限界を肯定形で書く。
確かめていないことがあるなら、確かめる issue を作り、その番号を #XX にする（限界は消さない。消すのは否定形）。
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
    if bad:
        print("否定形は、何が成り立つかを隠す。文を消さず、成り立つことを肯定形で書き直す。限界なら、「〇〇が限界であることを #XX で Lean を用いて証明する。」の形（〇〇は肯定形。確かめていないことは、確かめる issue を #XX にする）。")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
