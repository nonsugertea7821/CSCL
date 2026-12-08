"""実験A（README.md の手順）。使い方: python run.py <nltk_data のディレクトリ> <出力ディレクトリ>"""
import collections
import glob
import json
import random
import sys
from pathlib import Path

import nltk
import yaml

DATA = Path(sys.argv[1]).resolve()
OUT = Path(sys.argv[2]).resolve()
OUT.mkdir(parents=True, exist_ok=True)
nltk.data.path.insert(0, str(DATA))
from nltk.corpus import wordnet as wn  # noqa: E402

REPO = Path(__file__).resolve().parents[2]
rng = random.Random(0)


def bucket(x, edges):
    for e in edges:
        if x <= e:
            return str(e)
    return f"{edges[-1]+1}+"


def up_dist(s):
    """synset から、上位語をたどって届く synset と、その最短の段数。"""
    dist = {s: 0}
    frontier = [s]
    while frontier:
        nxt = []
        for x in frontier:
            for h in x.hypernyms() + x.instance_hypernyms():
                if h not in dist:
                    dist[h] = dist[x] + 1
                    nxt.append(h)
        frontier = nxt
    return dist


def pair_stat(a, b, cache):
    da = cache.setdefault(a, up_dist(a))
    db = cache.setdefault(b, up_dist(b))
    common = set(da) & set(db)
    if not common:
        return None
    best = min(common, key=lambda c: (max(da[c], db[c]), da[c] + db[c]))
    return max(da[best], db[best]), best.min_depth()


def lemmas_of(lang, pos):
    out = collections.defaultdict(set)
    for s in wn.all_synsets(pos):
        for l in s.lemma_names(lang):
            out[l.replace("_", " ") if lang == "eng" else l].add(s)
    return out


results, examples = {}, {}
for lang in ("eng", "jpn"):
    for pos in ("n", "v"):
        lem = lemmas_of(lang, pos)
        poly = {l: sorted(ss, key=lambda s: s.name()) for l, ss in lem.items() if len(ss) >= 2}
        cache = {}
        n_sense = collections.Counter(bucket(len(ss), [1, 2, 3, 5]) for ss in lem.values())
        dd, ld, pairs, ref = collections.Counter(), collections.Counter(), 0, 0
        far = []
        for l, ss in poly.items():
            for i in range(len(ss)):
                for j in range(i + 1, len(ss)):
                    pairs += 1
                    st = pair_stat(ss[i], ss[j], cache)
                    if st is None:
                        dd["none"] += 1
                        ld["none"] += 1
                        far.append((l, ss[i].name(), ss[j].name(), None, None))
                        continue
                    d, depth = st
                    dd[bucket(d, [0, 1, 2, 3, 4])] += 1
                    ld[bucket(depth, [1, 2, 3, 4])] += 1
                    if d <= 3 and depth >= 3:
                        ref += 1
                    if d >= 4:
                        far.append((l, ss[i].name(), ss[j].name(), d, depth))
        key = f"{lang}.{pos}"
        results[key] = {
            "lemmas": len(lem), "polysemous_lemmas": len(poly),
            "polysemous_share": round(len(poly) / max(1, len(lem)), 4),
            "senses_per_lemma": dict(n_sense), "pairs": pairs,
            "hypernym_steps": dict(dd), "lch_depth": dict(ld),
            "ref_steps_le3_and_depth_ge3_share": round(ref / max(1, pairs), 4),
        }
        examples[key] = rng.sample(far, min(20, len(far)))
        print(key, results[key]["lemmas"], results[key]["polysemous_lemmas"], pairs, flush=True)

# 4. CSCL の表示語の照合（日本語 WordNet、完全一致）
disp = []
for f in sorted(glob.glob(str(REPO / "cscl/library/*/*.yaml"))):
    d = yaml.safe_load(open(f, encoding="utf-8"))
    for k, v in (d.get("nodes") or {}).items():
        if isinstance(v, dict) and "display" in v:
            disp.append((d["domain"], k, v["display"]))
jp = collections.defaultdict(set)
for pos in ("n", "v", "a", "r"):
    for s in wn.all_synsets(pos):
        for l in s.lemma_names("jpn"):
            jp[l].add(s.name())
hit = [(dm, k, w, len(jp[w])) for dm, k, w in disp if w in jp]
miss = [(dm, k, w) for dm, k, w in disp if w not in jp]
results["cscl_display"] = {
    "display_words": len(disp), "found": len(hit), "not_found": len(miss),
    "found_share": round(len(hit) / max(1, len(disp)), 4),
    "senses_of_found": dict(collections.Counter(bucket(n, [1, 2, 3, 5]) for *_, n in hit)),
}
examples["cscl_found"] = hit
examples["cscl_not_found_sample"] = rng.sample(miss, min(20, len(miss)))

(OUT / "results.json").write_text(json.dumps({"results": results, "examples": examples}, ensure_ascii=False, indent=1), encoding="utf-8")
print(json.dumps(results["cscl_display"], ensure_ascii=False))
