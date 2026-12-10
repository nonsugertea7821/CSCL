import contextlib, io, json, random, sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(HERE), str(ROOT / "cscl/bootstrap/runtime"), str(ROOT / "cscl/bootstrap/type_checker")]
import sim
with contextlib.redirect_stdout(io.StringIO()):
    import runtime as rt
    from type_checker import Ontology, load, merge_domain, register_domains, root_name

N = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
UN = sim.UNST
RELS = {"exists": 1, "refer": 2, "depend": 2, "part": 2, "after": 2, "involve": 2}
O = load(root_name())
for _, name in register_domains(O):
    merge_domain(name, O)
T = Ontology(O)


def rd(rng): return rng.choice([True, False, UN])


def atom_dict(r, rel, args):
    d = {"is": rel, "from": args[0]}
    if len(args) > 1: d["to"] = args[1]
    if r is UN or r == UN: d["neg"] = True
    elif r is False: d["val"] = {"truth": False}
    return d


def gen(seed):
    rng = random.Random(seed)
    inds = [f"i{k}" for k in range(rng.randint(2, 4))]
    verbs = []
    for v in range(rng.randint(1, 3)):
        use_new = rng.random() < 0.5
        poss = ["from", "to"] + (["new"] if use_new else [])
        def atoms(lo, hi):
            out = []
            for _ in range(rng.randint(lo, hi)):
                rel = rng.choice(list(RELS))
                args = tuple(rng.choice(poss) for _ in range(RELS[rel]))
                out.append((rd(rng), rel, args))
            return out
        pre, post = atoms(0, 2), atoms(1, 2)
        used = {a for _, _, args in pre + post for a in args}
        if use_new and "new" not in used:
            post.append((True, "exists", ("new",)))   # new を使う動詞は、new を文に使う（本体は文に出るときだけ new を束縛する）
        if not use_new:
            poss = ["from", "to"]
        verbs.append((f"tmp.v{v}", poss, pre, post))
    facts = {}
    for _ in range(rng.randint(0, 5)):
        rel = rng.choice(list(RELS))
        facts[(rel, tuple(rng.choice(inds) for _ in range(RELS[rel])))] = rng.choice([True, False])
    return rng, inds, verbs, facts


def runtime_machine(inds, verbs, facts):
    for vid, poss, pre, post in verbs:
        T.N[vid] = {"display": vid, "extends": "ontology.occurrent", "from": "ontology.continuant", "to": "ontology.continuant",
                    "pre": [atom_dict(r, rel, args) for r, rel, args in pre], "post": [atom_dict(r, rel, args) for r, rel, args in post]}
    run = {"individuals": {i: {"is": "continuant"} for i in inds},
           "facts": [atom_dict(v, rel, args) for (rel, args), v in facts.items()]}
    return rt.Machine(T, run, "diff", "closed_world")


def sim_verbs(verbs):
    return [sim.Verb(vid, poss, pre, post) for vid, poss, pre, post in verbs]


def changes(v, b, st):
    return not all(st.holds(r, rel, tuple(b[a] for a in args)) for r, rel, args in v.post)


def key_of(vid, b, poss): return (vid, tuple(b[p] for p in poss))


stats = dict(worlds=0, c1_match=0, c1_diff=0, c2_steps=0, c2_diff=0, c3_reject=0, c3_diff=0, c4_halt_match=0, c4_diff=0, law_errors=0,
             enabled_total=0, applicable_total=0)
examples = []


def note(kind, seed, extra):
    if len(examples) < 20:
        examples.append({"kind": kind, "seed": seed, **extra})


for seed in range(N):
    rng, inds, verbs, facts = gen(seed)
    m = runtime_machine(inds, verbs, facts)
    st = sim.State({k: v for k, v in facts.items()}, inds)
    sv = sim_verbs(verbs)
    pos = {vid: poss for vid, poss, _, _ in verbs}
    stats["worlds"] += 1
    for step in range(6):
        # 1. 当てはまる束縛の集合
        app = {key_of(vid, b, pos[vid]) for vid, b in m.applicable() if vid in pos}
        en_all = [(v, b) for v, b in sim.enabled(sv, st)]
        en = {key_of(v.name, b, pos[v.name]) for v, b in en_all if changes(v, b, st)}
        stats["applicable_total"] += len(app); stats["enabled_total"] += len(en)
        if app == en: stats["c1_match"] += 1
        else:
            stats["c1_diff"] += 1
            note("applicable", seed, {"step": step, "only_runtime": sorted(map(str, app - en))[:3], "only_sim": sorted(map(str, en - app))[:3], "facts": {f"{k}": v for k, v in st.facts.items()}})
        # 4. 停止
        if (not app) == (not en): stats["c4_halt_match"] += 1
        else: stats["c4_diff"] += 1
        # 3. 拒否: sim で enabled でない束縛を1つ選んで本体に渡す
        en_keys = {key_of(v.name, b, pos[v.name]) for v, b in en_all}
        v0 = rng.choice(sv); b0 = dict(zip(pos[v0.name], rng.choices(inds, k=len(pos[v0.name]))))
        if len(set(b0.values())) == len(b0) and key_of(v0.name, b0, pos[v0.name]) not in en_keys:
            mm = runtime_machine(inds, verbs, st.facts)
            mm.step(v0.name, b0, "reject")
            pre_err = any("成り立っていない" in e for e in mm.errors)
            stats["c3_reject"] += 1
            if not pre_err:
                stats["c3_diff"] += 1
                note("reject", seed, {"binding": [v0.name, b0], "errors": mm.errors[:2]})
        # 2. 歩み
        if not en_all: break
        v, b = rng.choice(en_all)
        before = len(m.errors)
        m.step(v.name, dict(b), f"s{step}")
        sim.apply(v, b, st)
        stats["law_errors"] += len(m.errors) - before
        stats["c2_steps"] += 1
        if m.facts != st.facts:
            stats["c2_diff"] += 1
            note("step", seed, {"step": step, "binding": [v.name, b], "runtime": {str(k): x for k, x in m.facts.items()}, "sim": {str(k): x for k, x in st.facts.items()}})
            break
    for vid, *_ in verbs: T.N.pop(vid, None)

out = {"stats": stats, "examples": examples}
(HERE / "results").mkdir(exist_ok=True)
(HERE / "results" / "summary.json").write_text(json.dumps(out, ensure_ascii=False, indent=1))
print(json.dumps(stats, ensure_ascii=False, indent=1))
for e in examples[:5]: print(e)
