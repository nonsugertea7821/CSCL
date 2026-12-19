#!/usr/bin/env python3
"""各ターンの最初に、目的・規範・記憶を参照し、参照の記録を残す。人を呼ぶ条件（2026-12-19）の検査。
  turn_ref.py                 目的・規範のカノンと、記憶のキーの一覧を表示し、参照をログに 1 行足す
  turn_ref.py --check         受け入れ条件の検査（終了コード 0 = 条件を満たす）
  turn_ref.py --ack "理由"    カノンの今の版を、人に報告した版にする（人へ報告したあとに実行する）
ハッシュの対象 = 記憶ドメインの記録 mem_q_obj（目的の発言）・mem_q_norm（規範の発言）・mem_r_root（根。人が確認済み）の本文。
受け入れ条件（人の原文）: 「今後全てのターンで目的・規範・記憶を何らかの方法で参照しており、目的と規範に私の知らない変更が無いこと」
"""
import hashlib, json, subprocess, sys, time
from pathlib import Path
import yaml

MEM = Path("/root/.claude/projects/-home-user-CSCL/memory")
LOG, ACK = MEM / "turn_refs.log", MEM / "turn_ack.json"
REPO = "/home/user/CSCL"
CANON = ["mem_q_obj", "mem_q_norm", "mem_r_root"]


def load():
    for ref in ("exp/acceptance-def", "origin/exp/acceptance-def", "exp/memory-domain", "origin/exp/memory-domain", "main"):
        r = subprocess.run(["git", "show", f"{ref}:cscl/library/memory/memory.yaml"], cwd=REPO, capture_output=True, text=True)
        if r.returncode == 0:
            return yaml.safe_load(r.stdout)
    raise SystemExit("memory.yaml が見つからない")


def canon_hash(D):
    t = json.dumps([[k, D["individuals"][k]["val"]["text"]] for k in CANON], ensure_ascii=False)
    return hashlib.sha256(t.encode()).hexdigest()[:12]


def main():
    D = load(); h = canon_hash(D)
    ack = json.loads(ACK.read_text()) if ACK.exists() else {}
    lines = LOG.read_text().splitlines() if LOG.exists() else []
    if "--ack" in sys.argv:
        ack = {"hash": h, "at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), "reason": sys.argv[sys.argv.index("--ack") + 1]}
        ACK.write_text(json.dumps(ack, ensure_ascii=False)); print("報告した版を更新:", ack); return
    defined = bool(ack)   # 報告した版が無いあいだは、目的・規範が CSCL で定義済みでない（人の指示 2026-12-19: 定義するまでハッシュは不要）。ハッシュの検査をしない
    unreported = defined and ack.get("hash") != h
    if "--check" in sys.argv:
        recent = bool(lines)
        print(f"参照の記録 {len(lines)} 件、最後 {lines[-1].split()[0] if lines else '-'} / カノン {h} / 報告した版 {ack.get('hash')}")
        ok = recent and not unreported
        print("目的・規範のカノン: " + ("定義済み（ハッシュを検査）" if defined else "CSCL で未定義（ハッシュの検査なし）"))
        print("受け入れ条件:", "満たす" if ok else "満たさない（" + ("参照の記録なし " if not recent else "") + ("未報告の変更あり" if unreported else "") + "）")
        sys.exit(0 if ok else 1)
    I = D["individuals"]
    print("【目的・規範・記憶のカノン（種類が m_canon の記録と、根）】")
    for k in [k for k, v in I.items() if str(v.get("is", "")).endswith("m_canon")] + ["mem_r_root"]:
        print(f"- {I[k]['display']}: {I[k]['val']['text']}")
    print("\n【記憶のキー】")
    for k, v in I.items():
        if str(v.get("is", "")).startswith("m_"):
            print(f"  {v['is']}\t{k}\t{v['display']}")
    with LOG.open("a") as f:
        f.write(f"{time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())} canon={h} acked={ack.get('hash')}\n")
    print(f"\nカノン {h} / 報告した版 {ack.get('hash')}" + ("  ★未報告の変更（人に報告してから --ack）" if unreported else "  （変更なし）"))


if __name__ == "__main__":
    main()
