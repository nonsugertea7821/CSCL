#!/usr/bin/env python3
"""各ターンの最初に、目的・規範・記憶を参照し、参照の記録を残す。受け入れ条件（人の原文、2026-12-19）の検査。
  turn_ref.py                     カノンと、記憶のキーの一覧を表示し、参照をログに 1 行足す
  turn_ref.py --brief             カノンと報告の状態だけを表示し、参照をログに 1 行足す（毎ターンのフックが使う）
  turn_ref.py --check             受け入れ条件の検査（終了コード 0 = 条件を満たす）
  turn_ref.py --ack "理由"        カノンの今の版を、人に報告した版にする（人へ報告したあとに実行する）
  --session ID                    参照の記録に、セッションの識別子を付ける。--check と併せると、そのセッションの参照を調べる
  --since 秒                      --check と併せると、この時刻（UNIX 秒）以降の参照を調べる
カノン = 記憶の層（cscl/toolchain/memory/memory.yaml）の、種類が m_canon の記録（目的・規範・記憶についての人の原文）と、根。
ハッシュの対象 = 目的と規範の定義。experiments/acceptance_def/explain_all.py が、各層の法則を表示語なしで書き出した文のうち、1（記述）〜4（規範）の節（5 の記憶と、6 の粗い観測は含めない）。人の原文は対象にしない。
受け入れ条件（人の原文）: 「今後全てのターンで目的・規範・記憶を何らかの方法で参照しており、目的と規範に私の知らない変更が無いこと」
状態の置き場: 環境変数 CSCL_MEMORY_DIR、なければ ~/.claude/projects/-home-user-CSCL/memory（人に報告した版 turn_ack.json と、参照のログ turn_refs.log）。
"""
import hashlib, json, os, subprocess, sys, time
from pathlib import Path
import yaml

ROOT = Path(__file__).resolve().parents[3]
MEM = Path(os.environ.get("CSCL_MEMORY_DIR") or Path.home() / ".claude/projects/-home-user-CSCL/memory")
LOG, ACK = MEM / "turn_refs.log", MEM / "turn_ack.json"


def arg(name, default=None):
    return sys.argv[sys.argv.index(name) + 1] if name in sys.argv and sys.argv.index(name) + 1 < len(sys.argv) else default


def load():
    return yaml.safe_load(open(ROOT / "cscl/toolchain/memory/memory.yaml", encoding="utf-8"))


def canon_hash(D=None):
    """目的と規範の定義（explain_all.py の出力の 1〜4 の節）のハッシュ。"""
    out = subprocess.run([sys.executable, str(ROOT / "experiments/acceptance_def/explain_all.py"), "--stdout"], cwd=ROOT, capture_output=True, text=True, check=True).stdout
    sec = out[out.index("## 1 "):out.index("## 5 ")]
    return hashlib.sha256(sec.encode()).hexdigest()[:12]


def canon_ids(D):
    return [k for k, v in D["individuals"].items() if str(v.get("is", "")).split(".")[-1] in ("m_canon", "m_index")] + ["mem_r_root"]


def parse(line):
    """ログの 1 行: 時刻 canon=… acked=… [session=…] [at=秒]"""
    f = dict(p.split("=", 1) for p in line.split()[1:] if "=" in p)
    return line.split()[0], f


def main():
    MEM.mkdir(parents=True, exist_ok=True)
    D = load(); h = canon_hash(D)
    ack = json.loads(ACK.read_text()) if ACK.exists() else {}
    lines = LOG.read_text().splitlines() if LOG.exists() else []
    if "--ack" in sys.argv:
        ack = {"hash": h, "at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), "reason": arg("--ack")}
        ACK.write_text(json.dumps(ack, ensure_ascii=False)); print("報告した版を更新:", ack); return
    defined = bool(ack)   # 報告した版が無いあいだは、人との合意が済んでいない。ハッシュの検査をしない（人の指示 2026-12-19: 定義するまでハッシュは不要）
    unreported = defined and ack.get("hash") != h
    sid, since = arg("--session"), arg("--since")
    if "--check" in sys.argv:
        mine = [parse(l)[1] for l in lines]
        if sid: mine = [f for f in mine if f.get("session") == sid]
        if since: mine = [f for f in mine if float(f.get("at", 0)) >= float(since)]
        ok = bool(mine) and not unreported
        print(f"参照の記録 {len(mine)} 件（全体 {len(lines)} 件）/ カノン {h} / 報告した版 {ack.get('hash')}")
        print("目的・規範のカノン: " + ("報告済み（ハッシュを検査）" if defined else "人への報告が未了（ハッシュの検査なし）"))
        print("受け入れ条件:", "満たす" if ok else "満たさない（" + ("このターンの参照の記録なし " if not mine else "") + ("目的・規範のカノンに、人へ報告していない変更あり。報告してから --ack " if unreported else "") + "）")
        sys.exit(0 if ok else 1)
    I = D["individuals"]
    print("【目的・規範・記憶のカノン（種類が m_canon の記録と、根）】")
    refs = {}
    for f in D.get("facts", []):
        if isinstance(f, dict) and str(f.get("is", "")).split(".")[-1] == "v_refer":
            refs.setdefault(f.get("from"), []).append(f.get("to"))
    for k in canon_ids(D):
        print(f"- {I[k]['is']}\t{k}\t参照先: {', '.join(map(str, refs.get(k, [])))}")
    print("  定義（表示語なしの書き出し）: CLAUDE.md の生成区画。生成元は experiments/acceptance_def/explain_all.py --stdout")
    if "--brief" not in sys.argv:
        print("\n【記憶のキー（入口: 畳まれていない記録。他は recall.py KEY・about で引く）】")
        folded = {f["to"] for f in D["facts"] if isinstance(f, dict) and str(f.get("is", "")).split(".")[-1] == "v_fold"}
        for k, v in I.items():
            if str(v.get("is", "")).split(".")[-1].startswith("m_") and k not in folded:
                print(f"  {v['is']}\t{k}")
    with LOG.open("a") as f:
        f.write(f"{time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())} canon={h} acked={ack.get('hash')}" + (f" session={sid}" if sid else "") + f" at={time.time():.0f}\n")
    print(f"\nカノン {h} / 報告した版 {ack.get('hash')}" + ("  ★未報告の変更（人に報告してから --ack）" if unreported else "  （変更なし）"))


if __name__ == "__main__":
    main()
