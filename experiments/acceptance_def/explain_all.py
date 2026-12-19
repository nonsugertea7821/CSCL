#!/usr/bin/env python3
"""目的・規範・記憶・受け入れ条件の定義を、表示語を使わず、記号と基礎の関係だけで 1 つのファイルに書き出す。
法則は、各層のファイルの v_assume / v_derive / v_require から機械的に書き出す（手で書き換えない）。
関係は、記号の表にあるものは記号、ないものは識別子。変数は a, b, c, …。
使い方: python3 experiments/acceptance_def/explain_all.py   （リポジトリの根から。出力: results/explanation.md）"""
import sys
from pathlib import Path
import yaml

ROOT = Path(__file__).resolve().parents[2]
VAR = {f"var{i}": "abcdefghijklmnop"[i - 1] for i in range(1, 17)}
SYM = {  # 関係の識別子 → 記号。表にないものは識別子のまま
    "sig_class": "κ", "same": "=", "is": "∈", "fact_verb": "verb", "fact_from": "from", "fact_to": "to", "r_ind_kind": "kind",
    "int_r_obs": "≈", "int_r_named_by": "ν", "int_r_interp": "I", "int_r_named": "N",
    "x_r_before": "Bf", "x_r_after": "Af", "x_r_by": "By", "x_r_pre": "Pre", "x_r_pos": "Pos", "x_r_neg": "Neg", "x_r_in": "In", "x_r_want": "Wn",
    "x_r_holds": "H", "x_r_has_next": "Nx", "x_r_halted": "Ht",
    "refer": "ρ", "n_r_reach": "ρ*", "n_r_lt": "<", "n_succ": "succ", "n_r_never": "×", "n_r_ok": "ok",
    "mem_r_reach": "ρ*ᶠ", "ok_r_obs": "≈_K", "ok_r_interp": "I_K", "ok_r_ext": "E_K", "ok_r_syn": "S_K", "sig_class_r2": "κ_2", "syntax.v_refer": "refer", "v_refer": "refer",
}
LAYERS = [
    ("1 記述（目的の第 1 動詞）", "cscl/library/syntax/syntax.yaml", {"one_structure"}),
    ("2 解釈（目的の第 2 動詞）", "cscl/library/interp/interp.yaml", None),
    ("3 実行（目的の第 3 動詞）", "cscl/library/exec/exec.yaml", None),
    ("4 規範（規模に 2 乗して理解に必要な範囲を増やさない。鎖 n_c_f2〜n_c_f8 は c2 と同じ形、n_c_r2〜n_c_r60 は r2 と同じ形で、ファイルに並ぶ。扇出の上限 7、範囲の上限 59）", "cscl/library/norm/norm.yaml", {"n_reach_direct", "n_reach_step", "n_lt_direct", "n_lt_step", "n_f_c1", "n_f_c2", "n_f_limit", "n_r_c1", "n_r_c2", "n_r_limit", "n_nothing_never"}),
    ("5 記憶と受け入れ条件", "cscl/library/memory/memory.yaml", None),
    ("6 粗い観測 ≈_K（K = 2 で生成。K 段だけ展開した類が同じ）", "cscl/library/obsk/obsk.yaml", None),
]


def term(x):
    if isinstance(x, dict):
        return atom(x)
    return VAR.get(x, SYM.get(x, str(x)))


def atom(a):
    neg = "¬" if a.get("neg") else ""
    r, f, t = a["is"], term(a["from"]), (term(a["to"]) if "to" in a else None)
    r = SYM.get(r, r)
    if r == "=": return f"{neg}{f} = {t}" if not neg else f"{f} ≠ {t}"
    if r == "κ": return f"{neg}κ({f}) = {t}"
    if r in ("verb", "from", "to"): return f"{neg}{r}({f}) = {t}"
    if r == "kind": return f"{neg}kind({f}) = {t}"
    if r == "∈": return f"{neg}{f} ∈ {t}"
    return f"{neg}{r}({f})" if t is None else f"{neg}{r}({f}, {t})"


out = ["# 目的・規範・記憶・受け入れ条件の定義（表示語を使わない書き出し）", "",
       "生成: `experiments/acceptance_def/explain_all.py`。各層の法則を、前提 ⇒ 導く文（D）または求める文（Q）の形で、機械的に書き出した。",
       "記号: ρ は参照、ρ* はその推移閉包、κ(x) は x の式を最後まで展開した類、≈ は観測、ν は命名、I は解釈、N は名づけられた、",
       "Bf・Af・By・Pre・Pos・Neg・In・Wn・H・Nx・Ht は実行の関係（歩みの前の状態・後の状態・規則・前提・加える・取り除く・初期・求める・成り立つ・次がある・止まった）。",
       "ρ*ᶠ は、領域の事実（verb が refer の文）の上の推移閉包（ρ* は、体系の書き方の文 refer の上）。変数は a, b, c, …。ノードと個体は識別子で指す（名前は、合意のあとに辞書で付ける）。", ""]
for title, path, only in LAYERS:
    D = yaml.safe_load(open(ROOT / path, encoding="utf-8"))
    laws = {}
    for f in D.get("facts") or []:
        if f.get("is") in ("v_assume", "v_derive", "v_require") and (only is None or f["from"] in only):
            laws.setdefault(f["from"], {"A": [], "D": [], "Q": []})[{"v_assume": "A", "v_derive": "D", "v_require": "Q"}[f["is"]]].append(atom(f["to"]))
    out += [f"## {title}", ""]
    for k, l in laws.items():
        for kind in ("D", "Q"):
            for head in l[kind]:
                out.append(f"- {kind}[{k}]: " + (" ∧ ".join(l["A"]) or "⊤") + f" ⇒ {head}")
    out.append("")
text = "\n".join(out)
if "--stdout" not in sys.argv:   # --stdout: 標準出力だけ（毎ターンのハッシュ計算が、作業ツリーのファイルを書き換えない）
    (Path(__file__).parent / "results").mkdir(exist_ok=True)
    open(Path(__file__).parent / "results/explanation.md", "w", encoding="utf-8").write(text)
print(text)
