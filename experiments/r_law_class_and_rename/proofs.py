"""New.lean の各 `:= by sorry` を、proofs/<定理名>.lean の証明に置き換えて Proofs.lean を作る（Base.lean + New.lean）（命題の文は変えない）。
proofs/<定理名>.pre.lean があれば、その定理の直前（説明の注釈の前）に補題として挿入する。"""
import re, pathlib
d = pathlib.Path(__file__).parent
s = (d / "New.lean").read_text()
def body(m):
    p = d / "proofs" / f"{m.group(1)}.lean"
    return m.group(0).replace(":= by sorry", p.read_text().rstrip("\n")) if p.exists() else m.group(0)
s = re.sub(r"theorem (\w+)(?:(?!theorem)[\s\S])*?:= by sorry", body, s)
for pre in sorted((d / "proofs").glob("*.pre.lean")):
    name = pre.name[:-len(".pre.lean")]
    s = re.sub(r"(/--(?:(?!-/)[\s\S])*-/\n)(theorem " + name + r"\b)", lambda m: pre.read_text().rstrip("\n") + "\n\n" + m.group(1) + m.group(2), s, count=1)
(d / "Proofs.lean").write_text((d / "Base.lean").read_text() + s)
