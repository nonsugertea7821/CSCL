"""check_limits.py の検査。使い方: python3 cscl/bootstrap/limits/test_limits.py"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_limits as C

def statuses(text): return [r["status"][:3] for r in C.check_text(text)["limits"]]

OK = "**限界**: 軸の数 8 が限界であることを #12 で Lean を用いて証明した。"
assert C.check_text(OK)["ok"] and statuses(OK) == ["合格"]
OK2 = "結果\n**限界**:\n- 変種 6 が限界であることを #13 で Lean を用いて証明する。\n- 世界 1 が限界であることを #14 で Lean を用いて証明する。\n**記録の場所**: x"
assert C.check_text(OK2)["ok"] and len(C.check_text(OK2)["limits"]) == 2
NEG = "**限界**: 変種は網羅的でない。検査器は走らせていない。"
r = C.check_text(NEG); assert not r["ok"] and statuses(NEG) == ["否定形", "否定形"], r
FORM = "**限界**: 意味は私が決めた。"
assert statuses(FORM) == ["形の違"], statuses(FORM)
NOISSUE = "**限界**: 軸の数 8 が限界であることを Lean を用いて証明した。"
assert statuses(NOISSUE) == ["形の違"]
MIXED = "**限界**: 軸の数 8 が限界であることを #12 で Lean を用いて証明した。確かめていない。"
assert statuses(MIXED) == ["合格", "否定形"] and not C.check_text(MIXED)["ok"]
NOSEC = "結果だけ。"
r = C.check_text(NOSEC); assert not r["has_limit_section"] and r["ok"]
H2 = "## 限界\n軸の数 8 が限界であることを #12 で Lean を用いて証明した。\n## 記録の場所\nx"
assert C.check_text(H2)["ok"]
# 否定形の語（近似の検出）
for s in ("測っていない。", "未測定。", "検査器は走らせず、読んだ。", "不明。", "意味ではなく名前。", "網羅的でない。"):
    assert C.check_text("**限界**: " + s)["limits"][0]["status"] == "否定形", s
# 見出しの形: 箇条書きの「- 限界:」、太字の括弧つき、見出し行
LI = "結果\n- 限界: 世界は小さい。\n- 記録の場所: x"
assert C.check_text(LI)["has_limit_section"] and statuses(LI) == ["形の違"], statuses(LI)
LI2 = "- 限界: 世界の大きさが限界であることを #12 で Lean を用いて証明する。"
assert C.check_text(LI2)["ok"]
PAREN = "**限界（実験Mから）**:\n- 乱数の探索が限界であることを #12 で Lean を用いて証明する。"
assert C.check_text(PAREN)["ok"]
BL = "**限界**:\n\n- 軸の数 8 が限界であることを #12 で Lean を用いて証明する。\n- 世界 1 が限界であることを #13 で Lean を用いて証明する。\n\n次: 続ける。実行していない。"
assert C.check_text(BL)["ok"] and len(C.check_text(BL)["limits"]) == 2
# 参照 R（ADR 0016）: pin:<commit 12 文字>:<パス>[#<定理名>] と node:<記録の識別子> が合格。形の崩れた参照は違反
PIN = "**限界**: 軸の数 8 が限界であることを pin:0123456789ab:experiments/x/Lean.lean#thm_x で Lean を用いて証明した。"
assert C.check_text(PIN)["ok"] and C.check_text(PIN)["limits"][0]["ref"].startswith("pin:")
NODE = "**限界**: 軸の数 8 が限界であることを node:mem_o_axes で Lean を用いて証明する。"
assert C.check_text(NODE)["ok"] and C.check_text(NODE)["limits"][0]["ref"] == "node:mem_o_axes"
BADREF = "**限界**: 軸の数 8 が限界であることを pin:xyz:a で Lean を用いて証明する。"
assert statuses(BADREF) == ["形の違"]
print("check_limits: ok")
