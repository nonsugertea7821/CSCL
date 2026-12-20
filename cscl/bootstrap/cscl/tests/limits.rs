//! limits の検査（check_limits.py の test_limits.py と同じ場合）。
use cscl::limits::check_text;

fn st(t: &str) -> Vec<String> {
    check_text(t).limits.iter().map(|r| r.status.chars().take(3).collect()).collect()
}

#[test]
fn limits_cases() {
    let ok = "**限界**: 軸の数 8 が限界であることを #12 で Lean を用いて証明した。";
    assert!(check_text(ok).ok && st(ok) == ["合格"]);
    let ok2 = "結果\n**限界**:\n- 変種 6 が限界であることを #13 で Lean を用いて証明する。\n- 世界 1 が限界であることを #14 で Lean を用いて証明する。\n**記録の場所**: x";
    assert!(check_text(ok2).ok && check_text(ok2).limits.len() == 2);
    let neg = "**限界**: 変種は網羅的でない。検査器は走らせていない。";
    assert!(!check_text(neg).ok && st(neg) == ["否定形", "否定形"]);
    assert_eq!(st("**限界**: 意味は私が決めた。"), ["形の違"]);
    assert_eq!(st("**限界**: 軸の数 8 が限界であることを Lean を用いて証明した。"), ["形の違"]);
    let mixed = "**限界**: 軸の数 8 が限界であることを #12 で Lean を用いて証明した。確かめていない。";
    assert!(st(mixed) == ["合格", "否定形"] && !check_text(mixed).ok);
    let r = check_text("結果だけ。");
    assert!(!r.has && r.ok);
    assert!(check_text("## 限界\n軸の数 8 が限界であることを #12 で Lean を用いて証明した。\n## 記録の場所\nx").ok);
    for s in ["測っていない。", "未測定。", "検査器は走らせず、読んだ。", "不明。", "意味ではなく名前。", "網羅的でない。"] {
        assert_eq!(check_text(&format!("**限界**: {s}")).limits[0].status, "否定形", "{s}");
    }
    let li = "結果\n- 限界: 世界は小さい。\n- 記録の場所: x";
    assert!(check_text(li).has && st(li) == ["形の違"]);
    assert!(check_text("- 限界: 世界の大きさが限界であることを #12 で Lean を用いて証明する。").ok);
    assert!(check_text("**限界（実験Mから）**:\n- 乱数の探索が限界であることを #12 で Lean を用いて証明する。").ok);
    let bl = "**限界**:\n\n- 軸の数 8 が限界であることを #12 で Lean を用いて証明する。\n- 世界 1 が限界であることを #13 で Lean を用いて証明する。\n\n次: 続ける。実行していない。";
    assert!(check_text(bl).ok && check_text(bl).limits.len() == 2);
    let pin = "**限界**: 軸の数 8 が限界であることを pin:0123456789ab:experiments/x/Lean.lean#thm_x で Lean を用いて証明した。";
    assert!(check_text(pin).ok && check_text(pin).limits[0].reff.as_ref().unwrap().starts_with("pin:"));
    let node = "**限界**: 軸の数 8 が限界であることを node:mem_o_axes で Lean を用いて証明する。";
    assert!(check_text(node).ok && check_text(node).limits[0].reff.as_deref() == Some("node:mem_o_axes"));
    assert_eq!(st("**限界**: 軸の数 8 が限界であることを pin:xyz:a で Lean を用いて証明する。"), ["形の違"]);
    // なくなる は否定形でない（なく(?!なる)）
    assert_eq!(check_text("**限界**: 差がなくなる。").limits[0].status.chars().take(3).collect::<String>(), "形の違");
}
