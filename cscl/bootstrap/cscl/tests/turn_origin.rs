//! turn-origin の検査: 合成のトランスクリプト（原文なし）で、出どころの取り出しを確かめる。
use std::process::Command;

fn run(exe: &str, args: &[&str]) -> String {
    let o = Command::new(exe).arg("turn-origin").args(args).output().unwrap();
    String::from_utf8_lossy(&o.stdout).trim().to_string()
}

#[test]
fn origins() {
    let rows = [
        r#"{"type": "user", "turnOrigin": "human", "message": {"content": "x"}}"#,
        r#"{"type": "assistant", "message": {"content": []}}"#,
        r#"{"type": "user", "message": {"content": [{"type": "tool_result"}]}}"#,
        r#"{"type": "assistant", "message": {"content": []}}"#,
        r#"{"type": "user", "turnOrigin": "task_notification", "origin": {"kind": "task-notification"}, "message": {"content": "y"}}"#,
        r#"{"type": "assistant", "message": {"content": []}}"#,
    ];
    let d = std::env::temp_dir().join(format!("turn_origin_{}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    let p = d.join("t.jsonl");
    std::fs::write(&p, rows.join("\n")).unwrap();
    let (exe, p) = (env!("CARGO_BIN_EXE_cscl"), p.to_str().unwrap());
    assert_eq!(run(exe, &[p, "--last"]), "org_me org_system");
    assert!(run(exe, &[p, "--all"]).starts_with("ターン 2: org_human 1, org_me 2, org_system 1, org_tool 1"), "{}", run(exe, &[p, "--all"]));
    assert_eq!(run(exe, &[p, "--facts", "mem_turn_9"]), "- is: v_refer\n  from: org_me\n  to: mem_turn_9\n- is: v_refer\n  from: org_system\n  to: mem_turn_9");
    let _ = std::fs::remove_dir_all(&d);
}
