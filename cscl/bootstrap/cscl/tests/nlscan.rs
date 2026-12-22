//! 自然言語の直書きの検出の検査（コメントは数えない、文字列・生文字列・\u エスケープ・文字リテラルは数える）
use cscl::nlscan::rust_literals;

#[test]
fn literals() {
    assert_eq!(rust_literals("let a = \"abc\"; // \"日本語\"").len(), 0, "コメントの日本語は数えない");
    assert_eq!(rust_literals("let a = \"日本語\";").len(), 1);
    assert_eq!(rust_literals("let a = r#\"日本語 \" 引用\"#;").len(), 1, "生文字列");
    assert_eq!(rust_literals("let a = \"\\u{65e5}\";").len(), 1, "\\u エスケープの日本語");
    assert_eq!(rust_literals("let a = '・';").len(), 1, "文字リテラル");
    assert_eq!(rust_literals("fn f<'a>(x: &'a str) -> &'a str { \"ascii\" }").len(), 0, "ライフタイム");
    assert_eq!(rust_literals("/* \"日本語\" */ let a = \"x\";").len(), 0, "ブロックコメント");
    assert_eq!(rust_literals("let a = \"a\\\"日本\";").len(), 1, "エスケープした引用符");
}
