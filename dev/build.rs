fn main() {
    // Avoid Windows installer detection requesting elevation for a per-user install.
    if std::env::var("CARGO_CFG_TARGET_ENV").as_deref() == Ok("msvc") {
        println!("cargo:rustc-link-arg-bin=cscl-installer=/MANIFEST:EMBED");
        println!("cargo:rustc-link-arg-bin=cscl-installer=/MANIFESTUAC:level='asInvoker' uiAccess='false'");
    }
}
