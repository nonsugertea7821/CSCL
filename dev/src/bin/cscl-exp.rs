#[cfg(target_os = "linux")]
#[path = "../gate.rs"]
mod gate;
#[cfg(target_os = "linux")]
#[path = "../linux.rs"]
mod linux;
#[cfg(target_os = "linux")]
fn main() -> anyhow::Result<()> {
    if std::env::args().nth(1).as_deref() == Some("gate") {
        return gate::run(&std::env::args().skip(2).collect::<Vec<_>>());
    }
    linux::main()
}
#[cfg(not(target_os = "linux"))]
fn main() {
    eprintln!("cscl-exp runs inside the Linux development container");
    std::process::exit(1)
}
