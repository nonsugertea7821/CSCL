#[cfg(target_os = "linux")]
#[path = "../linux.rs"]
mod linux;
#[cfg(target_os = "linux")]
fn main() -> anyhow::Result<()> {
    linux::main()
}
#[cfg(not(target_os = "linux"))]
fn main() {
    eprintln!("cscl-exp runs inside the Linux development container");
    std::process::exit(1)
}
