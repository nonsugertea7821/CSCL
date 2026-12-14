//! Standalone Rust test input compiled only for the Docker integration test.
use std::{env, fs, io, path::Path, process, thread, time::Duration};
fn main() {
    let args: Vec<_> = env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("signal") => unsafe {
            extern "C" {
                fn raise(signal: i32) -> i32;
            }
            raise(15);
        },
        Some("sleep") => thread::sleep(Duration::from_secs(10)),
        Some("status") => process::exit(17),
        _ => {
            assert_eq!(args, ["", "a b"]);
            assert!(!Path::new("/var/run/docker.sock").exists());
            assert!(!Path::new("/home/ubuntu/cscl-private-work").exists());
            assert!(!Path::new("/home/ubuntu/.codex/auth.json").exists());
            assert!(fs::write("/forbidden", b"x").is_err());
            assert!(fs::read_to_string("/proc/self/status")
                .unwrap()
                .lines()
                .any(|s| s.starts_with("Uid:") && s.split_whitespace().nth(1) != Some("0")));
            print!("{}", fs::read_to_string("x").unwrap());
            fs::write("x", "b").unwrap();
            io::copy(&mut io::stdin(), &mut io::stdout()).unwrap();
            eprint!("err");
        }
    }
}
