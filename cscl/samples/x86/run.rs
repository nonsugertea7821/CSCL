//! Runs code that `#cscl` printed on the processor itself.
//! Each input line: `code | ax cx dx si di r8 r9 r10 left right | the eight registers expected after`, numbers in decimal.
//! Without the third part the registers after are printed.
use std::arch::asm;

extern "C" {
    fn mmap(a: *mut u8, n: usize, prot: i32, flags: i32, fd: i32, off: i64) -> *mut u8;
    fn mprotect(a: *mut u8, n: usize, prot: i32) -> i32;
}

struct Code(*mut u8);

impl Code {
    fn new(hex: &str) -> Code {
        let mut b: Vec<u8> = (0..hex.len() / 2).map(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).expect("hex")).collect();
        b.push(0xC3);
        assert!(b.len() <= 4096);
        unsafe {
            let p = mmap(std::ptr::null_mut(), 4096, 3, 0x22, -1, 0);
            assert!(p as isize != -1);
            std::ptr::copy_nonoverlapping(b.as_ptr(), p, b.len());
            assert_eq!(mprotect(p, 4096, 5), 0);
            Code(p)
        }
    }
    fn run(&self, s: &[u64]) -> [u64; 8] {
        let (mut ax, mut cx, mut dx, mut si, mut di) = (s[0], s[1], s[2], s[3], s[4]);
        let (mut r8, mut r9, mut r10) = (s[5], s[6], s[7]);
        unsafe {
            // The flags the code starts with are those of comparing `left` with `right`.
            asm!("cmp r11, r12", "call r13", inout("rax") ax, inout("rcx") cx, inout("rdx") dx, inout("rsi") si, inout("rdi") di,
                inout("r8") r8, inout("r9") r9, inout("r10") r10, in("r11") s[8], in("r12") s[9], in("r13") self.0);
        }
        [ax, cx, dx, si, di, r8, r9, r10]
    }
}

fn main() {
    let numbers = |t: &str| t.split_whitespace().map(|x| x.parse::<u64>().expect("number")).collect::<Vec<_>>();
    let (mut runs, mut differ) = (0, 0);
    let mut last: Option<(String, Code)> = None;
    for l in std::io::stdin().lines().map(|l| l.expect("line")) {
        let p: Vec<&str> = l.split('|').map(str::trim).collect();
        if last.as_ref().map_or(true, |(h, _)| h != p[0]) {
            last = Some((p[0].to_string(), Code::new(p[0])));
        }
        let after = last.as_ref().expect("code").1.run(&numbers(p[1]));
        runs += 1;
        match p.get(2) {
            Some(want) if numbers(want) != after => {
                differ += 1;
                println!("[FAIL] code:{} / before:{} / expected:{want} / after:{after:?}", p[0], p[1]);
            }
            Some(_) => {}
            None => println!("[INFO] before:{} / after:{after:?}", p[1]),
        }
    }
    println!("[{}] runs:{runs} / differ:{differ}", if differ == 0 { "OK" } else { "FAIL" });
    std::process::exit((differ > 0) as i32);
}
