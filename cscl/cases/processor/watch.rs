//! Has the processor run a program one command at a time, and prints what each command found and what it left.
//! Usage: watch program byte arguments...   `byte` is what the program is fed.
//! A line: `the fifteen bytes from it on | ax cx dx bx top di even next si there held | the same after`. `next` is where the command to come stands. `top` is the byte that the stack pointer points to, or all that stands there for the command that takes an address from it, `there` the byte that si points to, `held` what r8 holds, `even` the mark that
//! the last comparison was met. After the line of what happened in the program come those of the same command with other values put in
//! before it; a call to the system is not tried with others.
use std::io::Write;
use std::os::unix::process::CommandExt;
use std::process::{Command, Stdio};

extern "C" {
    fn ptrace(request: i64, pid: i32, at: usize, data: usize) -> i64;
    fn waitpid(pid: i32, status: *mut i32, options: i32) -> i32;
}
const TRACE_ME: i64 = 0;
const PEEK: i64 = 2;
const POKE: i64 = 5;
const STEP: i64 = 9;
const GET: i64 = 12;
const SET: i64 = 13;
// Where each is among the registers the system gives.
const AX: usize = 10;
const CX: usize = 11;
const DX: usize = 12;
const BX: usize = 5;
const DI: usize = 14;
const SI: usize = 13;
const HELD: usize = 9;
const IP: usize = 16;
const FLAGS: usize = 18;
const SP: usize = 19;
type Registers = [u64; 27];

struct Watched(i32);

impl Watched {
    fn registers(&self) -> Registers {
        let mut r = [0u64; 27];
        assert_eq!(unsafe { ptrace(GET, self.0, 0, r.as_mut_ptr() as usize) }, 0);
        r
    }
    fn set(&self, r: &Registers) {
        assert_eq!(unsafe { ptrace(SET, self.0, 0, r.as_ptr() as usize) }, 0);
    }
    fn word(&self, at: u64) -> u64 {
        unsafe { ptrace(PEEK, self.0, at as usize, 0) as u64 }
    }
    fn put(&self, at: u64, word: u64) {
        assert_eq!(unsafe { ptrace(POKE, self.0, at as usize, word as usize) }, 0);
    }
    /// Is it still there after one command?
    fn step(&self) -> bool {
        let mut status = 0;
        unsafe {
            assert_eq!(ptrace(STEP, self.0, 0, 0), 0);
            waitpid(self.0, &mut status, 0);
        }
        status & 0x7f != 0
    }
    fn seen(&self, whole: bool) -> String {
        let r = self.registers();
        let top = self.word(r[SP]) & if whole { u64::MAX } else { 255 };
        format!("{} {} {} {} {top} {} {} {} {} {} {}", r[AX], r[CX], r[DX], r[BX], r[DI], r[FLAGS] >> 6 & 1, r[IP], r[SI], self.word(r[SI]) & 255, r[HELD])
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mut command = Command::new(&args[1]);
    command.args(&args[3..]).stdin(Stdio::piped()).stdout(Stdio::null());
    unsafe {
        command.pre_exec(|| if ptrace(TRACE_ME, 0, 0, 0) == 0 { Ok(()) } else { Err(std::io::Error::last_os_error()) });
    }
    let mut child = command.spawn().expect("program");
    child.stdin.take().expect("input").write_all(&[args[2].parse().expect("byte")]).expect("input");
    let p = Watched(child.id() as i32);
    unsafe { waitpid(p.0, &mut 0, 0) };
    // ax cx dx bx top di even
    let others: [[u64; 7]; 4] = [[5, 9, 7, 3, 42, 8, 1], [5, 9, 7, 3, 42, 8, 0], [6, 1, 4, 2, 3, 11, 1], [13, 12, 0, 200, 250, 1, 0]];
    loop {
        let start = p.registers();
        let code = [p.word(start[IP]).to_le_bytes(), p.word(start[IP] + 8).to_le_bytes()].concat();
        let whole = code[0] == 94;
        let before = p.seen(whole);
        let call = code[..2] == [15, 5];
        let mut lines = Vec::new();
        if !call {
            let top = p.word(start[SP]);
            for (n, o) in others.iter().enumerate() {
                let mut r = start;
                (r[AX], r[CX], r[DX], r[BX], r[DI]) = (o[0], o[1], o[2], o[3], o[5]);
                // Where it points to is looked at by two commands only: there it is a place that can be looked at.
                r[HELD] = 21 + n as u64;
                r[SI] = if code[..2] == [128, 62] || code[..2] == [246, 6] || n % 2 == 0 { start[SP] } else { n as u64 - 1 };
                r[FLAGS] = r[FLAGS] & !64 | o[6] << 6;
                p.set(&r);
                p.put(start[SP], o[4]);
                let before = p.seen(whole);
                assert!(p.step());
                lines.push((before, p.seen(whole)));
                p.put(start[SP], top);
                p.set(&start);
            }
        }
        if !p.step() {
            break;
        }
        let bytes = code[..15].iter().map(u8::to_string).collect::<Vec<_>>().join(" ");
        lines.insert(0, (before, p.seen(whole)));
        for (before, after) in lines {
            println!("{bytes} | {before} | {after}");
        }
    }
}
