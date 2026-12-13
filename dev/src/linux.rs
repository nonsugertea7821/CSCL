use anyhow::{bail, ensure, Context, Result};
use cscl_tools::*;
use serde_json::{json, Value};
use std::{
    env,
    fs::{self, File},
    io::{self, Read, Write},
    os::unix::{
        fs::{OpenOptionsExt, PermissionsExt},
        process::{CommandExt, ExitStatusExt},
    },
    path::{Path, PathBuf},
    process::Command,
    thread,
    time::{Duration, Instant},
};
#[path = "session.rs"]
mod session;

fn scan(dir: &Path) -> Result<Files> {
    let mut dirs = vec![dir.to_owned()];
    let mut count = 0;
    let mut files = Files::new();
    let mut budget = INPUT + OUTPUT;
    ensure!(dir.symlink_metadata()?.is_dir(), "expected a directory");
    while let Some(base) = dirs.pop() {
        for e in fs::read_dir(base)? {
            let e = e?;
            count += 1;
            ensure!(count <= 256, "entry limit");
            let p = e.path();
            let ty = e.file_type()?;
            if ty.is_dir() {
                dirs.push(p);
                continue;
            }
            ensure!(ty.is_file(), "regular files only");
            let key = relative(
                p.strip_prefix(dir)?
                    .to_str()
                    .context("UTF-8 path required")?,
            )?;
            let file = File::options()
                .read(true)
                .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
                .open(&p)?;
            let bytes = read_limit(file, budget)?;
            budget -= bytes.len();
            files.insert(key.to_owned(), bytes);
        }
    }
    Ok(files)
}
fn write_files(root: &Path, files: &Files) -> Result<()> {
    fs::create_dir(root)?;
    for (name, data) in files {
        let p = root.join(relative(name)?);
        fs::create_dir_all(p.parent().unwrap())?;
        File::create_new(p)?.write_all(data)?;
    }
    Ok(())
}
fn execute(data: &[u8], tmp: &Path) -> Result<Vec<u8>> {
    let (meta, mut inputs) = unpack(data)?;
    ensure!(
        inputs.values().map(Vec::len).sum::<usize>() <= INPUT,
        "input limit"
    );
    let stdin = inputs.remove(":stdin").context("stdin")?;
    let program = relative(meta["program"].as_str().context("program")?)?;
    let bytes = inputs.get(program).context("missing program")?;
    ensure!(
        bytes.starts_with(b"\x7fELF\x02\x01") && bytes.get(18..20) == Some(&[62, 0]),
        "expected x86-64 ELF"
    );
    let work = tmp.join("work");
    write_files(&work, &inputs)?;
    let exe = work.join(program);
    fs::set_permissions(&exe, fs::Permissions::from_mode(0o500))?;
    let stream = |s: &str| -> Result<File> {
        let f = File::create_new(tmp.join(s))?;
        fs::remove_file(tmp.join(s))?;
        Ok(f)
    };
    let mut input = stream("input")?;
    input.write_all(&stdin)?;
    use std::io::Seek;
    input.rewind()?;
    let mut stdout = stream("stdout")?;
    let mut stderr = stream("stderr")?;
    let args: Vec<String> = serde_json::from_value(meta["args"].clone())?;
    let mut cmd = Command::new(exe);
    cmd.args(args)
        .env_clear()
        .current_dir(&work)
        .stdin(input)
        .stdout(stdout.try_clone()?)
        .stderr(stderr.try_clone()?)
        .process_group(0);
    // Only async-signal-safe calls between fork and exec.
    unsafe {
        cmd.pre_exec(|| {
            for (key, size) in [(libc::RLIMIT_FSIZE, OUTPUT as u64), (libc::RLIMIT_CORE, 0)] {
                if libc::setrlimit(
                    key,
                    &libc::rlimit {
                        rlim_cur: size,
                        rlim_max: size,
                    },
                ) != 0
                {
                    return Err(io::Error::last_os_error());
                }
            }
            Ok(())
        });
    }
    let start = Instant::now();
    let mut child = cmd.spawn()?;
    let mut timeout = false;
    while child.try_wait()?.is_none() {
        if start.elapsed() >= Duration::from_secs(5) {
            timeout = true;
            break;
        }
        thread::sleep(Duration::from_millis(2));
    }
    unsafe {
        libc::kill(-(child.id() as i32), libc::SIGKILL);
    }
    let status = child.wait()?;
    stdout.rewind()?;
    stderr.rewind()?;
    let mut out = scan(&work)?;
    let deleted: Vec<_> = inputs.keys().filter(|k| !out.contains_key(*k)).collect();
    out.retain(|k, v| inputs.get(k) != Some(v));
    ensure!(
        out.values().map(Vec::len).sum::<usize>() <= OUTPUT,
        "output file limit"
    );
    out.insert(":stdout".into(), read_limit(stdout, OUTPUT)?);
    out.insert(":stderr".into(), read_limit(stderr, OUTPUT)?);
    pack(
        &json!({"status":if timeout {"timeout"}else{"finished"},"exit_code":status.code(),"signal":status.signal(),"timeout":timeout,"deleted":deleted,"elapsed_us":start.elapsed().as_micros() as u64}),
        &out,
    )
}
fn unique(who: &str) -> Result<String> {
    let mut bytes = [0; 16];
    File::open("/dev/urandom")?.read_exact(&mut bytes)?;
    Ok(format!("{who}-{:032x}", u128::from_le_bytes(bytes)))
}
fn paths(dir: &Path) -> Result<Vec<PathBuf>> {
    Ok(fs::read_dir(dir)?
        .map(|v| v.map(|e| e.path()))
        .collect::<io::Result<_>>()?)
}
fn emit(v: Value) -> Result<()> {
    println!("{v}");
    Ok(())
}
fn git(args: &[&str]) -> Result<String> {
    let out = Command::new("git").args(args).output()?;
    ensure!(out.status.success(), "git failed");
    Ok(String::from_utf8(out.stdout)?.trim().into())
}
fn complete(run: &Path, frame: &[u8]) -> Result<()> {
    let (mut result, mut files) = unpack(frame)?;
    for key in ["stdout", "stderr"] {
        let raw = files.remove(&format!(":{key}")).unwrap_or_default();
        fs::write(run.join(key), &raw)?;
        result[key] = json!(String::from_utf8_lossy(&raw));
        result[format!("{key}_path")] = json!(run.join(key));
    }
    let out = run.join("output");
    write_files(&out, &files)?;
    let env = run.join("results/environment.json");
    let mut meta = load(&env)?;
    meta["outputs"] = hashes(&files);
    meta["result"] = json!(run.join("result.json"));
    save(&env, &meta)?;
    result["output"] = json!(out);
    result["environment"] = json!(env);
    result["run_id"] = json!(run.file_name().unwrap().to_string_lossy());
    save(&run.join("result.json"), &result)?;
    fs::remove_file(run.join("pending"))?;
    Ok(())
}
fn hashes(files: &Files) -> Value {
    Value::Object(
        files
            .iter()
            .map(|(k, v)| (k.clone(), json!(hash(v))))
            .collect(),
    )
}
fn pending(root: &Path) -> Result<Option<PathBuf>> {
    for e in paths(root)? {
        if e.join("runs").is_dir() {
            for r in paths(&e.join("runs"))? {
                if r.join("pending").exists() {
                    return Ok(Some(r));
                }
            }
        }
    }
    Ok(None)
}
fn finalize(run: &Path, status: &str) -> Result<()> {
    save(
        &run.join("result.json"),
        &json!({"status":status,"run_id":run.file_name().unwrap().to_string_lossy()}),
    )?;
    fs::remove_file(run.join("pending"))?;
    Ok(())
}
fn relay(root: &Path, who: &str, args: &[String]) -> Result<()> {
    let mode = args.first().context("mode")?;
    if mode == "recover" {
        while let Some(run) = pending(root)? {
            finalize(&run, "interrupted")?
        }
        return Ok(());
    }
    if mode == "next" {
        loop {
            if let Some(run) = pending(root)? {
                let id = run.file_name().unwrap().to_str().context("ID")?;
                ensure!(owner(id)? == who, "wrong owner");
                if run.join("cancel").exists() {
                    finalize(&run, "stopped")?;
                    continue;
                }
                let mut out = io::stdout().lock();
                writeln!(out, "{id}")?;
                out.write_all(&read_limit(File::open(run.join("pending"))?, MAX)?)?;
                return Ok(());
            }
            thread::sleep(Duration::from_millis(100));
        }
    }
    let id = args.get(1).context("ID")?;
    ensure!(owner(id)? == who, "wrong owner");
    let run = pending(root)?.context("no request")?;
    ensure!(run.ends_with(id), "request mismatch");
    match mode.as_str() {
        "cancelled" => println!("{}", run.join("cancel").exists()),
        "deliver" => {
            if let Err(e) = complete(&run, &read_limit(io::stdin(), MAX)?) {
                eprintln!("{e}");
                finalize(&run, "error")?
            }
        }
        "error" | "stopped" => finalize(&run, mode)?,
        _ => bail!("invalid relay command"),
    }
    Ok(())
}
fn submit(exp: &Path, who: &str, opts: &[String], args: &[String]) -> Result<()> {
    let mut files = scan(&exp.join("work"))?;
    if let Some(i) = opts.iter().position(|s| s == "--take") {
        let old = opts.get(i + 1).context("prior run ID")?;
        ensure!(
            owner(old)? == who && opts.len() > i + 2,
            "run ID and paths required"
        );
        let prev = exp.join("runs").join(old);
        let report = load(&prev.join("result.json"))?;
        let changes = scan(&prev.join("output"))?;
        for key in &opts[i + 2..] {
            relative(key)?;
            if report["deleted"]
                .as_array()
                .is_some_and(|v| v.iter().any(|k| k == key))
            {
                files.remove(key);
            } else {
                files.insert(
                    key.clone(),
                    changes.get(key).context("missing output")?.clone(),
                );
            }
        }
    }
    let prog = relative(args.first().context("expected run ID -- file args")?)?;
    let digest = hash(files.get(prog).context("missing program")?);
    ensure!(!files.keys().any(|s| s.starts_with(':')), "reserved path");
    let stdin = if opts.iter().any(|a| a == "--stdin") {
        read_limit(io::stdin(), INPUT)?
    } else {
        vec![]
    };
    files.insert(":stdin".into(), stdin);
    ensure!(
        files.values().map(Vec::len).sum::<usize>() <= INPUT,
        "input limit"
    );
    let id = unique(who)?;
    let run = exp.join("runs").join(&id);
    let meta = json!({"program":prog,"args":&args[1..],"source":git(&["rev-parse","HEAD"])?,"image":env::var("CSCL_IMAGE").ok(),"image_source":"CSCL","tools":fs::read_to_string("/usr/local/share/cscl-versions").unwrap_or_default(),"git":git(&["--version"])?,"sha256":digest,"inputs":hashes(&files),"limits":{"cpu":1,"memory_mib":256,"pids":32,"tmpfs_mib":16,"seconds":5,"input":INPUT,"output":OUTPUT,"per_agent":1}});
    let data = pack(&meta, &files)?;
    fs::create_dir(&run)?;
    fs::create_dir(run.join("results"))?;
    save(&run.join("results/environment.json"), &meta)?;
    atomic(&run.join("pending"), &data)?;
    emit(json!({"run_id":id,"status":"pending"}))
}
pub fn main() -> Result<()> {
    unsafe {
        libc::umask(0o077);
    }
    let mut args: Vec<_> = env::args().skip(1).collect();
    let action = args.first().context("expected cscl-exp command")?.clone();
    if action == "_execute" {
        ensure!(
            env::var("CSCL_RUNNER").as_deref() == Ok("1") && unsafe { libc::getuid() } != 0,
            "isolated runner only"
        );
        let frame = execute(&read_limit(io::stdin(), MAX)?, Path::new("/tmp")).or_else(|e| {
            pack(
                &json!({"status":"error","message":e.to_string()}),
                &Files::new(),
            )
        })?;
        io::stdout().write_all(&frame)?;
        return Ok(());
    }
    let who = env::var("CSCL_AGENT")?;
    agent(&who)?;
    let root = PathBuf::from(env::var("HOME")?).join(".cscl-experiments");
    if !root.exists() {
        fs::create_dir_all(&root)?;
    }
    match action.as_str() {
        "_relay" => return relay(&root, &who, &args[1..]),
        "session" | "record" | "status" => return session::run(&root, &args),
        "list" => {
            let mut list = vec![];
            for path in paths(&root)? {
                if path.join("info.json").is_file() {
                    list.push(load(&path.join("info.json"))?)
                }
            }
            return emit(json!(list));
        }
        _ => {}
    }
    let tail = args
        .iter()
        .position(|s| s == "--")
        .map(|i| args.split_off(i))
        .unwrap_or_default();
    args.retain(|s| s != "--json");
    let id = args.get(1).context("ID or name")?;
    if action == "create" {
        let key = unique(&who)?;
        let exp = root.join(&key);
        fs::create_dir(&exp)?;
        fs::create_dir(exp.join("work"))?;
        fs::create_dir(exp.join("runs"))?;
        let info = json!({"id":key,"name":id,"path":exp.join("work")});
        save(&exp.join("info.json"), &info)?;
        return emit(info);
    }
    ensure!(owner(id)? == who, "wrong owner");
    if action == "result" || action == "stop" {
        for exp in paths(&root)? {
            let run = exp.join("runs").join(id);
            if !run.is_dir() {
                continue;
            }
            if action == "stop" {
                fs::write(run.join("cancel"), [])?
            }
            let t = Instant::now();
            while args.iter().any(|x| x == "--wait")
                && run.join("pending").exists()
                && t.elapsed().as_secs() < 60
            {
                thread::sleep(Duration::from_millis(50))
            }
            return emit(if run.join("result.json").exists() {
                load(&run.join("result.json"))?
            } else {
                json!({"run_id":id,"status":"pending"})
            });
        }
        bail!("unknown run")
    }
    let lock = File::create(root.join(".lock"))?;
    fs2::FileExt::lock_exclusive(&lock)?;
    let exp = root.join(id);
    ensure!(exp.symlink_metadata()?.is_dir(), "invalid experiment");
    if action == "inspect" {
        return emit(
            json!({"info":load(&exp.join("info.json"))?,"runs":paths(&exp.join("runs"))?}),
        );
    }
    if let Some(run) = pending(&root)? {
        if action == "run" || run.starts_with(&exp) {
            bail!("busy: {}", run.file_name().unwrap().to_string_lossy())
        }
    }
    match action.as_str() {
        "run" => return submit(&exp, &who, &args[2..], tail.get(1..).unwrap_or_default()),
        "reset" => {
            fs::remove_dir_all(exp.join("work"))?;
            fs::create_dir(exp.join("work"))?
        }
        "destroy" => fs::remove_dir_all(exp)?,
        _ => bail!("unknown operation"),
    }
    emit(json!({"id":id,"status":action}))
}
