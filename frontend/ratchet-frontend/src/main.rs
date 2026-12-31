mod build_cmd;
mod check;
mod chost;
mod codegen;
mod hash;
mod layouts;
mod model;
mod parse_cache;
mod resident;
mod schedule;
mod stub;
mod trace_table;
mod wasm;
mod types;

use std::path::PathBuf;
use std::process::Command;
use std::time::Instant;

/// Binary version stamp: release version (tag, via
/// RATCHET_RELEASE_VERSION at build time, else the crate
/// version) plus the git hash the binary was built from.
/// Included in the emit manifest version (stub.rs) so a
/// frontend upgrade invalidates the manifest fast path.
pub(crate) const VERSION: &str = concat!(
    env!("RATCHET_RELEASE_VERSION"),
    " (",
    env!("RATCHET_GIT_HASH"),
    ")"
);

fn usage() -> ! {
    eprintln!("usage: ratchet-frontend emit <model.rs> <out_dir> [extra.rs]");
    eprintln!("       ratchet-frontend run  <model.rs> <out_dir> [extra.rs]");
    eprintln!("       ratchet-frontend emit-tree <lib.rs> <out_dir>");
    eprintln!("       ratchet-frontend run-tree  <lib.rs> <out_dir>");
    eprintln!("       ratchet-frontend emit-tb <model.rs> <out_dir> [extra.rs]");
    eprintln!("       ratchet-frontend run-tb  <model.rs> <out_dir> [extra.rs]");
    eprintln!("       ratchet-frontend emit-tree-tb <lib.rs> <out_dir>");
    eprintln!("       ratchet-frontend run-tree-tb  <lib.rs> <out_dir>");
    eprintln!("       ratchet-frontend check <model.rs> [extra.rs]");
    eprintln!("       ratchet-frontend emit-wasm <model.rs> <out.wasm> [extra.rs]");
    eprintln!("       ratchet-frontend emit-tree-wasm <lib.rs> <out.wasm>");
    eprintln!("       ratchet-frontend emit-tb-wasm <model.rs> <out.wasm> [extra.rs]");
    eprintln!("       ratchet-frontend emit-tree-tb-wasm <lib.rs> <out.wasm>");
    eprintln!("       ratchet-frontend summary-differential[-tree|-tree-tb] <model.rs> [extra.rs]");
    eprintln!("       ratchet-frontend registration-differential[-tree|-tree-tb] <model.rs> [extra.rs]");
    eprintln!("       ratchet-frontend schedule[-tree|-tb] <model.rs> <graph.json>");
    eprintln!("       ratchet-frontend build <model.rs|lib.rs> <out_dir> [--tree] [--tb|--no-tb]");
    eprintln!("                              [--native|--wasm|--both] [--name N]");
    eprintln!("                              [--driver picorv32|nova|generic|<path.c>]");
    eprintln!("                              [--entry Comp::method] [--project P]");
    eprintln!("                              [--kdb path|--no-kdb] [--fst path] [--cycles N]");
    eprintln!("                              [--cc CC] [--node NODE] [--extra extra.rs]");
    eprintln!("                              [--run] [-- run-args...]  (one-invoke emit+link+KDB)");
    eprintln!("       ratchet-frontend serve <emit-cmd> <model.rs> <out_dir> [extra.rs]");
    eprintln!("       ratchet-frontend watch <emit-cmd> <model.rs> <out_dir> [extra.rs]");
    eprintln!("       ratchet-frontend --version");
    std::process::exit(2);
}

/// One emit of an emit-* command (shared by one-shot,
/// serve, and watch). `check` is not an emit command.
fn emit_cmd(cmd: &str, paths: &[&std::path::Path], out_dir: &std::path::Path) -> Result<(), String> {
    match cmd {
        "emit" => {
            check::check_paths(paths)?;
            stub::emit_crate(paths, out_dir)
        }
        "emit-tree" => {
            check::check_paths(paths)?;
            stub::emit_crate_tree(paths, out_dir)
        }
        "emit-tb" => stub::emit_crate_tb(paths, out_dir),
        "emit-tree-tb" => stub::emit_crate_tree_tb(paths, out_dir),
        _ => Err(format!("unknown emit command `{cmd}` (want emit|emit-tree|emit-tb|emit-tree-tb)")),
    }
}

fn one_line(msg: &str) -> String {
    msg.replace(['\n', '\r'], " ")
}

/// Emit once, converting panics to errors so a resident
/// session survives a bad edit. Returns elapsed ms.
fn emit_resident(cmd: &str, paths: &[&std::path::Path], out_dir: &std::path::Path) -> Result<u128, String> {
    let t = Instant::now();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        emit_cmd(cmd, paths, out_dir)
    }));
    match r {
        Ok(Ok(())) => Ok(t.elapsed().as_millis()),
        Ok(Err(e)) => Err(e),
        Err(payload) => {
            let msg = if let Some(s) = payload.downcast_ref::<&str>() {
                s.to_string()
            } else if let Some(s) = payload.downcast_ref::<String>() {
                s.clone()
            } else {
                "panic".to_string()
            };
            Err(format!("panic: {msg}"))
        }
    }
}

/// Initial resident emit plus warm-up: when the first
/// emit is a manifest hit (output already current, memos
/// cold), run one forced render so the first edit does
/// not pay collect/model/layouts/module-cache fill. The
/// warm render is byte-identical and writes nothing
/// unchanged; its cost lands in `ready`, not the first
/// edit. Disable with RATCHET_FRONTEND_NO_WARM=1.
fn initial_emit(
    cmd: &str,
    paths: &[&std::path::Path],
    out_dir: &std::path::Path,
) -> Result<u128, String> {
    let t = Instant::now();
    let r = emit_resident(cmd, paths, out_dir);
    if r.is_ok()
        && resident::take_manifest_hit()
        && std::env::var_os("RATCHET_FRONTEND_NO_WARM").is_none()
    {
        let (tree, tb) = match cmd {
            "emit" => (false, false),
            "emit-tree" => (true, false),
            "emit-tb" => (false, true),
            "emit-tree-tb" => (true, true),
            _ => (false, false),
        };
        let warm = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            stub::warm_crate(paths, out_dir, tree, tb)
        }));
        if let Ok(Err(e)) = warm {
            eprintln!("warm-up emit failed (continuing): {e}");
        }
        if std::env::var_os("RATCHET_FRONTEND_TIMING").is_some() {
            eprintln!("timing warm: {:.3}s", t.elapsed().as_secs_f64());
        }
        return Ok(t.elapsed().as_millis());
    }
    resident::take_manifest_hit();
    r
}

/// Resident session: emit once, print `ready ok <ms>` (or
/// `ready error <msg>`), then serve line commands on
/// stdin, one reply line each on stdout:
///   emit        re-emit            -> ok <ms> | error <msg>
///   emit force  clear stat caches, re-emit
///   ping                           -> pong
///   quit | exit                    -> bye (exit 0)
/// EOF also exits 0. Errors never kill the session.
fn serve(cmd: &str, paths: &[&std::path::Path], out_dir: &std::path::Path) -> ! {
    use std::io::{BufRead, Write};
    resident::set_enabled(true);
    let stdout = std::io::stdout();
    let mut out = stdout.lock();
    match initial_emit(cmd, paths, out_dir) {
        Ok(ms) => {
            let _ = writeln!(out, "ready ok {ms}");
        }
        Err(e) => {
            let _ = writeln!(out, "ready error {}", one_line(&e));
        }
    }
    let _ = out.flush();
    let stdin = std::io::stdin();
    for line in stdin.lock().lines() {
        let Ok(line) = line else { break };
        match line.trim() {
            "emit" | "emit force" => {
                if line.trim() == "emit force" {
                    resident::clear_stat_caches();
                }
                match emit_resident(cmd, paths, out_dir) {
                    Ok(ms) => {
                        let _ = writeln!(out, "ok {ms}");
                    }
                    Err(e) => {
                        let _ = writeln!(out, "error {}", one_line(&e));
                    }
                }
            }
            "ping" => {
                let _ = writeln!(out, "pong");
            }
            "quit" | "exit" => {
                let _ = writeln!(out, "bye");
                let _ = out.flush();
                std::process::exit(0);
            }
            "" => continue,
            other => {
                let _ = writeln!(out, "error unknown command `{}`", one_line(other));
            }
        }
        let _ = out.flush();
    }
    std::process::exit(0);
}

/// Watch mode: resident emit, then poll the manifest's
/// source files (mtime+len) and re-emit on change,
/// printing `ok <ms>` / `error <msg>` per emit. Runs
/// until killed. Poll interval:
/// RATCHET_FRONTEND_WATCH_MS (default 100).
fn watch(cmd: &str, paths: &[&std::path::Path], out_dir: &std::path::Path) -> ! {
    use std::io::Write;
    resident::set_enabled(true);
    let stdout = std::io::stdout();
    let mut out = stdout.lock();
    let poll_ms: u64 = std::env::var("RATCHET_FRONTEND_WATCH_MS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(100);
    let snapshot = |out_dir: &std::path::Path| -> Vec<(String, u64, std::time::SystemTime)> {
        let manifest = out_dir.join(".ratchet-cache/source_manifest.json");
        let Ok(text) = std::fs::read_to_string(&manifest) else {
            return Vec::new();
        };
        let Ok(v) = serde_json::from_str::<serde_json::Value>(&text) else {
            return Vec::new();
        };
        let mut snap = Vec::new();
        if let Some(files) = v.get("files").and_then(|f| f.as_array()) {
            for f in files {
                if let Some(p) = f.get(0).and_then(|p| p.as_str()) {
                    let md = std::fs::metadata(p).ok();
                    snap.push((
                        p.to_string(),
                        md.as_ref().map(|m| m.len()).unwrap_or(0),
                        md.and_then(|m| m.modified().ok())
                            .unwrap_or(std::time::SystemTime::UNIX_EPOCH),
                    ));
                }
            }
        }
        snap
    };
    // Snapshot before the initial emit/warm so an edit
    // landing during warm-up is seen by the first poll.
    let pre_snap = snapshot(out_dir);
    match initial_emit(cmd, paths, out_dir) {
        Ok(ms) => {
            let _ = writeln!(out, "ready ok {ms}");
        }
        Err(e) => {
            let _ = writeln!(out, "ready error {}", one_line(&e));
        }
    }
    let _ = out.flush();
    let mut snap = if pre_snap.is_empty() {
        snapshot(out_dir)
    } else {
        pre_snap
    };
    loop {
        std::thread::sleep(std::time::Duration::from_millis(poll_ms));
        let now = snapshot(out_dir);
        // Empty snapshot (no manifest yet, e.g. first emit
        // failed): retry emit each poll until it succeeds.
        if now == snap && !now.is_empty() {
            continue;
        }
        // Debounce: wait one more interval so a burst of
        // saves lands as one emit.
        std::thread::sleep(std::time::Duration::from_millis(poll_ms));
        match emit_resident(cmd, paths, out_dir) {
            Ok(ms) => {
                let _ = writeln!(out, "ok {ms}");
            }
            Err(e) => {
                let _ = writeln!(out, "error {}", one_line(&e));
            }
        }
        let _ = out.flush();
        snap = snapshot(out_dir);
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let cmd = args.get(1).map(String::as_str).unwrap_or("");
    if matches!(cmd, "--version" | "-V" | "version") {
        println!("ratchet-frontend {VERSION}");
        return;
    }
    let model = args
        .get(2)
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("../../crates/ratchet-stdlib/src/pipeline.rs"));
    let out_dir = args
        .get(3)
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("/tmp/retire_m0"));
    let extra = args.get(4).map(PathBuf::from);

    if cmd == "build" {
        if let Err(e) = build_cmd::build(&args[2..]) {
            eprintln!("error: {e}");
            std::process::exit(1);
        }
        return;
    }
    if cmd == "serve" || cmd == "watch" {
        let emit = args.get(2).map(String::as_str).unwrap_or("");
        let model = args.get(3).map(PathBuf::from).unwrap_or_else(|| usage());
        let out_dir = args.get(4).map(PathBuf::from).unwrap_or_else(|| usage());
        let extra = args.get(5).map(PathBuf::from);
        let mut paths: Vec<&std::path::Path> = vec![model.as_path()];
        if let Some(e) = &extra {
            paths.push(e.as_path());
        }
        if cmd == "serve" {
            serve(emit, &paths, &out_dir);
        } else {
            watch(emit, &paths, &out_dir);
        }
    }

    let mut paths: Vec<&std::path::Path> = vec![model.as_path()];
    if let Some(e) = &extra {
        paths.push(e.as_path());
    }

    match cmd {
        "emit" => {
            let t = Instant::now();
            if let Err(e) = check::check_paths(&paths) {
                eprintln!("error: {e}");
                std::process::exit(1);
            }
            if std::env::var_os("RATCHET_FRONTEND_TIMING").is_some() {
                eprintln!("timing check: {:.3}s", t.elapsed().as_secs_f64());
            }
            if let Err(e) = stub::emit_crate(&paths, &out_dir) {
                eprintln!("error: {e}");
                std::process::exit(1);
            }
            println!("emitted {}", out_dir.display());
        }
        "emit-tb" => {
            if let Err(e) = stub::emit_crate_tb(&paths, &out_dir) {
                eprintln!("error: {e}");
                std::process::exit(1);
            }
            println!("emitted {}", out_dir.display());
        }
        "run-tb" => {
            if let Err(e) = stub::emit_crate_tb(&paths, &out_dir) {
                eprintln!("error: {e}");
                std::process::exit(1);
            }
            let status = Command::new("cargo")
                .arg("test")
                .current_dir(&out_dir)
                .status()
                .expect("spawn cargo test");
            if !status.success() {
                std::process::exit(status.code().unwrap_or(1));
            }
        }
        "emit-tree-tb" => {
            if let Err(e) = stub::emit_crate_tree_tb(&paths, &out_dir) {
                eprintln!("error: {e}");
                std::process::exit(1);
            }
            println!("emitted {}", out_dir.display());
        }
        "run-tree-tb" => {
            if let Err(e) = stub::emit_crate_tree_tb(&paths, &out_dir) {
                eprintln!("error: {e}");
                std::process::exit(1);
            }
            let status = Command::new("cargo")
                .arg("test")
                .current_dir(&out_dir)
                .status()
                .expect("spawn cargo test");
            if !status.success() {
                std::process::exit(status.code().unwrap_or(1));
            }
        }
        "emit-tree" => {
            let t = Instant::now();
            if let Err(e) = check::check_paths(&paths) {
                eprintln!("error: {e}");
                std::process::exit(1);
            }
            if std::env::var_os("RATCHET_FRONTEND_TIMING").is_some() {
                eprintln!("timing check: {:.3}s", t.elapsed().as_secs_f64());
            }
            if let Err(e) = stub::emit_crate_tree(&paths, &out_dir) {
                eprintln!("error: {e}");
                std::process::exit(1);
            }
            println!("emitted {}", out_dir.display());
        }
        "emit-wasm" | "emit-tree-wasm" | "emit-tb-wasm" | "emit-tree-tb-wasm" => {
            let tree = cmd.starts_with("emit-tree");
            let tb = cmd.contains("-tb-");
            // Mirror native: TB emits skip the driver checks.
            if !tb {
                if let Err(e) = check::check_paths(&paths) {
                    eprintln!("error: {e}");
                    std::process::exit(1);
                }
            }
            if let Err(e) = stub::emit_wasm(&paths, &out_dir, tree, tb) {
                eprintln!("error: {e}");
                std::process::exit(1);
            }
        }
        "summary-differential" | "summary-differential-tree"
        | "summary-differential-tree-tb"
        | "registration-differential" | "registration-differential-tree"
        | "registration-differential-tree-tb" => {
            let tree = cmd.contains("-tree");
            let tb = cmd.ends_with("-tb");
            // paths[1] is the out_dir slot for emits; here
            // the optional second path is an extra source.
            let mut srcs: Vec<&std::path::Path> = vec![model.as_path()];
            if args.get(3).is_some() {
                srcs.push(out_dir.as_path());
            }
            let run = if cmd.starts_with("registration") {
                stub::registration_differential(&srcs, tree, tb)
            } else {
                stub::summary_differential(&srcs, tree, tb)
            };
            match run {
                Ok(msg) => println!("{msg}"),
                Err(e) => {
                    eprintln!("{e}");
                    std::process::exit(1);
                }
            }
        }
        "elaborate-json" => match schedule::elaborate_json(&model) {
            Ok(msg) => println!("{msg}"),
            Err(e) => {
                println!("error: {e}");
                std::process::exit(1);
            }
        },
        "schedule" | "schedule-tree" | "schedule-tb" | "schedule-tree-tb" => {
            let tree = cmd.contains("-tree");
            let tb = cmd.ends_with("-tb");
            match schedule::schedule_listing(&[model.as_path()], tree, tb, &out_dir) {
                Ok(msg) => println!("{msg}"),
                Err(e) => {
                    println!("error: {e}");
                    std::process::exit(1);
                }
            }
        }
        "check" => {
            if let Err(e) = check::check_paths(&paths) {
                eprintln!("error: {e}");
                std::process::exit(1);
            }
            println!("ok");
        }
        "run-tree" => {
            if let Err(e) = stub::emit_crate_tree(&paths, &out_dir) {
                eprintln!("error: {e}");
                std::process::exit(1);
            }
            let status = Command::new("cargo")
                .arg("test")
                .current_dir(&out_dir)
                .status()
                .expect("spawn cargo test");
            if !status.success() {
                std::process::exit(status.code().unwrap_or(1));
            }
        }
        "run" => {
            if let Err(e) = stub::emit_crate(&paths, &out_dir) {
                eprintln!("error: {e}");
                std::process::exit(1);
            }
            let status = Command::new("cargo")
                .arg("test")
                .current_dir(&out_dir)
                .status()
                .expect("spawn cargo test");
            if !status.success() {
                std::process::exit(status.code().unwrap_or(1));
            }
        }
        _ => usage(),
    }
}
