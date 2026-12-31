//! `ratchet-formal-signoff` — the signoff / impact /
//! requirements dogfood gate (see
//! `ratchet_formal::dogfood`): discharges the
//! PipeValidCL obligations fresh, traces the committed
//! requirement set, and diffs auto-extracted impact
//! inputs against the committed baseline manifest.
//!
//! Usage:
//!   ratchet-formal-signoff [--requirements PATH]
//!       [--baseline PATH] [--out DIR]
//!       [--update-baseline]
//!   ratchet-formal-signoff --print-requirements
//!
//! Defaults are the committed `formal-signoff/` paths
//! relative to the working directory (the repo root in
//! CI). Exit code: 0 ready, 1 completed but not ready
//! (failures named on stdout, artifacts still written),
//! 2 named refusal (malformed requirements/baseline,
//! dangling evidence, discharge error).

use ratchet_formal::dogfood::{dogfood_requirement_set, run_dogfood_signoff, DogfoodOptions};
use ratchet_formal::SolverConfig;
use std::path::PathBuf;
use std::process::ExitCode;

const USAGE: &str = "usage: ratchet-formal-signoff [--requirements PATH] \
[--baseline PATH] [--out DIR] [--update-baseline]\n       \
ratchet-formal-signoff --print-requirements\n  \
exit 0 ready, 1 not ready (failures named), 2 refused";

fn run() -> Result<u8, String> {
    let mut options = DogfoodOptions {
        requirements: PathBuf::from("formal-signoff/requirements.json"),
        baseline: PathBuf::from("formal-signoff/manifest.json"),
        out_dir: PathBuf::from("formal-signoff/out"),
        update_baseline: false,
        solver: SolverConfig::from_env()?,
    };
    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        let mut value = |flag: &str| -> Result<PathBuf, String> {
            args.next()
                .map(PathBuf::from)
                .ok_or_else(|| format!("{flag} needs a path\n{USAGE}"))
        };
        match arg.as_str() {
            "-h" | "--help" => {
                println!("{USAGE}");
                return Ok(0);
            }
            "--print-requirements" => {
                println!("{}", dogfood_requirement_set().to_json());
                return Ok(0);
            }
            "--requirements" => options.requirements = value("--requirements")?,
            "--baseline" => options.baseline = value("--baseline")?,
            "--out" => options.out_dir = value("--out")?,
            "--update-baseline" => options.update_baseline = true,
            _ if arg.starts_with("--requirements=") => {
                options.requirements = PathBuf::from(&arg["--requirements=".len()..]);
            }
            _ if arg.starts_with("--baseline=") => {
                options.baseline = PathBuf::from(&arg["--baseline=".len()..]);
            }
            _ if arg.starts_with("--out=") => {
                options.out_dir = PathBuf::from(&arg["--out=".len()..]);
            }
            _ => return Err(format!("unknown argument `{arg}`\n{USAGE}")),
        }
    }
    let report = run_dogfood_signoff(&options)?;
    println!("{}", report.summary());
    println!(
        "artifacts: {} (signoff.json/txt, requirement-trace.json/txt, \
         impact-selection.txt, manifest.json)",
        options.out_dir.display()
    );
    if report.baseline_updated {
        println!("baseline updated: {}", options.baseline.display());
    }
    Ok(if report.ready { 0 } else { 1 })
}

fn main() -> ExitCode {
    match run() {
        Ok(code) => ExitCode::from(code),
        Err(e) => {
            eprintln!("ratchet-formal-signoff: {e}");
            ExitCode::from(2)
        }
    }
}
