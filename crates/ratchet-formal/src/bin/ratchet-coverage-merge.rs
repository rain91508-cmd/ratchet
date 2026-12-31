//! `ratchet-coverage-merge` — consolidate coverage run
//! exports (`ratchet.coverage/1` JSON, or per-instance
//! `ratchet.coverage-instances/1` JSON; see
//! `ratchet_formal::coverage`) from multiple runs of the
//! same covergroup into one full test-run coverage
//! report. Inputs must all carry one schema; mixing
//! schemas refuses by name.
//!
//! Usage:
//!   ratchet-coverage-merge [--format json|ucis]
//!       [-o OUT] IN1.json [IN2.json ...]
//!
//! `-` as an input reads stdin. Without `-o`, the
//! consolidated report goes to stdout: JSON of the input
//! schema by default, UCIS 1.0 XML with `--format ucis`.
//! Counts/samples sum,
//! hit/total/percents recompute; definition mismatch,
//! wrong schema, or malformed input is a named refusal on
//! stderr with exit code 2 (never a partial merge).

use std::io::Read;
use std::process::ExitCode;

const USAGE: &str = "usage: ratchet-coverage-merge [--format json|ucis] [-o OUT] IN1.json [IN2.json ...]\n  - reads one input from stdin; without -o, output is stdout";

fn run() -> Result<(), String> {
    let mut out_path: Option<String> = None;
    let mut format = "json".to_string();
    let mut inputs: Vec<String> = Vec::new();
    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "-h" | "--help" => {
                println!("{USAGE}");
                return Ok(());
            }
            "-o" | "--out" => {
                out_path = Some(
                    args.next()
                        .ok_or_else(|| format!("-o needs a path\n{USAGE}"))?,
                );
            }
            _ if arg.starts_with("--out=") => {
                out_path = Some(arg["--out=".len()..].to_string());
            }
            "--format" => {
                format = args
                    .next()
                    .ok_or_else(|| format!("--format needs json|ucis\n{USAGE}"))?;
            }
            _ if arg.starts_with("--format=") => {
                format = arg["--format=".len()..].to_string();
            }
            _ if arg.starts_with('-') && arg != "-" => {
                return Err(format!("unknown option `{arg}`\n{USAGE}"));
            }
            _ => inputs.push(arg),
        }
    }
    if inputs.is_empty() {
        return Err(format!("no input JSON reports\n{USAGE}"));
    }
    let mut texts: Vec<String> = Vec::new();
    for input in &inputs {
        let text = if input == "-" {
            let mut buf = String::new();
            std::io::stdin()
                .read_to_string(&mut buf)
                .map_err(|e| format!("reading stdin: {e}"))?;
            buf
        } else {
            std::fs::read_to_string(input).map_err(|e| format!("reading `{input}`: {e}"))?
        };
        texts.push(text);
    }
    let refs: Vec<&str> = texts.iter().map(|t| t.as_str()).collect();
    let per_instance = texts[0].contains("\"ratchet.coverage-instances/1\"");
    let merged = match (format.as_str(), per_instance) {
        ("json", false) => ratchet_formal::coverage::merge_coverage_json(&refs),
        ("ucis", false) => ratchet_formal::coverage::merge_coverage_ucis_xml(&refs),
        ("json", true) => ratchet_formal::coverage::merge_per_instance_coverage_json(&refs),
        ("ucis", true) => ratchet_formal::coverage::merge_per_instance_coverage_ucis_xml(&refs),
        (other, _) => {
            return Err(format!(
                "unknown format `{other}` (want json|ucis)\n{USAGE}"
            ));
        }
    }
    .map_err(|e| e.to_string())?;
    match out_path {
        Some(path) => {
            let text = if merged.ends_with('\n') {
                merged.clone()
            } else {
                format!("{merged}\n")
            };
            std::fs::write(&path, text).map_err(|e| format!("writing `{path}`: {e}"))
        }
        None => {
            print!("{merged}");
            if !merged.ends_with('\n') {
                println!();
            }
            Ok(())
        }
    }
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(msg) => {
            eprintln!("ratchet-coverage-merge: {msg}");
            ExitCode::from(2)
        }
    }
}
