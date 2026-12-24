//! Auto-narrow analysis / transform tool:
//! `cargo run -p ratchet-autosynth --example narrow --
//! <in.rs> [--param DEPTH=64] [--bound free_count<=DEPTH]
//! [--saturate NAME] [--formal NAME]
//! [--transform out.rs report.md]`.
//!
//! Without `--transform`, prints the narrowing analysis
//! (every `usize`/`u64` site: proven/obligated interval,
//! width, discharge rung, keep-wide reason). With it, also
//! transforms with narrowing enabled and writes the synth
//! source + obligations/delta report.

use ratchet_autosynth::{
    analyze_source, transform_source, AutoConfig, BoundFact, BoundSource, NarrowConfig,
};

fn main() {
    let mut args: Vec<String> = Vec::new();
    let mut narrow = NarrowConfig {
        enabled: true,
        ..NarrowConfig::default()
    };
    let mut transform_out: Option<(String, String)> = None;
    let mut it = std::env::args().skip(1);
    while let Some(arg) = it.next() {
        match arg.as_str() {
            "--param" => {
                let v = it.next().expect("--param NAME=VALUE");
                let (name, value) = v.split_once('=').expect("--param NAME=VALUE");
                narrow
                    .param_values
                    .push((name.to_string(), value.parse().expect("param value u64")));
            }
            "--bound" => {
                let v = it.next().expect("--bound target<=BOUND");
                let target = v
                    .split(|c| c == '<' || c == '>')
                    .next()
                    .unwrap_or("")
                    .trim()
                    .to_string();
                narrow.bound_facts.push(BoundFact {
                    target,
                    predicate: v,
                    source: BoundSource::Config,
                    width: None,
                });
            }
            "--saturate" => narrow
                .saturate_sites
                .push(it.next().expect("--saturate NAME")),
            "--formal" => narrow.formal_sites.push(it.next().expect("--formal NAME")),
            "--transform" => {
                let out = it.next().expect("--transform out.rs report.md");
                let report = it.next().expect("--transform out.rs report.md");
                transform_out = Some((out, report));
            }
            _ => args.push(arg),
        }
    }
    if args.len() != 1 {
        eprintln!(
            "usage: narrow <in.rs> [--param NAME=VALUE] [--bound target<=BOUND] \
             [--saturate NAME] [--formal NAME] [--transform out.rs report.md]"
        );
        std::process::exit(2);
    }
    let source = std::fs::read_to_string(&args[0]).unwrap_or_else(|e| {
        eprintln!("{}: {e}", args[0]);
        std::process::exit(1);
    });
    match analyze_source(&args[0], &source, &narrow) {
        Ok(analysis) => print!("{}", analysis.render_markdown()),
        Err(e) => {
            eprintln!("{e}");
            std::process::exit(1);
        }
    }
    if let Some((out_path, report_path)) = transform_out {
        let config = AutoConfig {
            narrow,
            ..AutoConfig::default()
        };
        match transform_source(&args[0], &source, &config) {
            Ok(out) => {
                std::fs::write(&out_path, &out.source).expect("write transformed source");
                std::fs::write(&report_path, out.report.render_markdown()).expect("write report");
                eprintln!("wrote {out_path} and {report_path}");
            }
            Err(e) => {
                eprintln!("{e}");
                std::process::exit(1);
            }
        }
    }
}
