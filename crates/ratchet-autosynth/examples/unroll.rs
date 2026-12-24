//! Bounded-unroll transform tool (SPEC §13 v0.27):
//! `cargo run -p ratchet-autosynth --example unroll --
//! <in.rs> [--bound TARGET=EXPR] [--param NAME=VALUE]
//! [--formal NAME] [--saturate NAME] [--max-unroll N]
//! [--transform out.rs report.md]`.
//!
//! Without `--transform`, prints the obligations/delta
//! report (every unroll site: bound source, rung, blowup).
//! With it, also writes the transformed synth source.

use ratchet_autosynth::{transform_source, AutoConfig, UnrollBound, UnrollConfig};

fn main() {
    let mut args: Vec<String> = Vec::new();
    let mut unroll = UnrollConfig {
        enabled: true,
        ..UnrollConfig::default()
    };
    let mut transform_out: Option<(String, String)> = None;
    let mut it = std::env::args().skip(1);
    while let Some(arg) = it.next() {
        match arg.as_str() {
            "--bound" => {
                let v = it.next().expect("--bound TARGET=EXPR");
                let (target, bound) = v.split_once('=').expect("--bound TARGET=EXPR");
                unroll
                    .bounds
                    .push(UnrollBound::new(target.to_string(), bound.to_string()));
            }
            "--param" => {
                let v = it.next().expect("--param NAME=VALUE");
                let (name, value) = v.split_once('=').expect("--param NAME=VALUE");
                unroll
                    .param_values
                    .push((name.to_string(), value.parse().expect("param value u64")));
            }
            "--formal" => unroll.formal_sites.push(it.next().expect("--formal NAME")),
            "--saturate" => unroll
                .saturate_sites
                .push(it.next().expect("--saturate NAME")),
            "--max-unroll" => {
                unroll.max_unroll = it
                    .next()
                    .expect("--max-unroll N")
                    .parse()
                    .expect("max-unroll u64")
            }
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
            "usage: unroll <in.rs> [--bound TARGET=EXPR] [--param NAME=VALUE] \
             [--formal NAME] [--saturate NAME] [--max-unroll N] \
             [--transform out.rs report.md]"
        );
        std::process::exit(2);
    }
    let source = std::fs::read_to_string(&args[0]).unwrap_or_else(|e| {
        eprintln!("{}: {e}", args[0]);
        std::process::exit(1);
    });
    let config = AutoConfig {
        unroll,
        ..AutoConfig::default()
    };
    match transform_source(&args[0], &source, &config) {
        Ok(out) => {
            print!("{}", out.report.render_markdown());
            if let Some((out_path, report_path)) = transform_out {
                std::fs::write(&out_path, &out.source).expect("write transformed source");
                std::fs::write(&report_path, out.report.render_markdown()).expect("write report");
                eprintln!("wrote {out_path} and {report_path}");
            }
        }
        Err(e) => {
            eprintln!("{e}");
            std::process::exit(1);
        }
    }
}
