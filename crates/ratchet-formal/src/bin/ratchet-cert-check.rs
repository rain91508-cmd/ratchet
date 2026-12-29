//! `ratchet-cert-check` — independently check proof
//! certificates (`ratchet.proof-cert/1` JSON, see
//! `ratchet_formal::cert`) without trusting the engines
//! that produced them.
//!
//! Usage:
//!   ratchet-cert-check [--lean[=PROGRAM]] CERT.json [...]
//!
//! `-` as an input reads stdin. Each certificate prints
//! one summary line. Exit code: 0 when every certificate
//! is Checked, 1 when any is Unchecked (verdict stands on
//! the engine pair, reason named), 2 on any Failed check
//! or named refusal (wrong schema, hash mismatch,
//! malformed JSON). `--lean` also kernel-checks an
//! attached Lean export (program default `lean` or
//! `$RATCHET_FORMAL_LEAN`); SAT model replay needs the
//! originating `Query` and is library-only, named in the
//! summary when it is the unchecked reason.

use ratchet_formal::cert::{
    check_certificate, check_certificate_with_lean, CertCheckStatus, ProofCertificate,
};
use std::io::Read;
use std::process::ExitCode;

const USAGE: &str = "usage: ratchet-cert-check [--lean[=PROGRAM]] CERT.json [...]\n  - reads one certificate from stdin; exit 0 checked, 1 unchecked, 2 failed/refused";

fn run() -> Result<u8, String> {
    let mut lean: Option<Option<String>> = None;
    let mut inputs: Vec<String> = Vec::new();
    for arg in std::env::args().skip(1) {
        match arg.as_str() {
            "-h" | "--help" => {
                println!("{USAGE}");
                return Ok(0);
            }
            "--lean" => lean = Some(None),
            _ if arg.starts_with("--lean=") => {
                lean = Some(Some(arg["--lean=".len()..].to_string()));
            }
            _ if arg.starts_with('-') && arg != "-" => {
                return Err(format!("unknown option `{arg}`\n{USAGE}"));
            }
            _ => inputs.push(arg),
        }
    }
    if inputs.is_empty() {
        return Err(format!("no certificate inputs\n{USAGE}"));
    }
    let mut worst = 0u8;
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
        let cert = ProofCertificate::from_json(&text).map_err(|e| format!("{input}: {e}"))?;
        let report = match &lean {
            Some(program) => check_certificate_with_lean(&cert, None, program.as_deref()),
            None => check_certificate(&cert, None),
        };
        println!("{}: {}", cert.name, report.summary());
        worst = worst.max(match report.status {
            CertCheckStatus::Checked => 0,
            CertCheckStatus::Unchecked => 1,
            CertCheckStatus::Failed => 2,
        });
    }
    Ok(worst)
}

fn main() -> ExitCode {
    match run() {
        Ok(code) => ExitCode::from(code),
        Err(e) => {
            eprintln!("ratchet-cert-check: {e}");
            ExitCode::from(2)
        }
    }
}
