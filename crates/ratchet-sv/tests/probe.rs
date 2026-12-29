//! Probe layers SV emission (spec §1, ruled Q8/Q9): strip is the
//! default and emits nothing; ports/bind are per-layer emission
//! policy. The computed expr lowers over settled field versions
//! at the end of the ONCE comb, matching CL end-of-tick sampling.

use ratchet_sv::{emit, EmitConfig, ProbePolicy, SourceFile};

const SRC: &str = r#"
use ratchet::{cl_component, cl_impl, Next, Pending, Probe};

#[cl_component(synth)]
pub struct FetchCL {
    #[state(default = 0)]
    pub pc: u64,
    #[next]
    pub pc_next: Next<u64>,
    #[pending(vis = bypass)]
    pub redir: Pending<u64>,
    pub base: u64,
    #[probe(layer = "debug", expr = self.pc + self.base)]
    pub pc_probe: Probe<u64>,
    #[probe(layer = "perf", expr = self.pc.wrapping_mul(2))]
    pub pc_x2: Probe<u64>,
}
impl FetchCL {
    pub fn construct(base: u64) -> Self { Self::cl_new(base) }
}
#[cl_impl]
impl FetchCL {
    #[callee(vis = bypass)]
    pub fn redirect(&mut self, v: u64) { self.redir.set(v); }
    #[once]
    pub fn step(&mut self) {
        if self.redir.valid() {
            self.pc_next.set(self.redir.consume());
        } else {
            self.pc_next.set(self.pc + 4);
        }
    }
}
"#;

const SRC_NO_PROBE: &str = r#"
use ratchet::{cl_component, cl_impl, Next, Pending};

#[cl_component(synth)]
pub struct FetchCL {
    #[state(default = 0)]
    pub pc: u64,
    #[next]
    pub pc_next: Next<u64>,
    #[pending(vis = bypass)]
    pub redir: Pending<u64>,
    pub base: u64,
}
impl FetchCL {
    pub fn construct(base: u64) -> Self { Self::cl_new(base) }
}
#[cl_impl]
impl FetchCL {
    #[callee(vis = bypass)]
    pub fn redirect(&mut self, v: u64) { self.redir.set(v); }
    #[once]
    pub fn step(&mut self) {
        if self.redir.valid() {
            self.pc_next.set(self.redir.consume());
        } else {
            self.pc_next.set(self.pc + 4);
        }
    }
}
"#;

fn cfg() -> EmitConfig {
    EmitConfig::new("FetchCL").config_value("base", "4096")
}

#[test]
fn strip_default_emits_nothing() {
    let with = emit(&[SourceFile::new("fetch.rs", SRC)], &cfg()).expect("emit strip");
    let without =
        emit(&[SourceFile::new("fetch.rs", SRC_NO_PROBE)], &cfg()).expect("emit plain");
    assert_eq!(with.sv, without.sv, "strip = identical SV");
    assert!(with.probe_ports.is_empty());
    assert!(with.shapes.contains("probe-strip"));
}

#[test]
fn ports_policy_per_layer() {
    let out = emit(
        &[SourceFile::new("fetch.rs", SRC)],
        &cfg().probe_layer("debug", ProbePolicy::Ports),
    )
    .expect("emit ports");
    assert!(out.sv.contains("output logic [63:0] probe_pc_probe"), "{}", out.sv);
    assert!(out.sv.contains("probe_pc_probe ="), "{}", out.sv);
    assert!(!out.sv.contains("probe_pc_x2"), "perf layer strips: {}", out.sv);
    assert_eq!(out.probe_ports.len(), 1);
    assert_eq!(out.probe_ports[0].layer, "debug");
    assert_eq!(out.probe_ports[0].width, 64);
    assert!(out.shapes.contains("probe-ports"));
}

#[test]
fn bind_policy_per_layer() {
    let out = emit(
        &[SourceFile::new("fetch.rs", SRC)],
        &cfg()
            .probe_layer("debug", ProbePolicy::Bind)
            .probe_layer("perf", ProbePolicy::Ports),
    )
    .expect("emit bind");
    assert!(out.sv.contains("module FetchCL_probe_debug"), "{}", out.sv);
    assert!(
        out.sv.contains("bind FetchCL FetchCL_probe_debug u_probe_debug (.probe_pc_probe(probe_pc_probe_w));"),
        "{}",
        out.sv
    );
    assert!(out.sv.contains("output logic [63:0] probe_pc_x2"), "{}", out.sv);
    assert_eq!(out.probe_ports.len(), 2);
    assert!(out.shapes.contains("probe-bind"));
}

#[test]
fn unknown_layer_policy_is_named_error() {
    let err = emit(
        &[SourceFile::new("fetch.rs", SRC)],
        &cfg().probe_layer("debg", ProbePolicy::Ports),
    )
    .expect_err("unknown layer must error");
    assert!(err.to_string().contains("undeclared layer"), "{err}");
    assert!(err.to_string().contains("debug"), "{err}");
}

#[test]
fn probe_read_in_body_is_named_error() {
    let src = SRC.replace(
        "self.pc_next.set(self.pc + 4);",
        "self.pc_next.set(self.pc_probe.sample().unwrap_or(0));",
    );
    let err = emit(&[SourceFile::new("fetch.rs", &src)], &cfg())
        .expect_err("probe read must error");
    assert!(err.to_string().contains("probe"), "{err}");
}

#[test]
fn ports_and_bind_sv_lints_clean() {
    // Tool check when available (oss-cad PATH in CI/dev);
    // absence skips, matching the equivalence harness policy.
    let verilator = std::env::var("RATCHET_SV_VERILATOR").ok().or_else(|| {
        std::env::var_os("PATH").and_then(|paths| {
            std::env::split_paths(&paths)
                .map(|d| d.join("verilator"))
                .find(|p| p.exists())
                .map(|p| p.to_string_lossy().into_owned())
        })
    });
    let Some(verilator) = verilator else {
        eprintln!("SKIP probe lint: verilator not found");
        return;
    };
    let out = emit(
        &[SourceFile::new("fetch.rs", SRC)],
        &cfg()
            .probe_layer("debug", ProbePolicy::Bind)
            .probe_layer("perf", ProbePolicy::Ports),
    )
    .expect("emit bind+ports");
    let dir = std::env::temp_dir().join(format!("ratchet-probe-lint-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("fetch.sv");
    std::fs::write(&path, &out.sv).unwrap();
    let res = std::process::Command::new(&verilator)
        .args(["--lint-only", "--top-module", "FetchCL"])
        .arg(&path)
        .output()
        .expect("run verilator");
    assert!(
        res.status.success(),
        "verilator lint failed:\n{}",
        String::from_utf8_lossy(&res.stderr)
    );
    let _ = std::fs::remove_dir_all(&dir);
}

// ---------- force/release (Q7): rw probes in SV ----------

const SRC_RW: &str = r#"
use ratchet::{cl_component, cl_impl, Next, Pending, Probe};

#[cl_component(synth)]
pub struct FetchCL {
    #[state(default = 0)]
    pub pc: u64,
    #[next]
    pub pc_next: Next<u64>,
    #[pending(vis = bypass)]
    pub redir: Pending<u64>,
    pub base: u64,
    #[probe(rw, layer = "debug", target = self.pc)]
    pub pc_force: Probe<u64>,
    #[probe(rw, layer = "debug", target = self.redir)]
    pub redir_force: Probe<u64>,
    #[probe(rw, layer = "perf", target = self.pc_next)]
    pub next_force: Probe<u64>,
}
impl FetchCL {
    pub fn construct(base: u64) -> Self { Self::cl_new(base) }
}
#[cl_impl]
impl FetchCL {
    #[callee(vis = bypass)]
    pub fn redirect(&mut self, v: u64) { self.redir.set(v); }
    #[once]
    pub fn step(&mut self) {
        if self.redir.valid() {
            self.pc_next.set(self.redir.consume());
        } else {
            self.pc_next.set(self.pc + 4);
        }
    }
}
"#;

#[test]
fn rw_strip_default_emits_nothing() {
    let with = emit(&[SourceFile::new("fetch.rs", SRC_RW)], &cfg()).expect("emit rw strip");
    let without =
        emit(&[SourceFile::new("fetch.rs", SRC_NO_PROBE)], &cfg()).expect("emit plain");
    assert_eq!(with.sv, without.sv, "rw strip = identical SV");
    assert!(with.probe_ports.is_empty());
    assert!(with.shapes.contains("probe-rw"), "{:?}", with.shapes);
}

#[test]
fn rw_ports_observe_target_no_force_input() {
    let out = emit(
        &[SourceFile::new("fetch.rs", SRC_RW)],
        &cfg().probe_layer("debug", ProbePolicy::Ports),
    )
    .expect("emit rw ports");
    assert!(out.sv.contains("output logic [63:0] probe_pc_force"), "{}", out.sv);
    assert!(out.sv.contains("probe_pc_force = pc_q;"), "{}", out.sv);
    assert!(out.sv.contains("probe_redir_force ="), "{}", out.sv);
    assert!(
        out.sv.contains("rw target=pc (force: CL-sim only, no SV force input)"),
        "{}",
        out.sv
    );
    assert!(!out.sv.contains("force_en"), "no SV force input: {}", out.sv);
    assert!(!out.sv.contains("probe_next_force"), "perf strips: {}", out.sv);
    assert_eq!(out.probe_ports.len(), 2);
    assert!(out.probe_ports.iter().all(|pp| pp.rw));
    assert_eq!(out.probe_ports[0].target.as_deref(), Some("pc"));
    assert_eq!(out.probe_ports[1].target.as_deref(), Some("redir"));
    // Observation must not carry the peek fault assertion: the
    // payload version is read directly.
    assert!(
        !out.sv.contains("peek() on invalid Pending slot redir\")\n            assert"),
        "{}",
        out.sv
    );
}

#[test]
fn rw_bind_observe_target() {
    let out = emit(
        &[SourceFile::new("fetch.rs", SRC_RW)],
        &cfg().probe_layer("perf", ProbePolicy::Bind),
    )
    .expect("emit rw bind");
    assert!(out.sv.contains("module FetchCL_probe_perf"), "{}", out.sv);
    assert!(out.sv.contains("probe_next_force_w"), "{}", out.sv);
    assert_eq!(out.probe_ports.len(), 1);
    assert!(out.probe_ports[0].rw);
    assert_eq!(out.probe_ports[0].target.as_deref(), Some("pc_next"));
}

#[test]
fn rw_computed_expr_is_named_error() {
    let src = SRC_RW.replace(
        "target = self.pc)]",
        "expr = self.pc + 1)]",
    );
    let err = emit(&[SourceFile::new("fetch.rs", &src)], &cfg())
        .expect_err("rw + expr must error");
    assert!(err.to_string().contains("not invertible"), "{err}");
}

#[test]
fn rw_config_target_is_named_error() {
    let src = SRC_RW.replace("target = self.pc)]", "target = self.base)]");
    let err = emit(&[SourceFile::new("fetch.rs", &src)], &cfg())
        .expect_err("rw config target must error");
    assert!(err.to_string().contains("rw target"), "{err}");
}

// ---- Stateful probes: always strip ----
//
// A `#[probe(state, ..)]` accumulator has no SV storage to
// observe: it strips under every layer policy (ports/bind
// included), and `probe!(..)` updates strip with it, so the
// emitted SV is byte-identical to the same component without
// the accumulator.

const SRC_STATE: &str = r#"
use ratchet::{cl_component, cl_impl, probe, Next, Pending, Probe, ProbeState};

#[cl_component(synth)]
pub struct FetchCL {
    #[state(default = 0)]
    pub pc: u64,
    #[next]
    pub pc_next: Next<u64>,
    #[pending(vis = bypass)]
    pub redir: Pending<u64>,
    pub base: u64,
    #[probe(layer = "perf", expr = self.pc.wrapping_mul(2))]
    pub pc_x2: Probe<u64>,
    #[probe(state, layer = "perf", default = 0)]
    pub cycles: ProbeState<u64>,
    #[probe(state, layer = "perf", default = 0)]
    pub peak: ProbeState<u64>,
}
impl FetchCL {
    pub fn construct(base: u64) -> Self { Self::cl_new(base) }
}
#[cl_impl]
impl FetchCL {
    #[callee(vis = bypass)]
    pub fn redirect(&mut self, v: u64) {
        probe!(self.peak = self.peak.max(v));
        self.redir.set(v);
    }
    #[once]
    pub fn step(&mut self) {
        probe!(self.cycles += 1);
        if self.redir.valid() {
            self.pc_next.set(self.redir.consume());
        } else {
            self.pc_next.set(self.pc + 4);
        }
    }
}
"#;

const SRC_STATE_NO_ACC: &str = r#"
use ratchet::{cl_component, cl_impl, Next, Pending, Probe};

#[cl_component(synth)]
pub struct FetchCL {
    #[state(default = 0)]
    pub pc: u64,
    #[next]
    pub pc_next: Next<u64>,
    #[pending(vis = bypass)]
    pub redir: Pending<u64>,
    pub base: u64,
    #[probe(layer = "perf", expr = self.pc.wrapping_mul(2))]
    pub pc_x2: Probe<u64>,
}
impl FetchCL {
    pub fn construct(base: u64) -> Self { Self::cl_new(base) }
}
#[cl_impl]
impl FetchCL {
    #[callee(vis = bypass)]
    pub fn redirect(&mut self, v: u64) { self.redir.set(v); }
    #[once]
    pub fn step(&mut self) {
        if self.redir.valid() {
            self.pc_next.set(self.redir.consume());
        } else {
            self.pc_next.set(self.pc + 4);
        }
    }
}
"#;

#[test]
fn stateful_probe_strips_byte_identical() {
    let with = emit(&[SourceFile::new("fetch.rs", SRC_STATE)], &cfg()).expect("emit state");
    let without =
        emit(&[SourceFile::new("fetch.rs", SRC_STATE_NO_ACC)], &cfg()).expect("emit plain");
    assert_eq!(with.sv, without.sv, "stateful strip = identical SV");
    assert!(!with.sv.contains("cycles"), "{}", with.sv);
    assert!(!with.sv.contains("peak"), "{}", with.sv);
    assert!(with.probe_ports.is_empty());
    assert!(with.shapes.contains("probe-state-strip"));
}

#[test]
fn stateful_probe_strips_under_ports_and_bind() {
    // Same layer as a computed probe: the computed probe
    // ports/binds, the accumulator never does.
    let ports = emit(
        &[SourceFile::new("fetch.rs", SRC_STATE)],
        &cfg().probe_layer("perf", ProbePolicy::Ports),
    )
    .expect("emit ports");
    assert!(ports.sv.contains("output logic [63:0] probe_pc_x2"), "{}", ports.sv);
    assert!(!ports.sv.contains("cycles"), "{}", ports.sv);
    assert!(!ports.sv.contains("peak"), "{}", ports.sv);
    assert_eq!(ports.probe_ports.len(), 1);
    assert_eq!(ports.probe_ports[0].field, "pc_x2");

    let bind = emit(
        &[SourceFile::new("fetch.rs", SRC_STATE)],
        &cfg().probe_layer("perf", ProbePolicy::Bind),
    )
    .expect("emit bind");
    assert!(bind.sv.contains("module FetchCL_probe_perf"), "{}", bind.sv);
    assert!(!bind.sv.contains("cycles"), "{}", bind.sv);
    assert!(!bind.sv.contains("peak"), "{}", bind.sv);
    assert_eq!(bind.probe_ports.len(), 1);
}

#[test]
fn stateful_probe_read_in_body_is_named_error() {
    let src = SRC_STATE.replace(
        "self.pc_next.set(self.pc + 4);",
        "self.pc_next.set(self.cycles.get());",
    );
    let err = emit(&[SourceFile::new("fetch.rs", &src)], &cfg())
        .expect_err("accumulator read must error");
    assert!(err.to_string().contains("probe"), "{err}");
}
