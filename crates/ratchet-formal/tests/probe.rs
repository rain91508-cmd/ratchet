//! Probe layers formal encoding (spec §1, ruled Q6–Q9): probes
//! are excluded from the transition system — no state variable,
//! no property leaf — and the same component without probes
//! encodes to the same state shape. Reading a probe in a body is
//! a named refusal.

use ratchet_formal::{encode, EncodeConfig};

const SRC_PROBE: &str = r#"
use ratchet::{cl_component, cl_impl, Next, Pending, Probe};

#[cl_component]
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
}
impl FetchCL {
    pub fn construct() -> Self { Self::cl_new(4096) }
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

const SRC_PLAIN: &str = r#"
use ratchet::{cl_component, cl_impl, Next, Pending};

#[cl_component]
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
    pub fn construct() -> Self { Self::cl_new(4096) }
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
fn probe_excluded_from_transition_system() {
    let cfg = EncodeConfig::new("FetchCL").config_value("base", "4096");
    let with = encode(&[SRC_PROBE], &cfg).expect("encode with probe");
    let without = encode(&[SRC_PLAIN], &cfg).expect("encode without probe");
    assert!(
        with.ts.state.iter().all(|v| !v.name.contains("probe")),
        "probe must not be state: {:?}",
        with.ts.state.iter().map(|v| &v.name).collect::<Vec<_>>()
    );
    let names = |e: &ratchet_formal::Encoded| {
        e.ts.state.iter().map(|v| v.name.clone()).collect::<Vec<_>>()
    };
    assert_eq!(names(&with), names(&without), "same state shape");
    assert!(with.ts.shapes.iter().any(|s| s == "probe-field"), "shape ledger: {:?}", with.ts.shapes);
}

#[test]
fn probe_read_in_body_is_named_refusal() {
    let src = SRC_PROBE.replace(
        "self.pc_next.set(self.pc + 4);",
        "self.pc_next.set(self.pc_probe.sample().unwrap_or(0));",
    );
    let cfg = EncodeConfig::new("FetchCL").config_value("base", "4096");
    let err = match encode(&[&src], &cfg) {
        Ok(_) => panic!("probe read must refuse"),
        Err(e) => e,
    };
    assert!(
        err.to_string().contains("probe"),
        "named refusal mentions probe: {err}"
    );
}

const SRC_RW: &str = r#"
use ratchet::{cl_component, cl_impl, Next, Pending, Probe};

#[cl_component]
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
}
impl FetchCL {
    pub fn construct() -> Self { Self::cl_new(4096) }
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
fn rw_probe_excluded_force_not_modeled() {
    // Force/release (Q7): rw probe excluded like a read probe;
    // force is a testbench action, proofs under no-force.
    let cfg = EncodeConfig::new("FetchCL").config_value("base", "4096");
    let with = encode(&[SRC_RW], &cfg).expect("encode with rw probe");
    let without = encode(&[SRC_PLAIN], &cfg).expect("encode without probe");
    let names = |e: &ratchet_formal::Encoded| {
        e.ts.state.iter().map(|v| v.name.clone()).collect::<Vec<_>>()
    };
    assert_eq!(names(&with), names(&without), "same state shape");
    assert!(
        with.ts.shapes.iter().any(|s| s == "probe-rw"),
        "shape ledger: {:?}",
        with.ts.shapes
    );
}

#[test]
fn probe_force_in_body_is_named_refusal() {
    let src = SRC_RW.replace(
        "self.pc_next.set(self.pc + 4);",
        "self.pc_force.force(0); self.pc_next.set(self.pc + 4);",
    );
    let cfg = EncodeConfig::new("FetchCL").config_value("base", "4096");
    let err = match encode(&[&src], &cfg) {
        Ok(_) => panic!("probe force in body must refuse"),
        Err(e) => e,
    };
    assert!(
        err.to_string().contains("probe"),
        "named refusal mentions probe: {err}"
    );
}


// ---------- formal probe layers: strip-asserted ----------

const SRC_LAYERS: &str = r#"
use ratchet::{cl_component, cl_impl, Next, Pending, Probe};

#[cl_component]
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
    #[probe(rw, layer = "debug", target = self.pc)]
    pub pc_force: Probe<u64>,
}
impl FetchCL {
    pub fn construct() -> Self { Self::cl_new(4096) }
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

fn ts_fingerprint(e: &ratchet_formal::Encoded) -> String {
    // Everything discharge reads, shapes excluded (the shape
    // ledger is where stripped layers are recorded).
    format!(
        "{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}",
        e.ts.state,
        e.ts.inputs,
        e.ts.init,
        e.ts.step,
        e.ts.constraints,
        e.ts.next_state,
        e.ts.outputs,
        e.ts.leaves,
        e.ts.obligations,
        e.ts.schedule,
        e.ts.assumptions,
    )
}

#[test]
fn probe_layers_ledger_and_strip_identical_ts() {
    let cfg = EncodeConfig::new("FetchCL").config_value("base", "4096");
    let with = encode(&[SRC_LAYERS], &cfg).expect("encode layers");
    let without = encode(&[SRC_PLAIN], &cfg).expect("encode plain");
    // Differential: stripping probes changes nothing discharge
    // reads — byte-identical transition system fingerprint.
    assert_eq!(ts_fingerprint(&with), ts_fingerprint(&without));
    assert!(without.probe_layers.is_empty());
    let ledger: Vec<(&str, &str, bool)> = with
        .probe_layers
        .iter()
        .map(|p| (p.field.as_str(), p.layer.as_str(), p.rw))
        .collect();
    assert_eq!(
        ledger,
        vec![
            ("pc_probe", "debug", false),
            ("pc_x2", "perf", false),
            ("pc_force", "debug", true),
        ]
    );
    for shape in ["probe-field", "probe-rw", "probe-layer:debug", "probe-layer:perf"] {
        assert!(
            with.ts.shapes.iter().any(|s| s == shape),
            "shape {shape}: {:?}",
            with.ts.shapes
        );
    }
    // No probe name reaches any leaf.
    assert!(
        with.ts.leaves.keys().all(|k| !k.contains("probe") && !k.contains("force")),
        "leaves: {:?}",
        with.ts.leaves.keys().collect::<Vec<_>>()
    );
}

#[test]
fn probe_layer_rename_mutation_changes_ledger_only() {
    // Mutation control: renaming a layer must move the ledger
    // (and shape vocabulary) and nothing else — if the layer
    // name leaked into the transition system, the fingerprint
    // would move with it.
    let cfg = EncodeConfig::new("FetchCL").config_value("base", "4096");
    let a = encode(&[SRC_LAYERS], &cfg).expect("encode a");
    let renamed = SRC_LAYERS.replace("layer = \"perf\"", "layer = \"trace\"");
    let b = encode(&[&renamed], &cfg).expect("encode b");
    assert_eq!(ts_fingerprint(&a), ts_fingerprint(&b));
    assert_ne!(a.probe_layers, b.probe_layers);
    assert!(b.ts.shapes.iter().any(|s| s == "probe-layer:trace"));
    assert!(!b.ts.shapes.iter().any(|s| s == "probe-layer:perf"));
}

#[test]
fn probe_missing_or_invalid_layer_is_named_refusal() {
    let cfg = EncodeConfig::new("FetchCL").config_value("base", "4096");
    for (src, needle) in [
        (SRC_PROBE.replace("layer = \"debug\", ", ""), "requires layer"),
        (
            SRC_PROBE.replace("layer = \"debug\"", "layer = \"de bug\""),
            "not a flat layer identifier",
        ),
    ] {
        let err = match encode(&[&src], &cfg) {
            Ok(_) => panic!("bad layer must refuse: {needle}"),
            Err(e) => e,
        };
        assert!(err.to_string().contains(needle), "{needle}: {err}");
    }
}
