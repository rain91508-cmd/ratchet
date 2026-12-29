//! Probe layers formal encoding (spec §1, ruled Q6–Q9): probes
//! are excluded from the transition system — no state variable,
//! no obligation — and the same component without probes
//! encodes to the same state shape. A read probe additionally
//! becomes a derived property leaf (probe-in-assertion):
//! contracts/SVA/evaluator may read it, native SVA expands its
//! expression inline, rw probes refuse by name. Reading a
//! probe in a body is a named refusal.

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
        "{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}",
        e.ts.state,
        e.ts.inputs,
        e.ts.init,
        e.ts.step,
        e.ts.constraints,
        e.ts.next_state,
        e.ts.outputs,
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
    // Read probes reach leaves only as derived leaves; the
    // rw probe never does. Non-probe leaves are identical.
    assert_eq!(with.probe_leaves, vec!["pc_probe", "pc_x2"]);
    assert!(!with.ts.leaves.contains_key("pc_force"));
    for (k, v) in &without.ts.leaves {
        assert_eq!(with.ts.leaves.get(k), Some(v), "leaf {k}");
    }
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


// ---------- probe-in-assertion: derived leaf ----------

#[test]
fn probe_derived_leaf_evaluator_runtime_trace() {
    use ratchet_formal::prop::Prop;
    use std::collections::BTreeMap;
    let cfg = EncodeConfig::new("FetchCL").config_value("base", "4096");
    let enc = encode(&[SRC_PROBE], &cfg).expect("encode probe");
    assert_eq!(enc.probe_leaves, vec!["pc_probe"]);
    let leaf = &enc.ts.leaves["pc_probe"];
    // Differential: derived leaf = pc + base at boundary.
    for pc in [0u128, 4, 100, u64::MAX as u128 - 4095] {
        let env: BTreeMap<String, u128> =
            [("pc".to_string(), pc)].into_iter().collect();
        assert_eq!(leaf.eval(&env), pc.wrapping_add(4096) & ((1u128 << 64) - 1));
    }
    // Runtime trace: rows present boundary state + probe
    // snapshot; evaluator checks the assertion on the trace.
    let mut state: BTreeMap<String, u128> = enc
        .ts
        .init
        .iter()
        .map(|(n, e)| (n.clone(), e.eval(&BTreeMap::new())))
        .collect();
    let mut rows = Vec::new();
    for _ in 0..8 {
        let mut row = state.clone();
        row.insert("pc_probe".to_string(), leaf.eval(&state));
        rows.push(row);
        let inputs: BTreeMap<String, u128> = enc
            .ts
            .inputs
            .iter()
            .map(|v| (v.name.clone(), 0))
            .collect();
        let (_env, next, _outs, _legal, _violated) =
            enc.ts.eval_tick(&state, &inputs);
        state = next;
    }
    let holds = Prop::Always(Box::new(Prop::cmp("pc_probe", ">=", 4096)));
    assert_eq!(holds.check_trace(&rows), None);
    // Mutation control: strict bound fails at cycle 0
    // (pc_probe = 4096 at init).
    let mutated = Prop::Always(Box::new(Prop::cmp("pc_probe", ">", 4096)));
    assert_eq!(mutated.check_trace(&rows), Some(0));
    // Census validation accepts the probe leaf.
    holds.validate(&enc.ts).expect("probe leaf in census");
}

#[test]
fn probe_in_contract_discharge_and_rw_refusal() {
    use ratchet_formal::contract::discharge_contract;
    use ratchet_formal::solver_gate;
    let src = SRC_PROBE.replace(
        "#[callee(vis = bypass)]",
        "#[callee(vis = bypass)]\n    #[requires(self.pc_probe >= 4096)]\n    #[ensures(post(self.pc_probe) >= 4096)]",
    );
    let cfg = EncodeConfig::new("FetchCL").config_value("base", "4096");
    let enc = encode(&[&src], &cfg).expect("encode contract probe");
    let contract = enc
        .contracts
        .iter()
        .find(|c| c.method == "redirect")
        .expect("redirect contract")
        .clone();
    // No probe variable survives substitution.
    let mut fv = std::collections::BTreeMap::new();
    contract.requires.free_vars(&mut fv);
    contract.ensures.free_vars(&mut fv);
    assert!(
        fv.keys().all(|k| !k.contains("pc_probe")),
        "probe substituted: {:?}",
        fv.keys().collect::<Vec<_>>()
    );
    if solver_gate("probe_in_contract_discharge") {
        let proof = discharge_contract(&enc, &contract, None).expect("discharge");
        assert!(proof.proven(), "probe contract: {}", proof.summary());
        // Mutation: ensures pc_probe > 8192 is not provable.
        let bad = src.replace(
            "post(self.pc_probe) >= 4096",
            "post(self.pc_probe) > 8192",
        );
        let enc2 = encode(&[&bad], &cfg).expect("encode mutated");
        let c2 = enc2
            .contracts
            .iter()
            .find(|c| c.method == "redirect")
            .unwrap()
            .clone();
        let proof2 = discharge_contract(&enc2, &c2, None).expect("discharge mutated");
        assert!(!proof2.proven(), "mutated must not prove: {}", proof2.summary());
    }
    // rw probe in contract refuses by name.
    let rw = SRC_RW.replace(
        "#[callee(vis = bypass)]",
        "#[callee(vis = bypass)]\n    #[requires(self.pc_force >= 0)]",
    );
    let err = match encode(&[&rw], &cfg) {
        Ok(_) => panic!("rw probe contract must refuse"),
        Err(e) => e,
    };
    assert!(err.contains("rw probe"), "named rw refusal: {err}");
}

#[test]
fn probe_native_sva_expands_inline_rw_refuses() {
    use ratchet_formal::prop::{NamedProp, Prop, PropKind};
    use ratchet_formal::sv::{bind_leaf, bind_prop, emit_native_sva, BoundClass, Timing};
    use ratchet_sv::{LeafClass, PhaseSignal, VersionSignal};
    let cfg = EncodeConfig::new("FetchCL").config_value("base", "4096");
    let enc = encode(&[SRC_LAYERS], &cfg).expect("encode layers");
    let signals = vec![VersionSignal {
        leaf: "pc".to_string(),
        class: LeafClass::State,
        uninit: false,
        q: None,
        v: Some(PhaseSignal {
            expr: "pc_v".to_string(),
            width: 64,
            obs: Some("obs_pc_v".to_string()),
        }),
        c: None,
        d: None,
    }];
    let prop = Prop::Always(Box::new(Prop::cmp("pc_probe", ">=", 4096)));
    let binds = bind_prop(&enc, &signals, &[], &prop).expect("bind probe prop");
    assert_eq!(binds.len(), 1);
    assert_eq!(binds[0].class, BoundClass::ProbeDerived);
    assert_eq!(binds[0].timing, Timing::Registered);
    assert_eq!(binds[0].init, 4096);
    // Expanded inline over the bound pc signal; no probe
    // signal name is emitted.
    assert!(binds[0].expr.contains("obs_pc_v"), "expanded: {}", binds[0].expr);
    assert!(!binds[0].expr.contains("pc_probe"), "no probe signal: {}", binds[0].expr);
    let named = NamedProp {
        kind: PropKind::Assert,
        name: Some("probe_ge_base".to_string()),
        prop,
        form: ratchet_formal::prop::StmtForm::Property,
        action: None,
    };
    let out = emit_native_sva("chk_probe", &named, &binds).expect("native sva");
    assert!(out.sv.contains("assert property"), "{}", out.sv);
    // rw probe binding refuses by name.
    let err = bind_leaf(&enc, &signals, &[], "pc_force")
        .expect_err("rw bind must refuse");
    assert!(err.contains("rw probe"), "named rw refusal: {err}");
}

// ---------- hierarchy subcomponent probe contract ----------

const SRC_HIERARCHY_PROBE: &str = r#"
use ratchet::{bind, cl_component, cl_impl, Caller, CompHandle, Next, Pending, Probe, Sim};

#[cl_component]
pub struct LeafCL {
    #[state(default = 0)]
    pub pc: u64,
    #[next]
    pub pc_next: Next<u64>,
    #[pending(vis = bypass)]
    pub redir: Pending<u64>,
    pub base: u64,
    #[probe(layer = "debug", expr = self.pc + self.base)]
    pub pc_probe: Probe<u64>,
    #[probe(layer = "debug", expr = self.pc_probe + 4)]
    pub pc_probe_next: Probe<u64>,
    #[probe(rw, layer = "debug", target = self.pc)]
    pub pc_force: Probe<u64>,
}
impl LeafCL {
    pub fn construct() -> Self { Self::cl_new(4096) }
}
#[cl_impl]
impl LeafCL {
    #[callee(vis = bypass)]
    #[requires(self.pc_probe >= 4096 && self.pc_probe_next >= 4100)]
    #[ensures(post(self.pc_probe) >= 4096 && post(self.pc_probe_next) >= 4100)]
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

#[cl_component]
pub struct TopProbeCL {
    #[caller]
    pub send: Caller<u64, ()>,
    pub leaf: CompHandle<LeafCL>,
}
impl TopProbeCL {
    pub fn construct(sim: &mut Sim) -> CompHandle<TopProbeCL> {
        let leaf = sim.add(LeafCL::construct());
        let top = sim.add(TopProbeCL::cl_new(leaf.clone()));
        bind(&mut top.borrow_mut().send, &leaf, LeafCL::redirect_ref());
        top
    }
}
#[cl_impl]
impl TopProbeCL {}
"#;

#[test]
fn hierarchy_subcomponent_probe_contract_resolves() {
    use ratchet_formal::contract::discharge_contract;
    use ratchet_formal::solver_gate;
    // Exact flattened config wins over the shared
    // unqualified value (base=1 would break every bound).
    let cfg = EncodeConfig::new("TopProbeCL")
        .config_value("base", "1")
        .config_value("leaf__base", "4096");
    let enc = encode(&[SRC_HIERARCHY_PROBE], &cfg).expect("encode hierarchy probe");
    // Differential: the shared unqualified spelling alone
    // resolves to the identical census/contract.
    let shared_cfg =
        EncodeConfig::new("TopProbeCL").config_value("base", "4096");
    let shared =
        encode(&[SRC_HIERARCHY_PROBE], &shared_cfg).expect("encode shared config");
    assert_eq!(shared.probe_leaves, enc.probe_leaves);
    assert_eq!(shared.probe_layers, enc.probe_layers);
    let shared_contract = shared
        .contracts
        .iter()
        .find(|c| c.method == "leaf.redirect")
        .expect("shared leaf contract");
    let exact_contract = enc
        .contracts
        .iter()
        .find(|c| c.method == "leaf.redirect")
        .expect("exact leaf contract");
    assert_eq!(shared_contract.requires, exact_contract.requires);
    assert_eq!(shared_contract.ensures, exact_contract.ensures);
    assert_eq!(enc.probe_leaves, vec!["leaf.pc_probe", "leaf.pc_probe_next"]);
    let ledger: Vec<(&str, &str, bool)> = enc
        .probe_layers
        .iter()
        .map(|p| (p.field.as_str(), p.layer.as_str(), p.rw))
        .collect();
    assert_eq!(
        ledger,
        vec![
            ("leaf.pc_probe", "debug", false),
            ("leaf.pc_probe_next", "debug", false),
            ("leaf.pc_force", "debug", true),
        ]
    );
    let leaf = &enc.ts.leaves["leaf.pc_probe_next"];
    let env: std::collections::BTreeMap<String, u128> =
        [("leaf.pc".to_string(), 8)].into_iter().collect();
    assert_eq!(leaf.eval(&env), 4108);
    let contract = enc
        .contracts
        .iter()
        .find(|c| c.method == "leaf.redirect")
        .expect("leaf redirect contract")
        .clone();
    let mut fv = std::collections::BTreeMap::new();
    contract.requires.free_vars(&mut fv);
    contract.ensures.free_vars(&mut fv);
    assert!(
        fv.keys().all(|k| !k.contains("pc_probe")),
        "hierarchy probe substituted: {:?}",
        fv.keys().collect::<Vec<_>>()
    );
    if solver_gate("hierarchy_subcomponent_probe_contract") {
        let proof = discharge_contract(&enc, &contract, None).expect("discharge hierarchy");
        assert!(proof.proven(), "hierarchy probe contract: {}", proof.summary());
        let bad = SRC_HIERARCHY_PROBE.replace(
            "post(self.pc_probe) >= 4096",
            "post(self.pc_probe) > 8192",
        );
        let enc2 = encode(&[&bad], &cfg).expect("encode mutated hierarchy");
        let c2 = enc2
            .contracts
            .iter()
            .find(|c| c.method == "leaf.redirect")
            .unwrap()
            .clone();
        let proof2 = discharge_contract(&enc2, &c2, None).expect("discharge mutated hierarchy");
        assert!(!proof2.proven(), "mutated hierarchy must not prove: {}", proof2.summary());
    }
    let rw = SRC_HIERARCHY_PROBE.replace(
        "#[requires(self.pc_probe >= 4096 && self.pc_probe_next >= 4100)]",
        "#[requires(self.pc_force >= 0)]",
    );
    let err = match encode(&[&rw], &cfg) {
        Ok(_) => panic!("hierarchy rw probe contract must refuse"),
        Err(e) => e,
    };
    assert!(err.contains("rw probe"), "named hierarchy rw refusal: {err}");
}

// ---------- stateful probes: stripped, no derived leaf ----------

const SRC_STATE: &str = r#"
use ratchet::{cl_component, cl_impl, probe, Next, Pending, Probe, ProbeState};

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
    #[probe(state, layer = "perf", default = 0)]
    pub cycles: ProbeState<u64>,
    #[probe(state, layer = "perf", default = 0)]
    pub peak: ProbeState<u64>,
}
impl FetchCL {
    pub fn construct() -> Self { Self::cl_new(4096) }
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

#[test]
fn stateful_probe_excluded_no_leaf_ledger_names_state() {
    let cfg = EncodeConfig::new("FetchCL").config_value("base", "4096");
    let with = encode(&[SRC_STATE], &cfg).expect("encode stateful");
    let without = encode(&[SRC_PLAIN], &cfg).expect("encode plain");
    // Differential: accumulator + probe! updates change
    // nothing discharge reads.
    assert_eq!(ts_fingerprint(&with), ts_fingerprint(&without));
    assert!(with.ts.state.iter().all(|v| v.name != "cycles" && v.name != "peak"));
    // No derived leaf for the accumulator; computed probe
    // still derives.
    assert_eq!(with.probe_leaves, vec!["pc_probe"]);
    assert!(!with.ts.leaves.contains_key("cycles"));
    assert!(!with.ts.leaves.contains_key("peak"));
    let ledger: Vec<(&str, &str, bool, bool)> = with
        .probe_layers
        .iter()
        .map(|p| (p.field.as_str(), p.layer.as_str(), p.rw, p.state))
        .collect();
    assert_eq!(
        ledger,
        vec![
            ("pc_probe", "debug", false, false),
            ("cycles", "perf", false, true),
            ("peak", "perf", false, true),
        ]
    );
    for shape in ["probe-state", "probe-state-update", "probe-layer:perf"] {
        assert!(
            with.ts.shapes.iter().any(|s| s == shape),
            "shape {shape}: {:?}",
            with.ts.shapes
        );
    }
}

#[test]
fn stateful_probe_read_and_contract_refuse_by_name() {
    let cfg = EncodeConfig::new("FetchCL").config_value("base", "4096");
    // Body read.
    let src = SRC_STATE.replace(
        "self.pc_next.set(self.pc + 4);",
        "self.pc_next.set(self.cycles.get());",
    );
    let err = match encode(&[&src], &cfg) {
        Ok(_) => panic!("accumulator read must refuse"),
        Err(e) => e,
    };
    assert!(err.contains("probe"), "named refusal: {err}");
    // Contract read: no derived leaf exists to substitute.
    let src = SRC_STATE.replace(
        "#[callee(vis = bypass)]",
        "#[callee(vis = bypass)]\n    #[requires(self.cycles >= 0)]",
    );
    let err = match encode(&[&src], &cfg) {
        Ok(_) => panic!("accumulator contract must refuse"),
        Err(e) => e,
    };
    assert!(err.contains("stateful probe"), "named stateful refusal: {err}");
    // probe! on a computed probe field refuses, not strips.
    let src = SRC_STATE.replace(
        "probe!(self.cycles += 1);",
        "probe!(self.pc_probe += 1);",
    );
    let err = match encode(&[&src], &cfg) {
        Ok(_) => panic!("probe! on computed probe must refuse"),
        Err(e) => e,
    };
    assert!(err.contains("not a stateful probe"), "named target refusal: {err}");
}

// ---------- probe payload values (ProbeVal<T>) ----------
//
// Excluded from the transition system: no state variable or
// leaf for the tag/seqnum/counter payload (Next/Pending valid
// bits remain), propagation and wrapping transforms encode,
// .probe_value() refuses by name.

const SRC_TAGGED: &str = r#"
use ratchet::{cl_component, cl_impl, Caller, Next, Pending, ProbeVal};

#[derive(Clone, Copy, Debug)]
pub struct TaggedEntry {
    pub data: u64,
    pub tag: ProbeVal<u64>,
}

#[derive(Clone, Copy, Debug)]
pub struct TaggedDelta {
    pub seqnum: ProbeVal<u64>,
    pub value: u64,
}

#[cl_component]
pub struct TagPipeCL {
    #[state(default = ProbeVal::new(0))]
    pub seq_ctr: ProbeVal<u64>,
    #[next]
    pub seq_ctr_next: Next<ProbeVal<u64>>,
    #[state(default = [ProbeVal::new(0); 4])]
    pub entry_seqnum: [ProbeVal<u64>; 4],
    #[next]
    pub entry_seqnum_next: Next<[ProbeVal<u64>; 4]>,
    #[state(default = 0)]
    pub acc: u64,
    #[next]
    pub acc_next: Next<u64>,
    #[pending(vis = bypass)]
    pub req: Pending<TaggedEntry>,
    #[pending(vis = bypass)]
    pub delta: Pending<TaggedDelta>,
    #[caller]
    pub send: Caller<TaggedEntry, ()>,
}
impl TagPipeCL {
    pub fn construct() -> Self { Self::cl_new() }
}
#[cl_impl]
impl TagPipeCL {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, data: u64) {
        let entry = TaggedEntry { data, tag: self.seq_ctr };
        self.req.set(entry);
    }
    #[callee(vis = bypass)]
    pub fn recv_delta(&mut self, d: TaggedDelta) {
        self.delta.set(d);
    }
    #[once]
    pub fn step(&mut self) {
        if self.req.valid() {
            let entry = self.req.consume();
            let mut seqs = self.entry_seqnum;
            seqs[1] = entry.tag.wrapping_add(16);
            seqs[2] = entry.tag.wrapping_sub(1);
            self.entry_seqnum_next.set(seqs);
            self.seq_ctr_next.set(entry.tag.wrapping_add(1));
            self.acc_next.set(self.acc + entry.data);
            let _ = self.send.try_call(entry);
        }
        if self.delta.valid() {
            let d = self.delta.consume();
            let mut seqs = self.entry_seqnum;
            seqs[3] = d.seqnum;
            self.entry_seqnum_next.set(seqs);
            self.acc_next.set(self.acc + d.value);
        }
    }
}
"#;

#[test]
fn probe_val_excluded_from_transition_system() {
    let e = encode(&[SRC_TAGGED], &EncodeConfig::new("TagPipeCL"))
        .expect("encode tagged");
    let names: Vec<&str> = e.ts.state.iter().map(|v| v.name.as_str()).collect();
    // Exact census: only Next/Pending valid bits and the
    // real payload (data/value/acc); no tag/seqnum/counter
    // payload leaf.
    assert_eq!(
        names,
        [
            "seq_ctr_next.valid",
            "entry_seqnum_next.valid",
            "acc",
            "acc_next.valid",
            "acc_next.value",
            "req.valid",
            "req.consumed",
            "req.payload.data",
            "delta.valid",
            "delta.consumed",
            "delta.payload.value",
        ],
        "formal state census"
    );
    assert!(
        e.ts.shapes.iter().any(|s| s == "probe-val"),
        "shape ledger: {:?}",
        e.ts.shapes
    );
}

#[test]
fn probe_val_read_refuses_by_name() {
    let src = SRC_TAGGED.replace(
        "self.acc_next.set(self.acc + entry.data);",
        "self.acc_next.set(entry.tag.probe_value());",
    );
    let err = match encode(&[&src], &EncodeConfig::new("TagPipeCL")) {
        Ok(_) => panic!("probe_value read must refuse"),
        Err(e) => e,
    };
    assert!(err.contains("probe payload"), "named refusal: {err}");
    assert!(err.contains("probe_value"), "named refusal: {err}");
}
