//! SV P5 cluster B: hierarchy named-hole diagnostics and
//! inferred registration.
//!
//! 1. Instances created without `sim.add`: registration is
//!    inferred where the construct shape makes identity
//!    unambiguous (handle-field assignment of
//!    `Comp::construct(sim)` / `Comp::cl_new(..)`, via a local,
//!    `Some(..)`, array/`Vec` elements, push/collect, construct
//!    arguments, bind endpoints); aliasing one local shares one
//!    instance. A creation never used as a handle, assigned to
//!    a non-handle field, or of the wrong component is a named
//!    error with the fix spelling. The inferred scalar-field
//!    design is equivalence-checked on Verilator + Icarus
//!    against the CL model (same source text both sides: this
//!    file is passed to `emit_design` via `include_str!`).
//! 2. Unmarked mixed logic+children (D1): the diagnostic names
//!    the component path and the exact fixes (mark synth /
//!    externalize / split); D1 itself is not weakened — the
//!    externalized and marked spellings emit, the unmarked one
//!    does not.
//! 3. Optional presence not decided by an elaboration
//!    constant: diagnostics name the field and the remedy
//!    (`Some(..)` / `None` selected by a const generic/config
//!    value); the const-selected present/absent spellings emit.
//!
//! Tool discovery / SKIP semantics match `hierarchy.rs`:
//! absent tools print an explicit SKIP line,
//! `RATCHET_SV_REQUIRE_TOOLS=1` makes absence a failure.

use ratchet::{bind, cl_component, cl_impl, Caller, CompHandle, Next, Pending, Sim};
use ratchet_sv::{emit_design, DesignConfig, EmitConfig, EmittedDesign, PortKind, SourceFile};
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::Command;

// ----------------- inferred-registration fixture -----------------
// Real CL code: the child is created by `P5Child::construct(sim)`
// (which registers itself) and assigned directly to the top's
// handle field — no `sim.add` at the assignment site. The SV
// emitter must infer the registration from the field assignment.

#[cl_component(synth)]
pub struct P5Child {
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
    #[state(default = 0)]
    pub n: u64,
    #[next]
    pub n_next: Next<u64>,
}

impl P5Child {
    pub fn construct(sim: &mut Sim) -> CompHandle<P5Child> {
        sim.add_named("child", Self::cl_new())
    }
}

#[cl_impl]
impl P5Child {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) {
        self.req.set(v);
    }

    #[callee]
    pub fn count(&self) -> u64 {
        self.n
    }

    #[once]
    pub fn up(&mut self) {
        if self.req.valid() {
            let v = self.req.consume();
            self.n_next.set(v.wrapping_add(1));
        }
    }
}

#[cl_component(synth)]
pub struct P5InferredTop {
    #[caller]
    pub out: Caller<u64, ()>,
    #[caller]
    pub status: Caller<(), u64>,
    pub child: CompHandle<P5Child>,
}

impl P5InferredTop {
    pub fn construct(sim: &mut Sim) -> CompHandle<P5InferredTop> {
        let top_val = Self::cl_new(P5Child::construct(sim));
        let top = sim.add_named("top", top_val);
        let child = top.borrow().child.clone();
        bind(&mut top.borrow_mut().out, &child, P5Child::recv_ref());
        bind(&mut top.borrow_mut().status, &child, P5Child::count_ref());
        top
    }
}

#[cl_impl]
impl P5InferredTop {}

// ------------------------- tool harness -------------------------

type Obs = BTreeMap<String, String>;
type Stim = Vec<BTreeMap<String, String>>;

fn norm_hex(s: &str) -> String {
    let t = s.trim().to_lowercase();
    let t = t.trim_start_matches('0');
    if t.is_empty() {
        "0".to_string()
    } else {
        t.to_string()
    }
}

fn find_tool(env_var: &str, prog: &str) -> Option<PathBuf> {
    if let Ok(p) = std::env::var(env_var) {
        let p = PathBuf::from(p);
        if p.exists() {
            return Some(p);
        }
        eprintln!("SKIP: {env_var}={} does not exist", p.display());
        return None;
    }
    let path = std::env::var_os("PATH")?;
    for dir in std::env::split_paths(&path) {
        let cand = dir.join(prog);
        if cand.exists() {
            return Some(cand);
        }
    }
    None
}

fn require_tools() -> bool {
    std::env::var("RATCHET_SV_REQUIRE_TOOLS").is_ok_and(|v| v == "1")
}

fn gen_tb(design: &EmittedDesign, stim: &Stim) -> String {
    let mut tb = String::new();
    tb.push_str("`timescale 1ns/1ps\nmodule tb;\n    logic clk;\n    logic rst;\n");
    for g in &design.ports {
        let p = &g.prefix;
        tb.push_str(&format!("    logic {p}_valid;\n    logic {p}_ready;\n"));
        if g.arg_width > 0 {
            tb.push_str(&format!("    logic [{}:0] {p}_arg;\n", g.arg_width - 1));
        }
        if g.ret_width > 0 {
            tb.push_str(&format!("    logic [{}:0] {p}_ret;\n", g.ret_width - 1));
        }
    }
    tb.push_str(&format!(
        "    {} dut (\n        .clk(clk),\n        .rst(rst)",
        design.top_module
    ));
    for g in &design.ports {
        let p = &g.prefix;
        if g.rdy_only {
            tb.push_str(&format!(",\n        .{p}_ready({p}_ready)"));
            continue;
        }
        tb.push_str(&format!(
            ",\n        .{p}_valid({p}_valid),\n        .{p}_ready({p}_ready)"
        ));
        if g.arg_width > 0 {
            tb.push_str(&format!(",\n        .{p}_arg({p}_arg)"));
        }
        if g.ret_width > 0 {
            tb.push_str(&format!(",\n        .{p}_ret({p}_ret)"));
        }
    }
    tb.push_str("\n    );\n");
    let mut disp: Vec<String> = Vec::new();
    for g in &design.ports {
        let p = &g.prefix;
        match g.kind {
            PortKind::Callee => {
                disp.push(format!("{p}_ready"));
                if g.ret_width > 0 {
                    disp.push(format!("{p}_ret"));
                }
            }
            PortKind::Caller => {
                if !g.rdy_only {
                    disp.push(format!("{p}_valid"));
                    if g.arg_width > 0 {
                        disp.push(format!("{p}_arg"));
                    }
                }
            }
        }
    }
    let fmt = disp
        .iter()
        .map(|k| format!("{k}=%h"))
        .collect::<Vec<_>>()
        .join(" ");
    let args = disp.join(", ");
    let mut inputs: Vec<(String, u32)> = Vec::new();
    for g in &design.ports {
        let p = &g.prefix;
        match g.kind {
            PortKind::Callee => {
                inputs.push((format!("{p}_valid"), 1));
                if g.arg_width > 0 {
                    inputs.push((format!("{p}_arg"), g.arg_width));
                }
            }
            PortKind::Caller => {
                inputs.push((format!("{p}_ready"), 1));
                if !g.rdy_only && g.ret_width > 0 {
                    inputs.push((format!("{p}_ret"), g.ret_width));
                }
            }
        }
    }
    tb.push_str("    initial begin\n");
    tb.push_str("        clk = 1'b0;\n        rst = 1'b1;\n");
    for (name, _) in &inputs {
        tb.push_str(&format!("        {name} = '0;\n"));
    }
    tb.push_str("        #5 clk = 1'b1;\n        #5 clk = 1'b0;\n        rst = 1'b0;\n");
    for (cycle, cyc_stim) in stim.iter().enumerate() {
        tb.push_str("        rst = 1'b0;\n");
        for (name, w) in &inputs {
            let v = cyc_stim.get(name).map(|s| s.as_str()).unwrap_or("0");
            tb.push_str(&format!("        {name} = {w}'h{v};\n"));
        }
        tb.push_str(&format!(
            "        #4 $display(\"CYC {cycle} {fmt}\", {args});\n"
        ));
        tb.push_str("        #1 clk = 1'b1;\n        #5 clk = 1'b0;\n");
    }
    tb.push_str("        $finish;\n    end\nendmodule\n");
    tb
}

fn parse_obs(stdout: &str) -> Vec<Obs> {
    let mut out = Vec::new();
    for line in stdout.lines() {
        let line = line.trim();
        if let Some(rest) = line.strip_prefix("CYC ") {
            let mut obs = Obs::new();
            for tok in rest.split_whitespace().skip(1) {
                if let Some((k, v)) = tok.split_once('=') {
                    obs.insert(k.to_string(), norm_hex(v));
                }
            }
            out.push(obs);
        }
    }
    out
}

fn work_dir(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("ratchet-sv-p5hier-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create work dir");
    dir
}

fn run_tool(name: &str, design: &EmittedDesign, stim: &Stim, icarus: bool) -> Option<Vec<Obs>> {
    let (env_var, prog, label) = if icarus {
        ("RATCHET_SV_IVERILOG", "iverilog", "Icarus")
    } else {
        ("RATCHET_SV_VERILATOR", "verilator", "Verilator")
    };
    let tool = match find_tool(env_var, prog) {
        Some(v) => v,
        None => {
            eprintln!("SKIP {name}: {label} not found (set {env_var} or PATH)");
            assert!(
                !require_tools(),
                "RATCHET_SV_REQUIRE_TOOLS=1 but {label} absent"
            );
            return None;
        }
    };
    let dir = work_dir(&format!("{name}-{label}"));
    std::fs::write(dir.join("dut.sv"), &design.sv).unwrap();
    std::fs::write(dir.join("tb.sv"), gen_tb(design, stim)).unwrap();
    let run = if icarus {
        let out = Command::new(&tool)
            .current_dir(&dir)
            .args([
                "-g2012",
                "-DRATCHET_SV_ASSERT",
                "-o",
                "tb.vvp",
                "-s",
                "tb",
                "dut.sv",
                "tb.sv",
            ])
            .output()
            .expect("run iverilog");
        assert!(
            out.status.success(),
            "{name}: icarus failed:\n{}\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        Command::new(tool.with_file_name("vvp"))
            .current_dir(&dir)
            .arg("tb.vvp")
            .output()
            .expect("run vvp")
    } else {
        let mut cmd = Command::new(&tool);
        cmd.current_dir(&dir).args([
            "--binary",
            "--timing",
            "-DRATCHET_SV_ASSERT",
            "--top-module",
            "tb",
            "-Mdir",
            "obj",
            "dut.sv",
            "tb.sv",
        ]);
        if let Ok(root) = std::env::var("VERILATOR_ROOT") {
            cmd.env("VERILATOR_ROOT", root);
        }
        let out = cmd.output().expect("run verilator");
        assert!(
            out.status.success(),
            "{name}: verilator failed:\n{}\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        Command::new(dir.join("obj/Vtb"))
            .current_dir(&dir)
            .output()
            .expect("run verilated tb")
    };
    assert!(
        run.status.success(),
        "{name}: {label} tb failed (assertion?):\n{}\n{}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    let obs = parse_obs(&String::from_utf8_lossy(&run.stdout));
    assert_eq!(obs.len(), stim.len(), "{name}: {label} cycle count");
    Some(obs)
}

fn compare(name: &str, cl: &[Obs], sv: &[Obs]) {
    assert_eq!(cl.len(), sv.len(), "{name}: cycle count");
    for (cycle, (c, s)) in cl.iter().zip(sv.iter()).enumerate() {
        for (k, v) in c {
            match s.get(k) {
                Some(sv_v) if norm_hex(sv_v) == norm_hex(v) => {}
                other => panic!(
                    "{name}: divergence cycle {cycle} signal {k}: CL={} SV={:?}",
                    norm_hex(v),
                    other
                ),
            }
        }
    }
}

// ------------------------- emission helpers -------------------------

fn emit_src(src: &str, cfg: &DesignConfig) -> Result<EmittedDesign, String> {
    let sources = vec![SourceFile::new("p5_hier_src.rs", src)];
    emit_design(&sources, cfg).map_err(|e| e.to_string())
}

fn expect_err(src: &str, top: &str, needles: &[&str]) -> String {
    match emit_src(src, &DesignConfig::new(top)) {
        Ok(d) => panic!(
            "expected emission error for {top}, got modules {:?} ports {:?}",
            d.modules,
            d.ports.iter().map(|p| &p.prefix).collect::<Vec<_>>()
        ),
        Err(e) => {
            for n in needles {
                assert!(e.contains(n), "error missing {n:?}:\n{e}");
            }
            e
        }
    }
}

fn instance_paths(d: &EmittedDesign, component: &str) -> Vec<String> {
    d.instances
        .iter()
        .filter(|i| i.component == component)
        .map(|i| i.path.clone())
        .collect()
}

/// Shared child components for the source-only emission tests.
const CHILD_SRC: &str = r#"
use ratchet::{bind, cl_component, cl_impl, Caller, CompHandle, Next, Pending, Sim};
#[cl_component(synth)]
pub struct P5Sink {
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
    #[state(default = 0)]
    pub n: u64,
    #[next]
    pub n_next: Next<u64>,
}
impl P5Sink {
    pub fn construct(sim: &mut Sim) -> CompHandle<P5Sink> {
        sim.add_named("sink", Self::cl_new())
    }
}
#[cl_impl]
impl P5Sink {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) { self.req.set(v); }
    #[callee]
    pub fn count(&self) -> u64 { self.n }
    #[once]
    pub fn up(&mut self) {
        if self.req.valid() {
            let v = self.req.consume();
            self.n_next.set(v.wrapping_add(1));
        }
    }
}
#[cl_component(synth)]
pub struct P5Other {
    #[pending(vis = bypass)]
    pub req: Pending<u64>,
}
impl P5Other {
    pub fn construct(sim: &mut Sim) -> CompHandle<P5Other> {
        sim.add_named("other", Self::cl_new())
    }
}
#[cl_impl]
impl P5Other {
    #[callee(vis = bypass)]
    pub fn recv(&mut self, v: u64) { self.req.set(v); }
    #[commit]
    pub fn up(&mut self) {
        if self.req.valid() { self.req.consume(); }
    }
}
"#;

// ------------------------- 1. inferred registration -------------------------

#[test]
fn inferred_registration_equivalence_both_tools() {
    let src = include_str!("p5_hier.rs");
    let design = emit_src(src, &DesignConfig::new("P5InferredTop"))
        .unwrap_or_else(|e| panic!("inferred emission failed: {e}"));
    assert_eq!(
        instance_paths(&design, "P5Child"),
        vec!["child".to_string()]
    );
    assert!(
        design.shapes.contains("inferred-registration"),
        "shapes {:?}",
        design.shapes
    );
    assert!(
        design
            .notes
            .iter()
            .any(|n| n.contains("instance child (P5Child) was created without sim.add")),
        "notes {:?}",
        design.notes
    );
    let prefixes: Vec<&str> = design.ports.iter().map(|p| p.prefix.as_str()).collect();
    assert_eq!(prefixes, vec!["out", "status"]);

    let cycles = 140usize;
    let mut stim: Stim = Vec::new();
    let mut arg = 0u64;
    for c in 0..cycles {
        let valid = c % 3 != 2;
        if valid {
            arg += 7;
        }
        let mut m = BTreeMap::new();
        m.insert("out_valid".to_string(), format!("{:x}", valid as u64));
        m.insert("out_arg".to_string(), format!("{arg:x}"));
        m.insert("status_valid".to_string(), "1".to_string());
        m.insert("status_arg".to_string(), "0".to_string());
        stim.push(m);
    }

    let mut sim = Sim::new();
    let top = P5InferredTop::construct(&mut sim);
    let out: Caller<u64, ()> = top.borrow().out.clone();
    let status: Caller<(), u64> = top.borrow().status.clone();
    let out_id = sim.declare_external(&out);
    let status_id = sim.declare_external(&status);
    sim.elaborate().expect("elaborate");
    let mut cl: Vec<Obs> = Vec::new();
    for cyc in &stim {
        let obs = std::rc::Rc::new(std::cell::RefCell::new(Obs::new()));
        let (o1, o2) = (obs.clone(), obs.clone());
        let valid = cyc["out_valid"] == "1";
        let arg_v = u64::from_str_radix(&cyc["out_arg"], 16).unwrap();
        let mut p_status = || {
            let mut o = o1.borrow_mut();
            o.insert("status_ready".into(), format!("{:x}", status.rdy() as u64));
            if let Some(v) = status.try_call(()) {
                o.insert("status_ret".into(), format!("{v:x}"));
            }
        };
        let mut p_out = || {
            let mut o = o2.borrow_mut();
            o.insert("out_ready".into(), format!("{:x}", out.rdy() as u64));
            if valid {
                let _ = out.try_call(arg_v);
            }
        };
        sim.tick_parts(&mut [
            (status_id, &mut p_status as &mut dyn FnMut()),
            (out_id, &mut p_out as &mut dyn FnMut()),
        ]);
        cl.push(obs.borrow().clone());
    }

    let mut ran = Vec::new();
    if let Some(obs) = run_tool("inferred", &design, &stim, false) {
        compare("inferred (verilator)", &cl, &obs);
        ran.push("verilator=ok");
    }
    if let Some(obs) = run_tool("inferred", &design, &stim, true) {
        compare("inferred (icarus)", &cl, &obs);
        ran.push("icarus=ok");
    }
    eprintln!(
        "p5-hier inferred: {} cycles {} modules={:?}",
        cycles,
        if ran.is_empty() {
            "tools=skip".into()
        } else {
            ran.join(" ")
        },
        design.modules
    );
}

#[test]
fn inferred_registration_shapes_emission() {
    // Scalar + Vec + Option fields, all inferred in one cl_new.
    let src = format!(
        "{CHILD_SRC}
#[cl_component(synth)]
pub struct P5ShapesTop {{
    pub child: CompHandle<P5Sink>,
    pub kids: Vec<CompHandle<P5Sink>>,
    pub opt: Option<CompHandle<P5Sink>>,
}}
impl P5ShapesTop {{
    pub fn construct(sim: &mut Sim) -> CompHandle<P5ShapesTop> {{
        sim.add_named(\"top\", Self::cl_new(
            P5Sink::construct(sim),
            vec![P5Sink::construct(sim), P5Sink::construct(sim)],
            Some(P5Sink::construct(sim)),
        ))
    }}
}}
#[cl_impl]
impl P5ShapesTop {{}}
"
    );
    let d = emit_src(&src, &DesignConfig::new("P5ShapesTop")).expect("shapes emission");
    assert_eq!(
        instance_paths(&d, "P5Sink"),
        vec!["child", "kids[0]", "kids[1]", "opt"]
    );
    assert!(d.shapes.contains("inferred-registration"));
    assert_eq!(
        d.notes
            .iter()
            .filter(|n| n.contains("created without sim.add"))
            .count(),
        4,
        "notes {:?}",
        d.notes
    );

    // Array field with mixed inferred + explicit elements, a
    // local aliasing one creation into bind + field (one shared
    // instance), push-loop and collect Vec construction,
    // construct-argument pass-through, direct cl_new assignment,
    // and a bind-only creation.
    let cases: Vec<(&str, String, Vec<&str>)> = vec![
        (
            "P5ArrayTop",
            format!(
                "{CHILD_SRC}
#[cl_component(synth)]
pub struct P5ArrayTop {{ pub kids: [CompHandle<P5Sink>; 2] }}
impl P5ArrayTop {{
    pub fn construct(sim: &mut Sim) -> CompHandle<P5ArrayTop> {{
        sim.add_named(\"top\", Self::cl_new([
            P5Sink::construct(sim),
            sim.add(P5Sink::construct()),
        ]))
    }}
}}
#[cl_impl]
impl P5ArrayTop {{}}
"
            ),
            vec!["kids[0]", "kids[1]"],
        ),
        (
            "P5AliasTop",
            format!(
                "{CHILD_SRC}
#[cl_component(synth)]
pub struct P5AliasTop {{
    #[caller]
    pub out: Caller<u64, ()>,
    pub child: CompHandle<P5Sink>,
}}
impl P5AliasTop {{
    pub fn construct(sim: &mut Sim) -> CompHandle<P5AliasTop> {{
        let c = P5Sink::construct(sim);
        let top = sim.add_named(\"top\", Self::cl_new(c.clone()));
        bind(&mut top.borrow_mut().out, &c, P5Sink::recv_ref());
        top
    }}
}}
#[cl_impl]
impl P5AliasTop {{}}
"
            ),
            vec!["child"],
        ),
        (
            "P5PushTop",
            format!(
                "{CHILD_SRC}
#[cl_component(synth)]
pub struct P5PushTop {{ pub kids: Vec<CompHandle<P5Sink>> }}
impl P5PushTop {{
    pub fn construct(sim: &mut Sim) -> CompHandle<P5PushTop> {{
        let mut kids = Vec::new();
        for _i in 0..2 {{
            kids.push(P5Sink::construct(sim));
        }}
        sim.add_named(\"top\", Self::cl_new(kids))
    }}
}}
#[cl_impl]
impl P5PushTop {{}}
"
            ),
            vec!["kids[0]", "kids[1]"],
        ),
        (
            "P5CollectTop",
            format!(
                "{CHILD_SRC}
#[cl_component(synth)]
pub struct P5CollectTop {{ pub kids: Vec<CompHandle<P5Sink>> }}
impl P5CollectTop {{
    pub fn construct(sim: &mut Sim) -> CompHandle<P5CollectTop> {{
        let kids: Vec<CompHandle<P5Sink>> =
            (0..2).map(|_| P5Sink::construct(sim)).collect();
        sim.add_named(\"top\", Self::cl_new(kids))
    }}
}}
#[cl_impl]
impl P5CollectTop {{}}
"
            ),
            vec!["kids[0]", "kids[1]"],
        ),
        (
            "P5ArgTop",
            format!(
                "{CHILD_SRC}
#[cl_component(synth)]
pub struct P5ParentW {{ pub child: CompHandle<P5Sink> }}
impl P5ParentW {{
    pub fn construct(child: CompHandle<P5Sink>) -> Self {{
        Self::cl_new(child)
    }}
}}
#[cl_impl]
impl P5ParentW {{}}
#[cl_component(synth)]
pub struct P5ArgTop {{ pub parent: CompHandle<P5ParentW> }}
impl P5ArgTop {{
    pub fn construct(sim: &mut Sim) -> CompHandle<P5ArgTop> {{
        sim.add_named(\"top\", Self::cl_new(
            P5ParentW::construct(P5Sink::construct(sim)),
        ))
    }}
}}
#[cl_impl]
impl P5ArgTop {{}}
"
            ),
            vec!["parent.child"],
        ),
        (
            "P5ClNewTop",
            format!(
                "{CHILD_SRC}
#[cl_component(synth)]
pub struct P5ClNewTop {{ pub child: CompHandle<P5Sink> }}
impl P5ClNewTop {{
    pub fn construct(sim: &mut Sim) -> CompHandle<P5ClNewTop> {{
        sim.add_named(\"top\", Self::cl_new(P5Sink::cl_new()))
    }}
}}
#[cl_impl]
impl P5ClNewTop {{}}
"
            ),
            vec!["child"],
        ),
    ];
    for (top, src, want) in &cases {
        let d = emit_src(src, &DesignConfig::new(top))
            .unwrap_or_else(|e| panic!("{top} emission failed: {e}"));
        assert_eq!(instance_paths(&d, "P5Sink"), *want, "{top}");
        assert!(d.shapes.contains("inferred-registration"), "{top} shapes");
    }

    // Bind-only creation: identity from the bind endpoint,
    // instantiated under a synthesized name, both notes present.
    let src = format!(
        "{CHILD_SRC}
#[cl_component(synth)]
pub struct P5BindOnlyTop {{
    #[caller]
    pub out: Caller<u64, ()>,
    pub child: CompHandle<P5Sink>,
}}
impl P5BindOnlyTop {{
    pub fn construct(sim: &mut Sim) -> CompHandle<P5BindOnlyTop> {{
        let top = sim.add_named(\"top\", Self::cl_new(P5Sink::construct(sim)));
        bind(&mut top.borrow_mut().out, &P5Sink::construct(sim), P5Sink::recv_ref());
        top
    }}
}}
#[cl_impl]
impl P5BindOnlyTop {{}}
"
    );
    let d = emit_src(&src, &DesignConfig::new("P5BindOnlyTop")).expect("bind-only emission");
    let paths = instance_paths(&d, "P5Sink");
    assert_eq!(paths.len(), 2, "paths {paths:?}");
    assert!(paths.contains(&"child".to_string()), "paths {paths:?}");
    assert!(
        d.notes.iter().any(|n| n.contains("synthesized name")),
        "notes {:?}",
        d.notes
    );
}

#[test]
fn unregistered_creation_named_errors() {
    // Created and dropped: ambiguous identity, named fix.
    let src = format!(
        "{CHILD_SRC}
#[cl_component(synth)]
pub struct P5OrphanTop {{ pub child: CompHandle<P5Sink> }}
impl P5OrphanTop {{
    pub fn construct(sim: &mut Sim) -> CompHandle<P5OrphanTop> {{
        let _dropped = P5Sink::construct(sim);
        sim.add_named(\"top\", Self::cl_new(P5Sink::construct(sim)))
    }}
}}
#[cl_impl]
impl P5OrphanTop {{}}
"
    );
    expect_err(
        &src,
        "P5OrphanTop",
        &[
            "instance of P5Sink created in construct of <top> (P5OrphanTop) without sim.add",
            "never assigned to a CompHandle field or used as a bind endpoint",
            "let inst = sim.add(P5Sink::construct(..));",
            "self.<field> = P5Sink::construct(sim)",
        ],
    );

    // Passed to an unknown helper: still never used as a handle.
    let src = format!(
        "{CHILD_SRC}
#[cl_component(synth)]
pub struct P5HelperTop {{ pub child: CompHandle<P5Sink> }}
impl P5HelperTop {{
    pub fn construct(sim: &mut Sim) -> CompHandle<P5HelperTop> {{
        register_somewhere(P5Sink::construct(sim));
        sim.add_named(\"top\", Self::cl_new(P5Sink::construct(sim)))
    }}
}}
#[cl_impl]
impl P5HelperTop {{}}
"
    );
    expect_err(
        &src,
        "P5HelperTop",
        &["instance of P5Sink created", "without sim.add"],
    );

    // Assigned to a non-handle plain field.
    let src = format!(
        "{CHILD_SRC}
#[cl_component(synth)]
pub struct P5CfgTop {{
    pub cfg: u64,
    pub child: CompHandle<P5Sink>,
}}
impl P5CfgTop {{
    pub fn construct(sim: &mut Sim) -> CompHandle<P5CfgTop> {{
        sim.add_named(\"top\", Self::cl_new(P5Sink::construct(sim), P5Sink::construct(sim)))
    }}
}}
#[cl_impl]
impl P5CfgTop {{}}
"
    );
    expect_err(
        &src,
        "P5CfgTop",
        &[
            "assigned to cfg (P5CfgTop.cfg), which is not a CompHandle<P5Sink> field",
            "declare `pub cfg: CompHandle<P5Sink>`",
        ],
    );

    // Wrong component for the field type.
    let src = format!(
        "{CHILD_SRC}
#[cl_component(synth)]
pub struct P5MismatchTop {{ pub child: CompHandle<P5Sink> }}
impl P5MismatchTop {{
    pub fn construct(sim: &mut Sim) -> CompHandle<P5MismatchTop> {{
        sim.add_named(\"top\", Self::cl_new(P5Other::construct(sim)))
    }}
}}
#[cl_impl]
impl P5MismatchTop {{}}
"
    );
    expect_err(
        &src,
        "P5MismatchTop",
        &[
            "child field child (P5MismatchTop.child) holds CompHandle<P5Sink> but the assigned instance is P5Other",
            "assign a P5Sink instance",
        ],
    );

    // Unrecognizable value assigned to a handle field.
    let src = format!(
        "{CHILD_SRC}
#[cl_component(synth)]
pub struct P5UnknownTop {{ pub child: CompHandle<P5Sink> }}
impl P5UnknownTop {{
    pub fn construct(sim: &mut Sim) -> CompHandle<P5UnknownTop> {{
        let child = make_child(sim);
        sim.add_named(\"top\", Self::cl_new(child))
    }}
}}
#[cl_impl]
impl P5UnknownTop {{}}
"
    );
    expect_err(
        &src,
        "P5UnknownTop",
        &[
            "child field child (P5UnknownTop.child, CompHandle<P5Sink>)",
            "instance identity is ambiguous",
            "sim.add(P5Sink::construct(..))",
            "P5Sink::construct(sim)",
        ],
    );
}

// ------------------------- 2. D1 mixed logic+children -------------------------

fn d1_src(parent_marker: &str) -> String {
    format!(
        "{CHILD_SRC}
{parent_marker}
pub struct P5Parent {{
    pub child: CompHandle<P5Sink>,
    #[state(default = 0)]
    pub seen: u64,
    #[next]
    pub seen_next: Next<u64>,
}}
impl P5Parent {{
    pub fn construct(child: CompHandle<P5Sink>) -> Self {{
        Self::cl_new(child)
    }}
}}
#[cl_impl]
impl P5Parent {{
    #[callee]
    pub fn seen_count(&self) -> u64 {{ self.seen }}
    #[once]
    pub fn up(&mut self) {{
        self.seen_next.set(self.seen.wrapping_add(1));
    }}
}}
#[cl_component(synth)]
pub struct P5D1Top {{
    #[caller]
    pub status: Caller<(), u64>,
    pub parent: CompHandle<P5Parent>,
}}
impl P5D1Top {{
    pub fn construct(sim: &mut Sim) -> CompHandle<P5D1Top> {{
        let child = sim.add_named(\"child\", P5Sink::construct(sim));
        let parent = sim.add_named(\"parent\", P5Parent::construct(child.clone()));
        let top = sim.add_named(\"top\", Self::cl_new(parent.clone()));
        bind(&mut top.borrow_mut().status, &parent, P5Parent::seen_count_ref());
        top
    }}
}}
#[cl_impl]
impl P5D1Top {{}}
"
    )
}

#[test]
fn d1_mixed_unmarked_diagnostic_and_fixes() {
    let src = d1_src("#[cl_component]");
    expect_err(
        &src,
        "P5D1Top",
        &[
            "instance parent (P5Parent) has own logic and child instances (mixed logic+children)",
            "P5Parent is not marked #[cl_component(synth)] or #[cl_component(blackbox)] (D1 opt-in)",
            "(1) mark it #[cl_component(synth)]",
            "(2) externalize it with DesignConfig::externalize(\"parent\")",
            "(3) split P5Parent: move the own logic into a marked #[cl_component(synth)] child component",
        ],
    );

    // Fix (2): externalized spelling emits, parent not instantiated.
    let d = emit_src(&src, &DesignConfig::new("P5D1Top").externalize("parent"))
        .expect("externalized D1 fix emits");
    let parent = d
        .instances
        .iter()
        .find(|i| i.component == "P5Parent")
        .expect("parent instance info");
    assert!(parent.external, "parent externalized");
    assert!(
        !d.modules.iter().any(|m| m.contains("P5Parent")),
        "modules {:?}",
        d.modules
    );

    // Fix (1): marked spelling emits a parent core module.
    let marked = d1_src("#[cl_component(synth)]");
    let d = emit_src(&marked, &DesignConfig::new("P5D1Top")).expect("marked D1 fix emits");
    assert!(
        d.modules.iter().any(|m| m == "P5Parent_core"),
        "modules {:?}",
        d.modules
    );

    // Top-level mixed unmarked: externalize is not an option and
    // the diagnostic says so instead of suggesting externalize("").
    let src = format!(
        "{CHILD_SRC}
#[cl_component]
pub struct P5D1MixedTop {{
    pub child: CompHandle<P5Sink>,
    #[state(default = 0)]
    pub seen: u64,
    #[next]
    pub seen_next: Next<u64>,
}}
impl P5D1MixedTop {{
    pub fn construct(sim: &mut Sim) -> CompHandle<P5D1MixedTop> {{
        let child = sim.add_named(\"child\", P5Sink::construct(sim));
        sim.add_named(\"top\", Self::cl_new(child.clone()))
    }}
}}
#[cl_impl]
impl P5D1MixedTop {{
    #[once]
    pub fn up(&mut self) {{
        self.seen_next.set(self.seen.wrapping_add(1));
    }}
}}
"
    );
    let e = expect_err(
        &src,
        "P5D1MixedTop",
        &[
            "instance <top> (P5D1MixedTop) has own logic and child instances (mixed logic+children)",
            "externalize is not available for the top component",
            "split P5D1MixedTop",
        ],
    );
    assert!(
        !e.contains("externalize(\"\")"),
        "no empty externalize fix:\n{e}"
    );
}

// ------------------------- 3. optional presence -------------------------

#[test]
fn optional_presence_diagnostics_and_const_spellings() {
    // Presence from an unknown helper: field + remedy named.
    let src = format!(
        "{CHILD_SRC}
#[cl_component(synth)]
pub struct P5OptTop {{ pub sink: Option<CompHandle<P5Sink>> }}
impl P5OptTop {{
    pub fn construct(sim: &mut Sim, flag: bool) -> CompHandle<P5OptTop> {{
        let sink = make_sink(sim, flag);
        sim.add_named(\"top\", Self::cl_new(sink))
    }}
}}
#[cl_impl]
impl P5OptTop {{}}
"
    );
    expect_err(
        &src,
        "P5OptTop",
        &[
            "optional child field sink (P5OptTop.sink, Option<CompHandle<P5Sink>>)",
            "has presence in construct that is not decided by an elaboration constant",
            "Some(sim.add(P5Sink::construct(..)))",
            "Some(P5Sink::construct(sim))",
            "`None` for absent",
            "if ENABLE != 0 { Some(..) } else { None }",
        ],
    );

    // Direct cl_new argument selecting Some/None on a runtime
    // flag: diagnostic names the field (assignment context) and
    // the const-generic remedy.
    let src = format!(
        "{CHILD_SRC}
#[cl_component(synth)]
pub struct P5OptTop {{ pub sink: Option<CompHandle<P5Sink>> }}
impl P5OptTop {{
    pub fn construct(sim: &mut Sim, flag: bool) -> CompHandle<P5OptTop> {{
        sim.add_named(\"top\", Self::cl_new(
            if flag {{ Some(sim.add(P5Sink::construct())) }} else {{ None }},
        ))
    }}
}}
#[cl_impl]
impl P5OptTop {{}}
"
    );
    expect_err(
        &src,
        "P5OptTop",
        &[
            "optional child presence in construct of <top> (P5OptTop) is not decided by an elaboration constant",
            "if ENABLE != 0 { Some(sim.add(Comp::construct(..))) } else { None }",
            "[assigning field P5OptTop.sink]",
        ],
    );

    // Let-bound selection over a pre-created handle reaches the
    // field-assignment diagnostic.
    let src = format!(
        "{CHILD_SRC}
#[cl_component(synth)]
pub struct P5OptTop {{ pub sink: Option<CompHandle<P5Sink>> }}
impl P5OptTop {{
    pub fn construct(sim: &mut Sim, flag: bool) -> CompHandle<P5OptTop> {{
        let h = sim.add(P5Sink::construct());
        let sink = if flag {{ Some(h.clone()) }} else {{ None }};
        sim.add_named(\"top\", Self::cl_new(sink))
    }}
}}
#[cl_impl]
impl P5OptTop {{}}
"
    );
    expect_err(
        &src,
        "P5OptTop",
        &[
            "optional child field sink (P5OptTop.sink, Option<CompHandle<P5Sink>>)",
            "not decided by an elaboration constant",
        ],
    );

    // Optional field never assigned: presence undecided.
    let src = format!(
        "{CHILD_SRC}
#[cl_component(synth)]
pub struct P5OptTop {{ pub sink: Option<CompHandle<P5Sink>> }}
impl P5OptTop {{
    pub fn construct(sim: &mut Sim) -> CompHandle<P5OptTop> {{
        sim.add_named(\"top\", Self::cl_new())
    }}
}}
#[cl_impl]
impl P5OptTop {{}}
"
    );
    expect_err(
        &src,
        "P5OptTop",
        &[
            "optional child field sink (P5OptTop.sink, Option<CompHandle<P5Sink>>) was not assigned in construct",
            "presence is not decided by an elaboration constant",
            "Some(P5Sink::construct(sim))",
            "`None` for absent",
        ],
    );

    // None assigned to a non-optional field.
    let src = format!(
        "{CHILD_SRC}
#[cl_component(synth)]
pub struct P5OptTop {{ pub sink: CompHandle<P5Sink> }}
impl P5OptTop {{
    pub fn construct(sim: &mut Sim) -> CompHandle<P5OptTop> {{
        sim.add_named(\"top\", Self::cl_new(None))
    }}
}}
#[cl_impl]
impl P5OptTop {{}}
"
    );
    expect_err(
        &src,
        "P5OptTop",
        &[
            "child field sink (P5OptTop.sink) assigned None but is not a scalar Option<CompHandle<P5Sink>> field",
            "declare the field `Option<CompHandle<P5Sink>>`",
        ],
    );

    // Remedy spelling: const-generic selection, present and
    // absent are two designs; present uses inferred registration.
    let src = format!(
        "{CHILD_SRC}
#[cl_component(synth)]
pub struct P5CondOptTop<const ENABLE: usize> {{
    pub sink: Option<CompHandle<P5Sink>>,
}}
impl<const ENABLE: usize> P5CondOptTop<ENABLE> {{
    pub fn construct(sim: &mut Sim) -> CompHandle<P5CondOptTop<ENABLE>> {{
        let sink = if ENABLE != 0 {{
            Some(P5Sink::construct(sim))
        }} else {{
            None
        }};
        sim.add_named(\"top\", Self::cl_new(sink))
    }}
}}
#[cl_impl]
impl<const ENABLE: usize> P5CondOptTop<ENABLE> {{}}
"
    );
    let mut cfg = DesignConfig::new("P5CondOptTop");
    cfg.top = EmitConfig::new("P5CondOptTop").const_param("ENABLE", 1);
    let d = emit_src(&src, &cfg).expect("const-present optional emits");
    assert_eq!(instance_paths(&d, "P5Sink"), vec!["sink".to_string()]);
    assert!(d.shapes.contains("inferred-registration"));

    let mut cfg = DesignConfig::new("P5CondOptTop");
    cfg.top = EmitConfig::new("P5CondOptTop").const_param("ENABLE", 0);
    let d = emit_src(&src, &cfg).expect("const-absent optional emits");
    assert!(
        instance_paths(&d, "P5Sink").is_empty(),
        "absent: no sink instance"
    );
    assert!(d.ports.is_empty(), "absent: no ports {:?}", d.ports);
    assert!(!d.sv.contains("P5Sink"), "absent: no sink module/stub");
}
