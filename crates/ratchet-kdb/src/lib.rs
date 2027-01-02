//! KDB design-database generation for WHAT integration (TODO 4).
//!
//! [`emit_kdb`] turns a live, elaborated [`Sim`] into a KDB file:
//! the design database WHAT loads alongside an FST waveform for
//! hierarchy browsing, signal/driver tracing, and waveform display.
//! The format contract (container, protobuf schema, loader
//! invariants, and the mock-substitution failure mode that makes
//! self-verification mandatory) is recorded in `docs/KDB.md`; this
//! module is the CL-layer emitter that contract describes.
//!
//! Source of truth is the elaborated CL design, via
//! [`Sim::design_snapshot`]: components, fields, pending/batch/next
//! slots, caller/callee wiring, and derived summaries. Naming is
//! the shared FST naming pass, so every KDB signal path matches the
//! FST trace of the same `Sim` exactly (modulo the synthetic `TOP`
//! root added when the design has several top-level scopes; see
//! below). An SV-layer database (schedule-versioned wires, port
//! groups) is a follow-on, not this crate's v1.
//!
//! Mapping, in brief (full record in `docs/KDB.md`):
//!
//! - Every waveform scope is a module instance; every trace leaf is
//!   one signal. Component scopes, field scopes (`redir.valid`),
//!   struct/array-element scopes (`imem[3].op`), and interface
//!   scopes (`redirect.rdy` / `.call` / argument / `ret`) all become
//!   modules, so no signal name ever contains a dot and the
//!   constructed full name is the FST path. Definition modules
//!   (`work@<label>`) group instances with identical signal shapes;
//!   instance signal order parallels definition order exactly.
//! - If the scope tree has several roots, a synthetic root module
//!   named `TOP` parents them (WHAT strips a leading `TOP.` when
//!   matching waveform names, so FST matching stays exact). A
//!   single-root design gets no synthetic root.
//! - Drivers are field-level, derived from action/method summaries:
//!   a field write is driven by the writing action's field reads
//!   (role-refined: a `set` drives `valid`/`consumed`/`payload`, a
//!   `consume` drives `consumed`, a peek reads `payload`, …);
//!   callee argument leaves are driven by the unique calling
//!   action's reads, `ret` by the method's reads plus its argument,
//!   `rdy` by the guard reads plus the derived-rdy slot equation;
//!   `#[next]` auto-commit drives the paired `#[state]` field;
//!   pending invalidation drives `valid` from `consumed`. Signals
//!   with no derived driver (plain configuration, testbench-driven
//!   arguments, constants) get the constant-driver sentinel record.
//!   Full driver sets live on instance signals; definition-module
//!   signals carry none, which also keeps global signal 0 — the
//!   constant-driver sentinel alias — driving nothing.
//! - Source locations are real where registration carries them:
//!   component/field/action/method definition sites and per-leaf
//!   declaration sites (a struct member leaf points at the member
//!   definition in its struct type, not the instance field). The
//!   KDB source table carries those files with contents (from the
//!   snapshot's carried sources, else read from disk); entities
//!   without a resolvable location fall back to a generated
//!   listing file (components, fields, actions, methods), so no
//!   line is ever invented. Driver records carry the driving
//!   action/method's line plus a file_id extension field (tag 5;
//!   loaders without it derive the file from the driver signal's
//!   declaration, which is exact when both share a file).
//!
//! Encoding is dependency-free: a hand-rolled protobuf writer plus
//! a raw-block zstd frame (see [`zstd_raw`]).

mod proto;
mod zstd_raw;

use proto::Msg;
use ratchet::design::{
    DesignSnapshot, InterfacePart, ScheduleStep, SourceLoc,
};
use ratchet::{
    ActionKind, CallForm, Elem, FieldClass, Sim, SlotRef, Summary, Target, TraceKind,
    TraceSignalDef, Vis,
};
use std::collections::{HashMap, HashSet};
use std::path::Path;

/// Emit a KDB file for `sim` under project name `project`.
/// Elaborate first: bindings and the schedule must be final, as for
/// `trace_fst`. The returned bytes are the complete `.kdb` file.
pub fn emit_kdb(sim: &Sim, project: &str) -> Vec<u8> {
    emit_kdb_snapshot(&sim.design_snapshot(), project)
}

/// Emit a KDB file from a previously taken design snapshot.
pub fn emit_kdb_snapshot(snap: &DesignSnapshot, project: &str) -> Vec<u8> {
    let payload = build_payload(snap, project);
    let mut out = Vec::with_capacity(payload.len() + 32);
    out.extend_from_slice(b"CWDK");
    out.extend_from_slice(&(payload.len() as u32).to_le_bytes());
    out.extend_from_slice(&zstd_raw::frame(&payload));
    out
}

/// Emit and write a KDB file to `path`.
pub fn write_kdb(sim: &Sim, project: &str, path: impl AsRef<Path>) -> std::io::Result<()> {
    std::fs::write(path, emit_kdb(sim, project))
}

// ---------- scope tree ----------

#[derive(Clone)]
enum Origin {
    Field { comp: usize, field: String },
    Interface { iface: usize, part: InterfacePart },
}

#[derive(Clone)]
struct Leaf {
    def: TraceSignalDef,
    /// PortDirection: 0 unknown, 1 input, 2 output.
    direction: u32,
    origin: Origin,
}

struct ScopeNode {
    path: Vec<String>,
    parent: Option<usize>,
    children: Vec<usize>,
    comp: Option<usize>,
    signals: Vec<Leaf>,
}

struct ScopeTree {
    nodes: Vec<ScopeNode>,
    by_path: HashMap<Vec<String>, usize>,
}

impl ScopeTree {
    fn new() -> Self {
        ScopeTree { nodes: Vec::new(), by_path: HashMap::new() }
    }

    fn ensure(&mut self, path: &[String]) -> usize {
        if let Some(&i) = self.by_path.get(path) {
            return i;
        }
        let parent = if path.len() > 1 {
            Some(self.ensure(&path[..path.len() - 1]))
        } else {
            None
        };
        let idx = self.nodes.len();
        self.nodes.push(ScopeNode {
            path: path.to_vec(),
            parent,
            children: Vec::new(),
            comp: None,
            signals: Vec::new(),
        });
        self.by_path.insert(path.to_vec(), idx);
        if let Some(p) = parent {
            self.nodes[p].children.push(idx);
        }
        idx
    }
}

// ---------- placeholder source listing ----------

struct Listing {
    text: String,
    comp_line: Vec<u32>,
    field_line: HashMap<(usize, String), u32>,
    action_line: HashMap<(usize, String), u32>,
    method_line: HashMap<(usize, String), u32>,
}

/// KDB source table: file 1 is the generated listing
/// (fallback), real model files follow in path order.
/// A `SourceLoc` resolves only when its file's content is
/// available (carried in the snapshot or readable on disk);
/// otherwise the entity falls back to its listing line.
struct Sources {
    /// (path, content); index + 1 = KDB file_id.
    files: Vec<(String, String)>,
    by_path: HashMap<String, u32>,
}

impl Sources {
    fn resolve(&self, loc: &Option<SourceLoc>) -> Option<(u32, u32)> {
        let loc = loc.as_ref()?;
        if loc.line == 0 {
            return None;
        }
        self.by_path.get(&loc.file).map(|&id| (id, loc.line))
    }
    /// Real loc when resolvable, else listing (file 1).
    fn loc_or(&self, loc: &Option<SourceLoc>, listing_line: u32) -> (u32, u32) {
        self.resolve(loc).unwrap_or((1, listing_line))
    }
}

fn read_source(path: &str) -> Option<String> {
    if let Ok(s) = std::fs::read_to_string(path) {
        return Some(s);
    }
    // file!() paths are crate/workspace-relative; the
    // emitting process may run below the root.
    let mut dir = std::env::current_dir().ok()?;
    for _ in 0..8 {
        if let Ok(s) = std::fs::read_to_string(dir.join(path)) {
            return Some(s);
        }
        if !dir.pop() {
            break;
        }
    }
    None
}

fn build_sources(snap: &DesignSnapshot, listing: &Listing, project: &str) -> Sources {
    let mut wanted: Vec<String> = Vec::new();
    let mut want = |loc: &Option<SourceLoc>| {
        if let Some(loc) = loc {
            if loc.line > 0 && !wanted.contains(&loc.file) {
                wanted.push(loc.file.clone());
            }
        }
    };
    for comp in &snap.components {
        want(&comp.loc);
        for f in &comp.fields {
            want(&f.info.loc);
            for def in &f.trace_defs {
                want(&def.loc);
            }
        }
    }
    for a in &snap.actions {
        want(&a.loc);
    }
    for m in &snap.methods {
        want(&m.loc);
    }
    for iface in &snap.interfaces {
        for sig in &iface.signals {
            want(&sig.def.loc);
        }
    }
    for pr in &snap.probes {
        want(&pr.loc);
        for def in &pr.leaves {
            want(&def.loc);
        }
    }
    wanted.sort();
    let carried: HashMap<&str, &str> = snap
        .sources
        .iter()
        .map(|s| (s.path.as_str(), s.content.as_str()))
        .collect();
    let mut files = vec![(
        format!("{}.ratchet.txt", project.replace('/', "_")),
        listing.text.clone(),
    )];
    let mut by_path = HashMap::new();
    for path in wanted {
        let content = carried
            .get(path.as_str())
            .map(|s| s.to_string())
            .or_else(|| read_source(&path));
        if let Some(content) = content {
            by_path.insert(path.clone(), files.len() as u32 + 1);
            files.push((path, content));
        }
    }
    Sources { files, by_path }
}

/// Resolved (file_id, line) per entity, listing fallback.
struct LocMaps {
    comp: Vec<(u32, u32)>,
    field: HashMap<(usize, String), (u32, u32)>,
    action: HashMap<(usize, String), (u32, u32)>,
    method: HashMap<(usize, String), (u32, u32)>,
}

fn build_listing(snap: &DesignSnapshot, project: &str) -> Listing {
    let mut lines: Vec<String> = vec![
        format!("// {project}: generated design listing (placeholder source for KDB)."),
        "// Entities without a resolvable source location point into".into(),
        "// this listing instead of an invented source line.".into(),
        String::new(),
    ];
    let mut comp_line = vec![1u32; snap.components.len()];
    let mut field_line = HashMap::new();
    let mut action_line = HashMap::new();
    let mut method_line = HashMap::new();
    for comp in &snap.components {
        comp_line[comp.id] = (lines.len() + 1) as u32;
        let scope = comp.scope_path.join(".");
        lines.push(format!(
            "component {scope} : {} ({})",
            comp.type_name,
            comp.synth.name()
        ));
        for f in &comp.fields {
            field_line.insert((comp.id, f.info.name.clone()), (lines.len() + 1) as u32);
            match &f.info.probe_layer {
                // Probe layers: named in the listing with their
                // layer (and rw target, Q7); probe values are
                // not KDB/FST signals (the FST path-match
                // invariant -- a forced value traces under the
                // target's own signal name), the snapshot
                // carries them for layer grouping.
                Some(layer) => lines.push(match &f.info.probe_target {
                    Some(t) => format!(
                        "  field {} {} layer={layer} rw target={scope}.{t}",
                        f.info.name,
                        f.info.class.name()
                    ),
                    None if f.info.probe_state => format!(
                        "  field {} {} layer={layer} state",
                        f.info.name,
                        f.info.class.name()
                    ),
                    None => format!(
                        "  field {} {} layer={layer}",
                        f.info.name,
                        f.info.class.name()
                    ),
                }),
                None => lines.push(format!(
                    "  field {} {}",
                    f.info.name,
                    f.info.class.name()
                )),
            }
        }
        for a in snap.actions.iter().filter(|a| a.comp == comp.id) {
            action_line.insert((comp.id, a.name.clone()), (lines.len() + 1) as u32);
            let kind = match a.kind {
                ActionKind::Once => "once",
                ActionKind::Commit => "commit",
            };
            lines.push(format!("  action {} #[{kind}]", a.name));
        }
        for m in snap.methods.iter().filter(|m| m.comp == comp.id) {
            method_line.insert((comp.id, m.name.clone()), (lines.len() + 1) as u32);
            lines.push(format!("  callee {}", m.name));
        }
        lines.push(String::new());
    }
    if !snap.probes.is_empty() {
        lines.push(format!("probe layers: [{}]", snap.layers.join(", ")));
        for pr in &snap.probes {
            match &pr.target {
                Some(t) => lines.push(format!(
                    "  probe {} layer={} rw target={t}",
                    pr.path, pr.layer
                )),
                None if pr.state => {
                    lines.push(format!("  probe {} layer={} state", pr.path, pr.layer))
                }
                None => {
                    lines.push(format!("  probe {} layer={}", pr.path, pr.layer))
                }
            }
        }
        lines.push(String::new());
    }
    if !snap.compose_edges.is_empty() {
        // Settled composition edges (§14): listing records like
        // probes, not signals -- the FST path-match invariant is
        // untouched, negotiated parameters trace as the
        // specializations/config they lowered to.
        lines.push("compose edges:".into());
        for e in &snap.compose_edges {
            lines.push(format!(
                "  compose {}: {} [{}] {}",
                e.wrapper, e.bind, e.contract, e.edge
            ));
        }
        lines.push(String::new());
    }
    if !snap.schedule.is_empty() {
        lines.push("schedule:".into());
        for step in &snap.schedule {
            match step {
                ScheduleStep::Action(ai) => {
                    let a = &snap.actions[*ai];
                    lines.push(format!(
                        "  {}.{}",
                        snap.components[a.comp].scope_path.join("."),
                        a.name
                    ));
                }
                ScheduleStep::External(i) => {
                    let t = &snap.externals[*i];
                    lines.push(format!(
                        "  external {}.{}",
                        snap.components[t.comp].scope_path.join("."),
                        t.method
                    ));
                }
            }
        }
    }
    Listing {
        text: lines.join("\n") + "\n",
        comp_line,
        field_line,
        action_line,
        method_line,
    }
}

// ---------- module model ----------

struct SignalDefOut {
    name: String,
    ty: i32,
    decl_file: u32,
    decl_line: u32,
    direction: u32,
    type_name: String,
    msb: u32,
    is_signed: bool,
    enum_literals: Vec<String>,
}

struct ModuleOut {
    name: String,
    parent: u32, // module id, 0 = none
    def_file: u32,
    def_line: u32,
    signal_defs: Vec<SignalDefOut>, // definition modules only
    is_instance: bool,
    children: Vec<u32>,
    def_module: u32, // instance -> definition id, 0 for definitions
    /// Leaf widths in signal order (parallel to the definition's
    /// signal_defs for instances).
    widths: Vec<u32>,
    start_id: u32,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Driver {
    gid: u64,
    file: u32,
    line: u32,
    kind: u32, // 0 unknown/constant, 1 blocking/combinational, 2 reg (cross-cycle storage), 4 port
    edge: bool,
}

fn sanitize(label: &str) -> String {
    label
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
        .collect()
}

/// SignalType enum value + signed flag for a trace kind.
fn signal_type(kind: TraceKind) -> (i32, bool) {
    match kind {
        TraceKind::Logic => (3, false),  // LOGIC
        TraceKind::Bit => (4, false),    // BIT
        TraceKind::Signed => (3, true),  // LOGIC + is_signed
        TraceKind::Enum => (12, false),  // ENUM
    }
}

fn build_payload(snap: &DesignSnapshot, project: &str) -> Vec<u8> {
    let listing = build_listing(snap, project);
    let sources = build_sources(snap, &listing, project);
    let locs = LocMaps {
        comp: snap
            .components
            .iter()
            .map(|c| sources.loc_or(&c.loc, listing.comp_line[c.id]))
            .collect(),
        field: snap
            .components
            .iter()
            .flat_map(|c| {
                c.fields.iter().map(|f| {
                    (
                        (c.id, f.info.name.clone()),
                        sources.loc_or(
                            &f.info.loc,
                            listing
                                .field_line
                                .get(&(c.id, f.info.name.clone()))
                                .copied()
                                .unwrap_or(1),
                        ),
                    )
                })
            })
            .collect(),
        action: snap
            .actions
            .iter()
            .map(|a| {
                (
                    (a.comp, a.name.clone()),
                    sources.loc_or(
                        &a.loc,
                        listing
                            .action_line
                            .get(&(a.comp, a.name.clone()))
                            .copied()
                            .unwrap_or(1),
                    ),
                )
            })
            .collect(),
        method: snap
            .methods
            .iter()
            .map(|m| {
                (
                    (m.comp, m.name.clone()),
                    sources.loc_or(
                        &m.loc,
                        listing
                            .method_line
                            .get(&(m.comp, m.name.clone()))
                            .copied()
                            .unwrap_or(1),
                    ),
                )
            })
            .collect(),
    };

    // Scope tree from component paths + every trace leaf.
    let mut tree = ScopeTree::new();
    for comp in &snap.components {
        let idx = tree.ensure(&comp.scope_path);
        tree.nodes[idx].comp = Some(comp.id);
    }
    for comp in &snap.components {
        for f in &comp.fields {
            for def in &f.trace_defs {
                let parent = tree.ensure(&def.path[..def.path.len() - 1]);
                tree.nodes[parent].signals.push(Leaf {
                    def: def.clone(),
                    direction: 0,
                    origin: Origin::Field { comp: comp.id, field: f.info.name.clone() },
                });
            }
        }
    }
    // Interface scope path -> label, for definition naming.
    let mut iface_label: HashMap<Vec<String>, String> = HashMap::new();
    for (ii, iface) in snap.interfaces.iter().enumerate() {
        let comp = &snap.components[iface.target.comp];
        let mut scope = comp.scope_path.clone();
        scope.push(match iface.target.index {
            Some(i) => format!("{}[{}]", iface.target.method, i),
            None => iface.target.method.clone(),
        });
        iface_label.insert(
            scope,
            format!("{}_{}", comp.type_name, iface.target.method),
        );
        for sig in &iface.signals {
            let parent = tree.ensure(&sig.def.path[..sig.def.path.len() - 1]);
            let direction = match sig.part {
                InterfacePart::Arg | InterfacePart::Call => 1,
                InterfacePart::Ret
                | InterfacePart::Rdy
                | InterfacePart::RespValid
                | InterfacePart::Resp => 2,
            };
            tree.nodes[parent].signals.push(Leaf {
                def: sig.def.clone(),
                direction,
                origin: Origin::Interface { iface: ii, part: sig.part },
            });
        }
    }

    // Roots and the synthetic TOP when the design has several.
    let roots: Vec<usize> = tree
        .nodes
        .iter()
        .enumerate()
        .filter(|(_, n)| n.parent.is_none())
        .map(|(i, _)| i)
        .collect();
    let synthetic_top = roots.len() != 1;

    // Instance preorder: synthetic TOP first when present, else the
    // single root; children in insertion order.
    let mut preorder: Vec<Option<usize>> = Vec::new(); // None = synthetic TOP
    fn walk(tree: &ScopeTree, idx: usize, out: &mut Vec<Option<usize>>) {
        out.push(Some(idx));
        for &c in &tree.nodes[idx].children {
            walk(tree, c, out);
        }
    }
    if synthetic_top {
        preorder.push(None);
        for &r in &roots {
            walk(&tree, r, &mut preorder);
        }
    } else {
        walk(&tree, roots[0], &mut preorder);
    }

    // Enum type definitions, deduplicated by (width, literal names).
    let mut enum_types: Vec<(String, u32, Vec<String>, (u32, u32))> = Vec::new();
    let mut enum_type_of: HashMap<(u32, Vec<String>), String> = HashMap::new();
    // Leaf declaration: the leaf's own site (struct member
    // definition) when resolvable, else the owning field /
    // method site (real or listing fallback).
    let decl_loc_of = |leaf: &Leaf| -> (u32, u32) {
        if let Some(loc) = sources.resolve(&leaf.def.loc) {
            return loc;
        }
        match &leaf.origin {
            Origin::Field { comp, field } => locs
                .field
                .get(&(*comp, field.clone()))
                .copied()
                .unwrap_or((1, 1)),
            Origin::Interface { iface, .. } => {
                let t = &snap.interfaces[*iface].target;
                locs.method
                    .get(&(t.comp, t.method.clone()))
                    .copied()
                    .unwrap_or((1, 1))
            }
        }
    };
    for node in &tree.nodes {
        for leaf in &node.signals {
            if leaf.def.kind == TraceKind::Enum {
                let names = leaf.def.enum_names.clone().unwrap_or_default();
                let key = (leaf.def.width, names.clone());
                if !enum_type_of.contains_key(&key) {
                    let name = format!("__ratchet_enum_{}", enum_types.len());
                    enum_type_of.insert(key, name.clone());
                    enum_types.push((name, leaf.def.width, names, decl_loc_of(leaf)));
                }
            }
        }
    }

    let signal_def_of = |leaf: &Leaf| -> SignalDefOut {
        let (ty, is_signed) = signal_type(leaf.def.kind);
        let (type_name, enum_literals) = if leaf.def.kind == TraceKind::Enum {
            let names = leaf.def.enum_names.clone().unwrap_or_default();
            (
                enum_type_of
                    .get(&(leaf.def.width, names.clone()))
                    .cloned()
                    .unwrap_or_default(),
                names,
            )
        } else {
            (String::new(), Vec::new())
        };
        let (decl_file, decl_line) = decl_loc_of(leaf);
        SignalDefOut {
            name: leaf.def.path.last().cloned().unwrap_or_default(),
            ty,
            decl_file,
            decl_line,
            direction: leaf.direction,
            type_name,
            msb: leaf.def.width.saturating_sub(1),
            is_signed,
            enum_literals,
        }
    };

    // Definition modules: group instances by (label, signal shape).
    type ShapeKey = Vec<(String, u32, i32, bool, u32, String, (u32, u32))>;
    let mut def_index: HashMap<(String, ShapeKey), usize> = HashMap::new();
    let mut defs: Vec<ModuleOut> = Vec::new();
    let mut def_name_used: HashMap<String, usize> = HashMap::new();
    // node index -> definition module position in `defs`
    let mut node_def: HashMap<Option<usize>, usize> = HashMap::new();
    for entry in &preorder {
        let (label, signals, def_loc): (String, &[Leaf], (u32, u32)) = match entry {
            None => ("TOP".to_string(), &[], (1, 1)),
            Some(idx) => {
                let node = &tree.nodes[*idx];
                let label = if let Some(ci) = node.comp {
                    snap.components[ci].type_name.clone()
                } else if let Some(l) = iface_label.get(&node.path) {
                    l.clone()
                } else {
                    let seg = node.path.last().cloned().unwrap_or_default();
                    seg.split('[').next().unwrap_or(&seg).to_string()
                };
                let def_loc = match node.comp {
                    Some(ci) => locs.comp[ci],
                    None => node
                        .signals
                        .first()
                        .map(|l| decl_loc_of(l))
                        .unwrap_or((1, 1)),
                };
                (label, &node.signals, def_loc)
            }
        };
        let shape: ShapeKey = signals
            .iter()
            .map(|l| {
                let (ty, signed) = signal_type(l.def.kind);
                (
                    l.def.path.last().cloned().unwrap_or_default(),
                    l.def.width,
                    ty,
                    signed,
                    l.direction,
                    l.def.enum_names.clone().unwrap_or_default().join("\u{1}"),
                    decl_loc_of(l),
                )
            })
            .collect();
        let key = (label.clone(), shape);
        let di = *def_index.entry(key).or_insert_with(|| {
            let base = format!("work@{}", sanitize(&label));
            let n = def_name_used.entry(base.clone()).or_default();
            let name = if *n == 0 { base } else { format!("{base}_{n}") };
            *n += 1;
            defs.push(ModuleOut {
                name,
                parent: 0,
                def_file: def_loc.0,
                def_line: def_loc.1,
                signal_defs: signals.iter().map(&signal_def_of).collect(),
                is_instance: false,
                children: Vec::new(),
                def_module: 0,
                widths: signals.iter().map(|l| l.def.width).collect(),
                start_id: 0,
            });
            defs.len() - 1
        });
        node_def.insert(*entry, di);
    }

    // Instance modules in preorder; ids follow the definition block.
    let def_count = defs.len() as u32;
    let mut inst_id: HashMap<Option<usize>, u32> = HashMap::new();
    for (i, entry) in preorder.iter().enumerate() {
        inst_id.insert(*entry, def_count + 1 + i as u32);
    }
    let mut modules: Vec<ModuleOut> = defs;
    // Leaf global ids, assigned module by module below; first record
    // each instance leaf's (node, position) for driver resolution.
    let mut leaf_gid: HashMap<(usize, usize), u32> = HashMap::new();
    let mut gid_cursor: u32 = modules.iter().map(|m| m.widths.len() as u32).sum();
    for entry in &preorder {
        let (name, parent, children, widths, def_loc) = match entry {
            None => (
                "TOP".to_string(),
                0,
                roots.iter().map(|r| inst_id[&Some(*r)]).collect::<Vec<_>>(),
                Vec::new(),
                (1, 1),
            ),
            Some(idx) => {
                let node = &tree.nodes[*idx];
                let parent = match node.parent {
                    Some(p) => inst_id[&Some(p)],
                    None => {
                        if synthetic_top {
                            inst_id[&None]
                        } else {
                            0
                        }
                    }
                };
                (
                    node.path.last().cloned().unwrap_or_default(),
                    parent,
                    node.children.iter().map(|c| inst_id[&Some(*c)]).collect(),
                    node.signals.iter().map(|l| l.def.width).collect::<Vec<_>>(),
                    match node.comp {
                        Some(ci) => locs.comp[ci],
                        None => node
                            .signals
                            .first()
                            .map(|l| decl_loc_of(l))
                            .unwrap_or((1, 1)),
                    },
                )
            }
        };
        if let Some(idx) = entry {
            for pos in 0..tree.nodes[*idx].signals.len() {
                leaf_gid.insert((*idx, pos), gid_cursor + pos as u32);
            }
            gid_cursor += widths.len() as u32;
        }
        modules.push(ModuleOut {
            name,
            parent,
            def_file: def_loc.0,
            def_line: def_loc.1,
            signal_defs: Vec::new(),
            is_instance: true,
            children,
            def_module: node_def[entry] as u32 + 1,
            widths,
            start_id: 0,
        });
    }
    // Signal-instance ranges partition the array in module order.
    let mut cursor = 0u32;
    for m in &mut modules {
        m.start_id = cursor;
        cursor += m.widths.len() as u32;
    }
    let total_insts = cursor as usize;
    let top_module_id = inst_id[&preorder[0]];

    // ---- driver derivation (field-level, from summaries) ----
    let drivers = derive_drivers(snap, &tree, &leaf_gid, &sources, &locs, total_insts);

    encode(project, &sources, &modules, &drivers, &enum_types, top_module_id)
}

/// Role of a leaf within its field: the first path segment below the
/// field segment (`valid`, `consumed`, `payload`, `value`, `len`,
/// `entries[i]`, `init`, or a struct member / array element name).
fn leaf_role(leaf: &Leaf, scope_len: usize) -> String {
    // path = scope + [field or field[i]] + [role...]; a direct leaf
    // (scalar state) has no role segment.
    leaf.def
        .path
        .get(scope_len + 1)
        .map(|s| s.split('[').next().unwrap_or(s).to_string())
        .unwrap_or_default()
}

#[derive(Clone, Copy, PartialEq)]
enum Op {
    Set,
    Consume,
    Payload,
    ValidTest,
    Peek,
    ConsumedTest,
    ControlTest,
    Take,
    All,
}

/// Does a leaf take part in `op` on its field? Role refinement for
/// pending/next/batch shapes; everything else is field-level (all
/// leaves). Falls back to all leaves when the role filter would
/// empty the set (shapes the role names do not describe).
fn op_leaves(
    leaves: &[(usize, usize, &Leaf)],
    scope_len: usize,
    class: FieldClass,
    batch: bool,
    op: Op,
) -> Vec<(usize, usize)> {
    let roles: &[&str] = match (class, batch, op) {
        (FieldClass::Pending, false, Op::Set) => &["valid", "consumed", "payload"],
        (FieldClass::Pending, false, Op::Consume) => &["consumed"],
        (FieldClass::Pending, false, Op::Payload) => &["payload"],
        (FieldClass::Pending, false, Op::ValidTest) => &["valid"],
        (FieldClass::Pending, false, Op::Peek) => &["payload"],
        (FieldClass::Pending, false, Op::ConsumedTest) => &["consumed"],
        (FieldClass::Pending, true, Op::Set) => &["len", "entries"],
        (FieldClass::Pending, true, Op::Consume) => &["len", "entries"],
        (FieldClass::Pending, true, Op::Peek) => &["entries"],
        (FieldClass::Pending, true, Op::ControlTest) => &["len"],
        (FieldClass::Next, _, Op::Set) => &["valid", "value"],
        (FieldClass::Next, _, Op::ValidTest) => &["valid"],
        (FieldClass::Next, _, Op::Peek) => &["value"],
        (FieldClass::Next, _, Op::Take) => &["valid"],
        _ => &[],
    };
    let all: Vec<(usize, usize)> = leaves.iter().map(|(n, p, _)| (*n, *p)).collect();
    if roles.is_empty() {
        return all;
    }
    let filtered: Vec<(usize, usize)> = leaves
        .iter()
        .filter(|(_, _, leaf)| roles.contains(&leaf_role(leaf, scope_len).as_str()))
        .map(|(n, p, _)| (*n, *p))
        .collect();
    if filtered.is_empty() {
        all
    } else {
        filtered
    }
}

fn slot_overlaps(a: &SlotRef, b: &SlotRef) -> bool {
    a.field == b.field
        && (a.elem == Elem::Whole
            || b.elem == Elem::Whole
            || a.elem == b.elem
            || a.elem == Elem::Family
            || b.elem == Elem::Family)
}

fn derive_drivers(
    snap: &DesignSnapshot,
    tree: &ScopeTree,
    leaf_gid: &HashMap<(usize, usize), u32>,
    srcs: &Sources,
    locs: &LocMaps,
    total_insts: usize,
) -> Vec<Vec<Driver>> {
    let mut drivers: Vec<Vec<Driver>> = vec![Vec::new(); total_insts];
    let mut seen: Vec<HashSet<Driver>> = vec![HashSet::new(); total_insts];
    let gid = |np: (usize, usize)| leaf_gid[&np];

    // Field metadata lookup.
    let field_info = |comp: usize, field: &str| {
        snap.components[comp]
            .fields
            .iter()
            .find(|f| f.info.name == field)
            .map(|f| (f.info.class, f.info.batch, f.info.paired_state.clone()))
    };
    let field_vis = |comp: usize, field: &str| -> Option<Vis> {
        snap.components[comp]
            .fields
            .iter()
            .find(|f| f.info.name == field)
            .and_then(|f| f.info.vis)
    };
    // KDB driver kind is the target signal's storage class: state is
    // cross-cycle storage (reg, 2); a pending slot is reg only when
    // its visibility class is pipe (bypass is a same-cycle through
    // path, 1); next fields are next-state combinational values (1).
    let field_driver_kind = |comp: usize, field: &str| -> u32 {
        let (class, _, _) =
            field_info(comp, field).unwrap_or((FieldClass::Plain, false, None));
        match class {
            FieldClass::State => 2,
            FieldClass::Pending => {
                let vis = field_vis(comp, field).or_else(|| {
                    snap.methods.iter().find_map(|m| {
                        if m.comp == comp
                            && (m.summary.set_writes.iter().any(|r| r.field == field)
                                || m
                                    .summary
                                    .batch_pushes
                                    .iter()
                                    .any(|r| r.field == field))
                        {
                            m.vis
                        } else {
                            None
                        }
                    })
                });
                if vis == Some(Vis::Pipe) {
                    2
                } else {
                    1
                }
            }
            FieldClass::Next => 1,
            _ => 1,
        }
    };
    // Leaf indexes by origin, built once: (comp, field) and
    // (interface, part) -> (node, position) in trace order.
    let mut field_index: HashMap<(usize, String), Vec<(usize, usize)>> = HashMap::new();
    let mut iface_index: HashMap<(usize, InterfacePart), Vec<(usize, usize)>> =
        HashMap::new();
    for (ni, node) in tree.nodes.iter().enumerate() {
        for (pos, leaf) in node.signals.iter().enumerate() {
            match &leaf.origin {
                Origin::Field { comp, field } => {
                    field_index.entry((*comp, field.clone())).or_default().push((ni, pos));
                }
                Origin::Interface { iface, part } => {
                    iface_index.entry((*iface, *part)).or_default().push((ni, pos));
                }
            }
        }
    }
    // Leaves of (comp, field, elem) taking part in `op`, as gids.
    // `family` refines an indexed-family parameter to the bound
    // interface's concrete index.
    let leaves_of = |comp: usize,
                     field: &str,
                     elem: Elem,
                     op: Op,
                     family: Option<usize>|
     -> Vec<u32> {
        let elem = match (elem, family) {
            (Elem::Family, Some(i)) => Elem::Index(i),
            (e, _) => e,
        };
        let scope = &snap.components[comp].scope_path;
        let mut leaves: Vec<(usize, usize, &Leaf)> = field_index
            .get(&(comp, field.to_string()))
            .map(|v| {
                v.iter()
                    .map(|&(ni, pos)| (ni, pos, &tree.nodes[ni].signals[pos]))
                    .collect()
            })
            .unwrap_or_default();
        if let Elem::Index(i) = elem {
            let want = format!("{field}[{i}]");
            let filtered: Vec<_> = leaves
                .iter()
                .filter(|(_, _, leaf)| {
                    leaf.def.path.get(scope.len()).map(|s| s.as_str()) == Some(want.as_str())
                        || leaf.def.path.get(scope.len() + 1).map(|s| s.as_str())
                            == Some(&format!("[{i}]"))
                })
                .cloned()
                .collect();
            if !filtered.is_empty() {
                leaves = filtered;
            }
        }
        let (class, batch, _) = field_info(comp, field).unwrap_or((FieldClass::Plain, false, None));
        op_leaves(&leaves, scope.len(), class, batch, op)
            .into_iter()
            .map(gid)
            .collect()
    };
    // Interface leaves by part, as gids.
    let iface_leaves = |iface: usize, part: InterfacePart| -> Vec<u32> {
        iface_index
            .get(&(iface, part))
            .map(|v| v.iter().map(|&np| gid(np)).collect())
            .unwrap_or_default()
    };
    let iface_of_target = |t: &Target| snap.interfaces.iter().position(|i| &i.target == t);

    let add = |drivers: &mut Vec<Vec<Driver>>,
                   seen: &mut Vec<HashSet<Driver>>,
                   driven: &[u32],
                   sources: &[u32],
                   loc: (u32, u32),
                   kind: u32,
                   edge: bool| {
        for &d in driven {
            for &s in sources {
                if s == d {
                    continue;
                }
                let drv = Driver {
                    gid: s as u64,
                    file: loc.0,
                    line: loc.1,
                    kind,
                    edge,
                };
                if seen[d as usize].insert(drv) {
                    drivers[d as usize].push(drv);
                }
            }
        }
    };

    // Read/write field sets of a summary, role-refined.
    let read_gids = |comp: usize, s: &Summary, family: Option<usize>| -> Vec<u32> {
        let mut out: Vec<u32> = Vec::new();
        let mut push = |v: Vec<u32>| {
            for g in v {
                if !out.contains(&g) {
                    out.push(g);
                }
            }
        };
        for r in &s.valid_tests {
            push(leaves_of(comp, &r.field, r.elem, Op::ValidTest, family));
        }
        for r in &s.peeks {
            push(leaves_of(comp, &r.field, r.elem, Op::Peek, family));
        }
        for r in &s.consumed_tests {
            push(leaves_of(comp, &r.field, r.elem, Op::ConsumedTest, family));
        }
        for r in &s.control_tests {
            push(leaves_of(comp, &r.field, r.elem, Op::ControlTest, family));
        }
        // consume()/drain() return the payload/entries and
        // peek_mut() reads the payload: both are reads as well as
        // writes in summary terms.
        for r in s.consume_writes.iter().chain(&s.payload_writes) {
            push(leaves_of(comp, &r.field, r.elem, Op::Peek, family));
        }
        for r in &s.takes {
            push(leaves_of(comp, &r.field, r.elem, Op::All, family));
        }
        for r in &s.gets {
            push(leaves_of(comp, &r.field, r.elem, Op::All, family));
        }
        for f in s.field_reads.iter().chain(&s.helper_ref).chain(&s.helper_mut) {
            push(leaves_of(comp, f, Elem::Whole, Op::All, family));
        }
        out
    };
    let write_ops = |s: &Summary| -> Vec<(SlotRef, Op)> {
        let mut out: Vec<(SlotRef, Op)> = Vec::new();
        for r in &s.set_writes {
            out.push((r.clone(), Op::Set));
        }
        for r in &s.consume_writes {
            out.push((r.clone(), Op::Consume));
        }
        for r in &s.payload_writes {
            out.push((r.clone(), Op::Payload));
        }
        for r in &s.takes {
            out.push((r.clone(), Op::Take));
        }
        for r in &s.helper_writes {
            out.push((r.clone(), Op::All));
        }
        for f in s.field_writes.iter().chain(&s.helper_mut) {
            out.push((SlotRef::new(f, Elem::Whole), Op::All));
        }
        out
    };

    // Resolve a call site to its interface indices. A dynamic index
    // on a caller array widens to every element (§3 caller arrays).
    let resolve_calls = |comp: usize, caller_field: &str, elem: Elem| -> Vec<usize> {
        let mut out = Vec::new();
        for cf in snap
            .caller_fields
            .iter()
            .filter(|cf| cf.comp == comp && cf.name == caller_field)
        {
            let matches = match (cf.elem, elem) {
                (None, _) => true,
                (Some(_), Elem::Whole) => true,
                (Some(i), Elem::Index(j)) => i == j,
                (Some(_), Elem::Family) => true,
            };
            if !matches {
                continue;
            }
            if let Some(ii) = cf.target.as_ref().and_then(iface_of_target) {
                if !out.contains(&ii) {
                    out.push(ii);
                }
            }
        }
        out
    };

    let is_latency_iface = |ii: usize| -> bool {
        let t = &snap.interfaces[ii].target;
        snap.methods.iter().any(|m| {
            m.comp == t.comp && m.name == t.method && m.latency.is_some()
        })
    };

    // Actions: field writes <- action reads (+ call ret/rdy values);
    // callee argument + call strobe <- calling action's reads.
    for action in &snap.actions {
        let loc = locs
            .action
            .get(&(action.comp, action.name.clone()))
            .copied()
            .unwrap_or((1, 1));
        // KDB driver kind is the target's storage class (state and
        // pipe-visible pending are reg, 2; bypass pending and next
        // are combinational, 1). `edge` marks COMMIT-phase drivers.
        let edge = matches!(action.kind, ActionKind::Commit);
        let mut reads = read_gids(action.comp, &action.summary, None);
        for call in &action.summary.calls {
            for ii in resolve_calls(action.comp, &call.caller_field, call.elem) {
                let call_reads: Vec<u32> = match call.form {
                    CallForm::Call | CallForm::TryCall => iface_leaves(ii, InterfacePart::Ret)
                        .into_iter()
                        .chain(iface_leaves(ii, InterfacePart::Rdy))
                        .collect(),
                    CallForm::Rdy => iface_leaves(ii, InterfacePart::Rdy),
                    CallForm::RespValid => iface_leaves(ii, InterfacePart::RespValid),
                    CallForm::Resp => iface_leaves(ii, InterfacePart::RespValid)
                        .into_iter()
                        .chain(iface_leaves(ii, InterfacePart::Resp))
                        .collect(),
                };
                for g in call_reads {
                    if !reads.contains(&g) {
                        reads.push(g);
                    }
                }
            }
        }
        for (r, op) in write_ops(&action.summary) {
            let driven = leaves_of(action.comp, &r.field, r.elem, op, None);
            let kind = field_driver_kind(action.comp, &r.field);
            add(&mut drivers, &mut seen, &driven, &reads, loc, kind, edge);
        }
        for call in &action.summary.calls {
            if !matches!(call.form, CallForm::Call | CallForm::TryCall) {
                continue;
            }
            for ii in resolve_calls(action.comp, &call.caller_field, call.elem) {
                // The argument of this call cannot be driven by this
                // call's own ret/rdy.
                let own: HashSet<u32> = iface_leaves(ii, InterfacePart::Ret)
                    .into_iter()
                    .chain(iface_leaves(ii, InterfacePart::Rdy))
                    .collect();
                let sources: Vec<u32> =
                    reads.iter().copied().filter(|g| !own.contains(g)).collect();
                let driven: Vec<u32> = iface_leaves(ii, InterfacePart::Arg)
                    .into_iter()
                    .chain(iface_leaves(ii, InterfacePart::Call))
                    .collect();
                add(&mut drivers, &mut seen, &driven, &sources, loc, 4, false);
                if is_latency_iface(ii) {
                    let own_resp: HashSet<u32> =
                        iface_leaves(ii, InterfacePart::RespValid)
                            .into_iter()
                            .chain(iface_leaves(ii, InterfacePart::Resp))
                            .collect();
                    let resp_sources: Vec<u32> = sources
                        .iter()
                        .copied()
                        .filter(|g| !own_resp.contains(g))
                        .collect();
                    let resp_driven: Vec<u32> =
                        iface_leaves(ii, InterfacePart::RespValid)
                            .into_iter()
                            .chain(iface_leaves(ii, InterfacePart::Resp))
                            .collect();
                    add(&mut drivers, &mut seen, &resp_driven, &resp_sources, loc, 4, false);
                }
            }
        }
    }

    // Methods: field writes and ret <- method reads + argument;
    // rdy <- guard reads + derived-rdy slot equation.
    for method in &snap.methods {
        let loc = locs
            .method
            .get(&(method.comp, method.name.clone()))
            .copied()
            .unwrap_or((1, 1));
        let ifaces: Vec<usize> = snap
            .interfaces
            .iter()
            .enumerate()
            .filter(|(_, i)| {
                i.target.comp == method.comp && i.target.method == method.name
            })
            .map(|(i, _)| i)
            .collect();
        if ifaces.is_empty() {
            let field_reads = read_gids(method.comp, &method.summary, None);
            for (r, op) in write_ops(&method.summary) {
                let driven = leaves_of(method.comp, &r.field, r.elem, op, None);
                let kind = field_driver_kind(method.comp, &r.field);
                add(&mut drivers, &mut seen, &driven, &field_reads, loc, kind, false);
            }
            continue;
        }
        for ii in ifaces {
            let family = snap.interfaces[ii].target.index;
            let mut reads = read_gids(method.comp, &method.summary, family);
            for g in iface_leaves(ii, InterfacePart::Arg) {
                if !reads.contains(&g) {
                    reads.push(g);
                }
            }
            for (r, op) in write_ops(&method.summary) {
                let driven = leaves_of(method.comp, &r.field, r.elem, op, family);
                let kind = field_driver_kind(method.comp, &r.field);
                add(&mut drivers, &mut seen, &driven, &reads, loc, kind, false);
            }
            let ret = iface_leaves(ii, InterfacePart::Ret);
            add(&mut drivers, &mut seen, &ret, &reads, loc, 4, false);
            // Derived rdy: guard reads, plus validity/consumed (or
            // batch occupancy) of every set-write slot not freed on
            // every path before its set.
            let mut rdy_sources = read_gids(method.comp, &method.guard, family);
            for r in &method.summary.set_writes {
                if method
                    .summary
                    .consume_before_set
                    .iter()
                    .any(|c| slot_overlaps(c, r))
                {
                    continue;
                }
                let (class, batch, _) = field_info(method.comp, &r.field)
                    .unwrap_or((FieldClass::Plain, false, None));
                let ops: &[Op] = match (class, batch) {
                    (FieldClass::Pending, true) => &[Op::ControlTest],
                    (FieldClass::Pending, false) => &[Op::ValidTest, Op::ConsumedTest],
                    _ => &[],
                };
                for op in ops {
                    for g in leaves_of(method.comp, &r.field, r.elem, *op, family) {
                        if !rdy_sources.contains(&g) {
                            rdy_sources.push(g);
                        }
                    }
                }
            }
            let rdy = iface_leaves(ii, InterfacePart::Rdy);
            add(&mut drivers, &mut seen, &rdy, &rdy_sources, loc, 4, false);
        }
    }

    // Auto-commit: paired state <- next value + valid (edge).
    // Pending invalidation: valid <- consumed (edge, at COMMIT).
    for comp in &snap.components {
        for f in &comp.fields {
            let loc = locs
                .field
                .get(&(comp.id, f.info.name.clone()))
                .copied()
                .unwrap_or((1, 1));
            if f.info.class == FieldClass::Next {
                if let Some(state) = &f.info.paired_state {
                    let driven = leaves_of(comp.id, state, Elem::Whole, Op::All, None);
                    let sources = leaves_of(comp.id, &f.info.name, Elem::Whole, Op::All, None);
                    add(&mut drivers, &mut seen, &driven, &sources, loc, 2, true);
                }
            }
            if f.info.class == FieldClass::Pending && !f.info.batch {
                let valid = leaves_of(comp.id, &f.info.name, Elem::Whole, Op::ValidTest, None);
                let consumed =
                    leaves_of(comp.id, &f.info.name, Elem::Whole, Op::ConsumedTest, None);
                let kind = field_driver_kind(comp.id, &f.info.name);
                add(&mut drivers, &mut seen, &valid, &consumed, loc, kind, true);
            }
        }
    }

    // Constant/testbench sentinel for instance leaves with no
    // derived driver. Definition-module signals (the leading range)
    // intentionally carry no drivers at all: full sets live on
    // instances, and global signal 0 must drive nothing.
    let first_instance_gid = leaf_gid.values().min().copied().unwrap_or(0);
    for (ni, node) in tree.nodes.iter().enumerate() {
        for (pos, leaf) in node.signals.iter().enumerate() {
            let g = gid((ni, pos));
            if g >= first_instance_gid && drivers[g as usize].is_empty() {
                // Sentinel loc = the leaf's declaration site
                // (member definition for struct members).
                let loc = srcs.resolve(&leaf.def.loc).unwrap_or_else(|| {
                    match &leaf.origin {
                        Origin::Field { comp, field } => locs
                            .field
                            .get(&(*comp, field.clone()))
                            .copied()
                            .unwrap_or((1, 1)),
                        Origin::Interface { iface, .. } => {
                            let t = &snap.interfaces[*iface].target;
                            locs.method
                                .get(&(t.comp, t.method.clone()))
                                .copied()
                                .unwrap_or((1, 1))
                        }
                    }
                });
                drivers[g as usize].push(Driver {
                    gid: 0,
                    file: loc.0,
                    line: loc.1,
                    kind: 0,
                    edge: false,
                });
            }
        }
    }
    drivers
}

// ---------- protobuf encoding ----------

fn encode(
    project: &str,
    sources: &Sources,
    modules: &[ModuleOut],
    drivers: &[Vec<Driver>],
    enum_types: &[(String, u32, Vec<String>, (u32, u32))],
    top_module_id: u32,
) -> Vec<u8> {
    let mut kb = Msg::new();

    // 1 header
    let created = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| format!("{}s since epoch", d.as_secs()))
        .unwrap_or_default();
    let mut header = Msg::new();
    header.str(1, "1.0").str(2, project).str(3, &created);
    kb.msg(1, &header);

    // 2 file_infos / 3 file_contents: listing first, then
    // real model source files with contents.
    for (file_path, text) in &sources.files {
        let total_lines = text.lines().count().max(1) as u32;
        let offsets: Vec<u32> = {
            let bytes = text.as_bytes();
            let mut offs = vec![0u32];
            let mut line = 1u32;
            for (i, &b) in bytes.iter().enumerate() {
                if b == b'\n' {
                    line += 1;
                    if (line - 1) % 256 == 0 && line <= total_lines {
                        offs.push((i + 1) as u32);
                    }
                }
            }
            offs
        };
        let mut info = Msg::new();
        info.str(1, file_path)
            .u32(2, total_lines)
            .packed_u32(3, &offsets);
        kb.msg(2, &info);
        let mut content = Msg::new();
        content.bytes(1, text.as_bytes());
        kb.msg(3, &content);
    }

    // 4 modules
    for m in modules {
        let mut mm = Msg::new();
        mm.str(1, &m.name).u32(2, m.parent);
        let mut defloc = Msg::new();
        defloc.u32(1, m.def_file).u32(2, m.def_line).u32(3, m.def_line);
        mm.msg(3, &defloc);
        for sd in &m.signal_defs {
            let mut s = Msg::new();
            s.str(2, &sd.name).enum_(3, sd.ty);
            let mut decl = Msg::new();
            decl.u32(1, sd.decl_file).u32(2, sd.decl_line);
            s.msg(4, &decl);
            s.enum_(5, sd.direction as i32)
                .str(6, &sd.type_name)
                .u32(10, sd.msb)
                .bool(13, sd.is_signed);
            for (i, lit) in sd.enum_literals.iter().enumerate() {
                let mut e = Msg::new();
                e.str(1, lit).u32(2, i as u32);
                s.msg(12, &e);
            }
            mm.msg(4, &s);
        }
        mm.bool(6, m.is_instance)
            .packed_u32(7, &m.children)
            .u32(8, m.def_module)
            .u32(9, m.start_id);
        kb.msg(4, &mm);
    }

    // 5 hierarchies: exactly one, all modules.
    let all_ids: Vec<u32> = (1..=modules.len() as u32).collect();
    let mut hier = Msg::new();
    hier.u32(1, top_module_id).packed_u32(2, &all_ids);
    kb.msg(5, &hier);

    // 6 all_signal_insts + 7 all_driver_locations (clean partition).
    let mut pool: Vec<Driver> = Vec::new();
    for (mi, m) in modules.iter().enumerate() {
        for (pos, &width) in m.widths.iter().enumerate() {
            let g = (m.start_id as usize) + pos;
            let drv = &drivers[g];
            let mut inst = Msg::new();
            inst.u32(3, width.saturating_sub(1))
                .u32(5, mi as u32 + 1)
                .u32(6, pool.len() as u32)
                .u32(7, drv.len().min(u16::MAX as usize) as u32);
            kb.msg(6, &inst);
            pool.extend(drv.iter().take(u16::MAX as usize));
        }
    }
    for d in &pool {
        let mut dm = Msg::new();
        // Tag 5 file_id is an extension: loaders without it
        // derive the file from the driver signal's
        // declaration (exact when action and source share
        // a file, the common case).
        dm.u64(1, d.gid)
            .u32(2, d.line)
            .enum_(3, d.kind as i32)
            .bool(4, d.edge)
            .u32(5, d.file);
        kb.msg(7, &dm);
    }

    // 8 type_definitions (enum literals survive only here).
    for (name, _width, literals, decl_loc) in enum_types {
        let mut td = Msg::new();
        td.str(1, name)
            .enum_(2, 12)
            .u32(3, decl_loc.0)
            .u32(4, decl_loc.1)
            .u32(5, decl_loc.1);
        for (i, lit) in literals.iter().enumerate() {
            let mut e = Msg::new();
            e.str(1, lit).u32(2, i as u32);
            td.msg(7, &e);
        }
        kb.msg(8, &td);
    }
    kb.finish()
}
