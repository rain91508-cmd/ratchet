//! SV assertion-emission backend (C3 G1) and the shared
//! leaf-binding discipline for refinement (C3 G2).
//!
//! A property leaf binds to exactly one of:
//! - a boundary-state leaf: the ratchet-sv version-signal
//!   table (`Emitted::signals` / `EmittedDesign::signals`)
//!   names its schedule-versioned signals. The leaf value
//!   during tick N is the boundary state at the start of
//!   tick N, which is the end-of-ONCE (`v`) version of
//!   cycle N-1 — so state leaves are *registered* bindings:
//!   the monitor samples the `v`-phase observation port at
//!   the edge ending each cycle and presents it during the
//!   next; at cycle 0 it presents the encoder init constant.
//!   (The `q` register during cycle N is the post-COMMIT
//!   value of tick N, a different value whenever COMMIT
//!   writes the leaf; binding a property leaf to `q` would
//!   silently shift its meaning.)
//! - a callee input leaf `<m>_called`: the fire condition
//!   `<m>_valid && <m>_ready` (combinational).
//! - a callee argument leaf `<m>_arg0` (scalar): `<m>_arg`.
//! - a callee return leaf `<m>_ret` (scalar): `<m>_ret`.
//! - a caller-environment ok leaf `<f>_site<k>_ok`:
//!   the caller port group's `<prefix>_ready` input.
//! - a caller return leaf (scalar): `<prefix>_ret` input.
//!
//! Refused by name: composite (struct/enum/Option/array)
//! argument/return leaves (packed-slice binding is not yet
//! generated), leaves with no version signal and no port
//! (plain config fields, blackbox state), state leaves
//! whose `v` phase or observation port is absent
//! (emission without `expose_versions`), and unknown leaves.
//!
//! The monitor is plain RTL: leaf registers + a history
//! shift register over the property's decision window, a
//! combinational attempt evaluation mirroring the concrete
//! evaluator (`prop::Prop::eval`) exactly, and
//! assert/assume/cover statements under
//! `RATCHET_FORMAL_ASSERT` for yosys/SymbiYosys. Native SVA
//! sequences are deliberately not the primary form (the
//! yosys SVA subset is weak); `bad`/`hit`/`attempt_valid`
//! outputs carry the verdict for simulation testbenches.
//! Attempt t is decided at cycle t+window; `bad` is high
//! during that cycle iff attempt t violates the property.
//! Attempts needing `$past` history before cycle 0 are
//! undecided (`attempt_valid` low), never passes — the
//! evaluator's `None` verdict.

use crate::encode::Encoded;
use crate::prop::{NamedProp, Prop, PropKind};
use crate::smt::{Expr, Sort};
use ratchet_sv::{LeafClass, PortGroup, PortKind, VersionSignal};
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::Command;
use std::time::{Duration, Instant};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BoundClass {
    State(LeafClass),
    CalleeCalled,
    CalleeArg,
    CalleeRet,
    CallerOk,
    CallerRet,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Timing {
    /// Expression is the leaf value during the current cycle.
    Comb,
    /// Expression is the end-of-ONCE (`v`) version sampled at
    /// the edge ending the current cycle; the leaf value
    /// during the next cycle. `init` is the cycle-0 value.
    Registered,
}

#[derive(Clone, Debug)]
pub struct BoundLeaf {
    pub leaf: String,
    pub class: BoundClass,
    pub sort: Sort,
    /// Leaf width in bits (Int leaves take the version
    /// signal's width: occupancy is bounded by construction).
    pub width: u32,
    pub timing: Timing,
    /// SV expression at the DUT boundary (observation port or
    /// port-group expression), already width-adjusted to
    /// `width` (zero-extended / truncated).
    pub expr: String,
    /// Cycle-0 leaf value for registered bindings.
    pub init: u128,
    pub uninit: bool,
}

pub fn sanitize(name: &str) -> String {
    name.chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect()
}

fn width_adjust(expr: &str, from: u32, to: u32) -> String {
    if from == to {
        expr.to_string()
    } else if from < to {
        format!("{{{}'b0, {expr}}}", to - from)
    } else {
        // Mask form: part-select on a compound operand is
        // not accepted by yosys. The masked value equals the
        // truncation; surrounding width bookkeeping stays
        // value-correct (masked high bits are zero).
        let mask = if to >= 128 { u128::MAX } else { (1u128 << to) - 1 };
        format!("({expr} & {from}'h{mask:x})")
    }
}

fn sort_width(sort: Sort) -> Option<u32> {
    match sort {
        Sort::Bool => Some(1),
        Sort::Bv(w) => Some(w),
        Sort::Int => None,
    }
}

/// Bind one property leaf to its SV expression. `signals` and
/// `ports` come from an `expose_versions` emission of the
/// same specialization the encoder ran at.
pub fn bind_leaf(
    enc: &Encoded,
    signals: &[VersionSignal],
    ports: &[PortGroup],
    leaf: &str,
) -> Result<BoundLeaf, String> {
    let ts = &enc.ts;
    let leaf_expr = ts.leaves.get(leaf).ok_or_else(|| {
        format!(
            "property leaf `{leaf}` is not in the census of {} (refused by name)",
            ts.name
        )
    })?;
    let sort = leaf_expr.sort();
    // Boundary-state leaf: version-signal table.
    if let Some(sig) = signals.iter().find(|s| s.leaf == leaf) {
        let v = sig.v.as_ref().ok_or_else(|| {
            format!(
                "leaf `{leaf}` (class {:?}) has no end-of-ONCE version signal (refused by name)",
                sig.class
            )
        })?;
        let obs = v.obs.as_ref().ok_or_else(|| {
            format!(
                "leaf `{leaf}`: emission without expose_versions has no observation port (refused by name)"
            )
        })?;
        let width = sort_width(sort).unwrap_or(v.width);
        let init = ts
            .init
            .iter()
            .find(|(n, _)| n == leaf)
            .map(|(_, e)| e.eval(&BTreeMap::new()))
            .unwrap_or(0);
        return Ok(BoundLeaf {
            leaf: leaf.to_string(),
            class: BoundClass::State(sig.class),
            sort,
            width,
            timing: Timing::Registered,
            expr: width_adjust(obs, v.width, width),
            init,
            uninit: sig.uninit,
        });
    }
    // Callee called / arg / ret leaves.
    if let Some(prefix) = leaf.strip_suffix("_called") {
        if ports
            .iter()
            .any(|g| g.kind == PortKind::Callee && g.prefix == prefix)
        {
            return Ok(BoundLeaf {
                leaf: leaf.to_string(),
                class: BoundClass::CalleeCalled,
                sort,
                width: 1,
                timing: Timing::Comb,
                expr: format!("({prefix}_valid && {prefix}_ready)"),
                init: 0,
                uninit: false,
            });
        }
    }
    if let Some(rest) = leaf.strip_suffix("_arg0") {
        if let Some(g) = ports
            .iter()
            .find(|g| g.kind == PortKind::Callee && g.prefix == rest)
        {
            let width = sort_width(sort).ok_or_else(|| {
                format!("leaf `{leaf}`: Int-sorted argument leaf (refused by name)")
            })?;
            if g.arg_width != width {
                return Err(format!(
                    "leaf `{leaf}`: composite argument (port width {} != leaf width {width}); packed-slice arg binding refused by name",
                    g.arg_width
                ));
            }
            return Ok(BoundLeaf {
                leaf: leaf.to_string(),
                class: BoundClass::CalleeArg,
                sort,
                width,
                timing: Timing::Comb,
                expr: format!("{rest}_arg"),
                init: 0,
                uninit: false,
            });
        }
    }
    if leaf.contains("_arg0.") || leaf.contains("_ret.") {
        return Err(format!(
            "leaf `{leaf}`: composite argument/return leaf; packed-slice binding refused by name"
        ));
    }
    if let Some(prefix) = leaf.strip_suffix("_ret") {
        if let Some(g) = ports
            .iter()
            .find(|g| g.kind == PortKind::Callee && g.prefix == prefix)
        {
            let width = sort_width(sort).ok_or_else(|| {
                format!("leaf `{leaf}`: Int-sorted return leaf (refused by name)")
            })?;
            if g.ret_width != width {
                return Err(format!(
                    "leaf `{leaf}`: composite return (port width {} != leaf width {width}); packed-slice ret binding refused by name",
                    g.ret_width
                ));
            }
            return Ok(BoundLeaf {
                leaf: leaf.to_string(),
                class: BoundClass::CalleeRet,
                sort,
                width,
                timing: Timing::Comb,
                expr: format!("{prefix}_ret"),
                init: 0,
                uninit: false,
            });
        }
    }
    // Caller-environment leaves: `<field>_site<k>_ok`,
    // `<field>[<i>]_site<k>_ok`, and `_ret` forms.
    for (suffix, class) in [("_ok", BoundClass::CallerOk), ("_ret", BoundClass::CallerRet)] {
        if let Some(base) = leaf.strip_suffix(suffix) {
            if let Some((field_part, site_part)) = base.rsplit_once("_site") {
                if let Ok(site) = site_part.parse::<usize>() {
                    let (field, elem) = match field_part.split_once('[') {
                        Some((f, rest)) => {
                            let i: usize = rest
                                .trim_end_matches(']')
                                .parse()
                                .map_err(|_| format!("leaf `{leaf}`: bad caller element"))?;
                            (f.to_string(), Some(i))
                        }
                        None => (field_part.to_string(), None),
                    };
                    let groups: Vec<&PortGroup> = ports
                        .iter()
                        .filter(|g| {
                            g.kind == PortKind::Caller
                                && g.name == field
                                && g.caller_index == elem
                        })
                        .collect();
                    let group = groups
                        .iter()
                        .find(|g| g.site_index == Some(site))
                        .or_else(|| {
                            if groups.len() == 1 && site == 0 {
                                groups.first()
                            } else {
                                None
                            }
                        })
                        .ok_or_else(|| {
                            format!(
                                "leaf `{leaf}`: no caller port group for field `{field}` site {site} (refused by name)"
                            )
                        })?;
                    let width = sort_width(sort).ok_or_else(|| {
                        format!("leaf `{leaf}`: Int-sorted caller leaf (refused by name)")
                    })?;
                    let expr = match class {
                        BoundClass::CallerOk => format!("{}_ready", group.prefix),
                        _ => {
                            if group.ret_width != width {
                                return Err(format!(
                                    "leaf `{leaf}`: composite caller return (port width {} != leaf width {width}); packed-slice binding refused by name",
                                    group.ret_width
                                ));
                            }
                            format!("{}_ret", group.prefix)
                        }
                    };
                    return Ok(BoundLeaf {
                        leaf: leaf.to_string(),
                        class,
                        sort,
                        width,
                        timing: Timing::Comb,
                        expr,
                        init: 0,
                        uninit: false,
                    });
                }
            }
        }
    }
    Err(format!(
        "leaf `{leaf}` of {} has no version signal and no port binding (plain config / blackbox / forwarded shape; refused by name)",
        ts.name
    ))
}

/// Bind every leaf of a property.
pub fn bind_prop(
    enc: &Encoded,
    signals: &[VersionSignal],
    ports: &[PortGroup],
    prop: &Prop,
) -> Result<Vec<BoundLeaf>, String> {
    let mut leaves = std::collections::BTreeSet::new();
    prop.leaves(&mut leaves);
    leaves
        .iter()
        .map(|leaf| bind_leaf(enc, signals, ports, leaf))
        .collect()
}

// ===================== monitor emission =====================

pub struct Monitor {
    pub sv: String,
    pub module: String,
    /// Decision window: attempt t is decided at cycle t+window.
    pub window: u32,
    /// `$past` depth: attempts before cycle `past` are undecided.
    pub past: u32,
    pub bindings: Vec<BoundLeaf>,
}

fn past_depth(prop: &Prop) -> u32 {
    match prop {
        Prop::Leaf { .. } => 0,
        Prop::Past(p) => 1 + past_depth(p),
        Prop::Not(p)
        | Prop::Next(p)
        | Prop::Delay(_, p)
        | Prop::DelayRange(_, _, p)
        | Prop::Eventually(_, p)
        | Prop::Always(p) => past_depth(p),
        Prop::And(v) | Prop::Or(v) => v.iter().map(past_depth).max().unwrap_or(0),
        Prop::Until(a, b, _) | Prop::Overlap(a, b) | Prop::NonOverlap(a, b)
        | Prop::DisableIf(a, b) => past_depth(a).max(past_depth(b)),
    }
}

/// Decision window of a property as a monitor: `always(p)`
/// decides attempt t by p's window (bad iff p fails at
/// attempt t; the concrete evaluator's `Always` verdict at
/// an attempt is trace-global, so differential comparison
/// unwraps one `Always` layer).
fn monitor_window(prop: &Prop) -> Result<u32, String> {
    match prop {
        Prop::Always(p) => monitor_window(p),
        _ => prop
            .window()
            .ok_or_else(|| "unbounded property window (refused by name)".to_string()),
    }
}

fn logic_decl(w: u32) -> String {
    if w <= 1 {
        "logic".to_string()
    } else {
        format!("logic [{}:0]", w - 1)
    }
}

fn lit(v: u128, w: u32) -> String {
    if w == 0 {
        return "1'b0".to_string();
    }
    let mask = if w >= 128 { u128::MAX } else { (1u128 << w) - 1 };
    format!("{w}'h{:x}", v & mask)
}

/// Emit a plain-RTL monitor module for one named property.
/// Leaf inputs are `in_<leaf>`; the instantiating wrapper
/// connects each to the bound DUT expression.
pub fn emit_monitor(
    module: &str,
    named: &NamedProp,
    bindings: &[BoundLeaf],
) -> Result<Monitor, String> {
    let prop = &named.prop;
    let window = monitor_window(prop)?;
    let past = past_depth(prop);
    let hist = window + past;
    let by_leaf: BTreeMap<&str, &BoundLeaf> =
        bindings.iter().map(|b| (b.leaf.as_str(), b)).collect();
    let mut leaves = std::collections::BTreeSet::new();
    prop.leaves(&mut leaves);
    for leaf in &leaves {
        if !by_leaf.contains_key(leaf.as_str()) {
            return Err(format!(
                "monitor {module}: leaf `{leaf}` has no binding (refused by name)"
            ));
        }
    }
    // Leaf value expression at attempt-relative offset `d`
    // (d in [-past, window]); current cycle is offset=window.
    let leaf_at = |leaf: &str, d: i64| -> String {
        let b = by_leaf[leaf];
        let name = sanitize(leaf);
        let cur = format!("leaf_{name}");
        let _ = b;
        if d == window as i64 {
            cur
        } else {
            format!("hist_{name}_{}", window as i64 - d)
        }
    };
    fn prop_expr(
        prop: &Prop,
        d: i64,
        by_leaf: &BTreeMap<&str, &BoundLeaf>,
        leaf_at: &dyn Fn(&str, i64) -> String,
    ) -> Result<String, String> {
        Ok(match prop {
            Prop::Leaf { name, op, value } => {
                let b = by_leaf[name.as_str()];
                let v = leaf_at(name, d);
                // Unsigned comparison, mirroring the SMT monitor
                // compiler (the concrete evaluator casts to
                // i128; they agree below 2^127).
                if *value < 0 {
                    match *op {
                        "==" | "<" | "<=" => "1'b0".to_string(),
                        "!=" | ">" | ">=" => "1'b1".to_string(),
                        _ => return Err(format!("leaf op {op}")),
                    }
                } else if b.width < 128 && (*value as u128) >= (1u128 << b.width) {
                    match *op {
                        "==" | ">" | ">=" => "1'b0".to_string(),
                        "!=" | "<" | "<=" => "1'b1".to_string(),
                        _ => return Err(format!("leaf op {op}")),
                    }
                } else {
                    format!("({v} {op} {})", lit(*value as u128, b.width))
                }
            }
            Prop::Not(p) => format!("(!{})", prop_expr(p, d, by_leaf, leaf_at)?),
            Prop::And(v) => {
                if v.is_empty() {
                    "1'b1".to_string()
                } else {
                    let parts: Result<Vec<_>, _> =
                        v.iter().map(|p| prop_expr(p, d, by_leaf, leaf_at)).collect();
                    format!("({})", parts?.join(" && "))
                }
            }
            Prop::Or(v) => {
                if v.is_empty() {
                    "1'b0".to_string()
                } else {
                    let parts: Result<Vec<_>, _> =
                        v.iter().map(|p| prop_expr(p, d, by_leaf, leaf_at)).collect();
                    format!("({})", parts?.join(" || "))
                }
            }
            Prop::Next(p) => prop_expr(p, d + 1, by_leaf, leaf_at)?,
            Prop::Delay(n, p) => prop_expr(p, d + *n as i64, by_leaf, leaf_at)?,
            Prop::DelayRange(m, n, p) => {
                let parts: Result<Vec<_>, _> = (*m..=*n)
                    .map(|k| prop_expr(p, d + k as i64, by_leaf, leaf_at))
                    .collect();
                format!("({})", parts?.join(" || "))
            }
            Prop::Eventually(n, p) => {
                let parts: Result<Vec<_>, _> = (0..=*n)
                    .map(|k| prop_expr(p, d + k as i64, by_leaf, leaf_at))
                    .collect();
                format!("({})", parts?.join(" || "))
            }
            Prop::Until(a, b, n) => {
                // Exists k<=n: b at d+k and a on [d, d+k).
                // Mirrors Prop::eval exactly.
                let mut terms = Vec::new();
                for k in 0..=*n {
                    let mut conj = vec![prop_expr(b, d + k as i64, by_leaf, leaf_at)?];
                    for j in 0..k {
                        conj.push(prop_expr(a, d + j as i64, by_leaf, leaf_at)?);
                    }
                    terms.push(format!("({})", conj.join(" && ")));
                }
                format!("({})", terms.join(" || "))
            }
            Prop::Overlap(a, b) => format!(
                "(!{} || {})",
                prop_expr(a, d, by_leaf, leaf_at)?,
                prop_expr(b, d, by_leaf, leaf_at)?
            ),
            Prop::NonOverlap(a, b) => format!(
                "(!{} || {})",
                prop_expr(a, d, by_leaf, leaf_at)?,
                prop_expr(b, d + 1, by_leaf, leaf_at)?
            ),
            Prop::DisableIf(c, p) => format!(
                "({} || {})",
                prop_expr(c, d, by_leaf, leaf_at)?,
                prop_expr(p, d, by_leaf, leaf_at)?
            ),
            Prop::Past(p) => prop_expr(p, d - 1, by_leaf, leaf_at)?,
            Prop::Always(p) => prop_expr(p, d, by_leaf, leaf_at)?,
        })
    }
    let holds = prop_expr(prop, 0, &by_leaf, &leaf_at)?;
    let kind_name = match named.kind {
        PropKind::Assert => "assert",
        PropKind::Assume => "assume",
        PropKind::Cover => "cover",
    };
    let mut sv = String::new();
    sv.push_str(&format!(
        "// ratchet-formal monitor (C3): {kind_name} property{}. Plain RTL;\n\
         // attempt t is decided at cycle t+{window}; bad/hit are combinational\n\
         // during the deciding cycle. Statements under RATCHET_FORMAL_ASSERT.\n",
        named
            .name
            .as_ref()
            .map(|n| format!(" `{n}`"))
            .unwrap_or_default()
    ));
    sv.push_str("`timescale 1ns/1ps\n`default_nettype none\n\n");
    sv.push_str(&format!("module {module} (\n    input logic clk,\n    input logic rst"));
    for leaf in &leaves {
        let b = by_leaf[leaf.as_str()];
        sv.push_str(&format!(
            ",\n    input {} in_{}",
            logic_decl(b.width),
            sanitize(leaf)
        ));
    }
    sv.push_str(
        ",\n    output logic bad,\n    output logic hit,\n    output logic attempt_valid\n);\n",
    );
    // Leaf current values + history registers.
    for leaf in &leaves {
        let b = by_leaf[leaf.as_str()];
        let name = sanitize(leaf);
        match b.timing {
            Timing::Comb => {
                sv.push_str(&format!(
                    "    {} leaf_{name};\n    assign leaf_{name} = in_{name};\n",
                    logic_decl(b.width)
                ));
            }
            Timing::Registered => {
                sv.push_str(&format!(
                    "    {} leaf_{name};\n",
                    logic_decl(b.width)
                ));
            }
        }
        for k in 1..=hist {
            sv.push_str(&format!(
                "    {} hist_{name}_{k};\n",
                logic_decl(b.width)
            ));
        }
    }
    sv.push_str("    logic [31:0] cycle_count;\n");
    sv.push_str("    always_ff @(posedge clk or posedge rst) begin\n        if (rst) begin\n");
    sv.push_str("            cycle_count <= 32'd0;\n");
    for leaf in &leaves {
        let b = by_leaf[leaf.as_str()];
        let name = sanitize(leaf);
        if b.timing == Timing::Registered {
            sv.push_str(&format!(
                "            leaf_{name} <= {}; // encoder init\n",
                lit(b.init, b.width)
            ));
        }
        for k in 1..=hist {
            sv.push_str(&format!("            hist_{name}_{k} <= '0;\n"));
        }
    }
    sv.push_str("        end else begin\n");
    sv.push_str("            cycle_count <= cycle_count + 32'd1;\n");
    for leaf in &leaves {
        let b = by_leaf[leaf.as_str()];
        let name = sanitize(leaf);
        if b.timing == Timing::Registered {
            sv.push_str(&format!("            leaf_{name} <= in_{name};\n"));
        }
        if hist >= 1 {
            sv.push_str(&format!("            hist_{name}_1 <= leaf_{name};\n"));
            for k in 2..=hist {
                sv.push_str(&format!(
                    "            hist_{name}_{k} <= hist_{name}_{};\n",
                    k - 1
                ));
            }
        }
    }
    sv.push_str("        end\n    end\n");
    sv.push_str(&format!(
        "    assign attempt_valid = (cycle_count >= 32'd{hist});\n"
    ));
    sv.push_str(&format!("    wire holds = {holds};\n"));
    sv.push_str("    assign bad = attempt_valid && !holds;\n");
    sv.push_str("    assign hit = attempt_valid && holds;\n");
    sv.push_str("`ifdef RATCHET_FORMAL_ASSERT\n");
    match named.kind {
        PropKind::Assert => {
            sv.push_str("    always_ff @(posedge clk) begin\n        if (!rst) assert (!bad);\n    end\n")
        }
        PropKind::Assume => {
            sv.push_str("    always_ff @(posedge clk) begin\n        if (!rst) assume (!bad);\n    end\n")
        }
        PropKind::Cover => {
            sv.push_str("    always_ff @(posedge clk) begin\n        if (!rst) cover (hit);\n    end\n")
        }
    }
    sv.push_str("`endif\nendmodule\n`default_nettype wire\n");
    Ok(Monitor {
        sv,
        module: module.to_string(),
        window,
        past,
        bindings: bindings.to_vec(),
    })
}

// ===================== Expr -> SV =====================

/// Translate a formal `Expr` to an SV expression. `vars`
/// resolves a variable name+sort to (expression, width).
/// Int-sorted subexpressions take the width of their context
/// (occupancy values are bounded; the caller supplies the
/// expected width for a top-level Int expression). Returns
/// (expression, width); Bool is width 1.
pub fn expr_to_sv(
    e: &Expr,
    vars: &dyn Fn(&str, Sort) -> Result<(String, u32), String>,
    expect: Option<u32>,
) -> Result<(String, u32), String> {
    match e {
        Expr::Bool(b) => Ok((if *b { "1'b1" } else { "1'b0" }.into(), 1)),
        Expr::Bv(v, 0) => {
            // Int literal (two's complement in u128).
            let w = expect.unwrap_or(32);
            Ok((lit(*v, w), w))
        }
        Expr::Bv(v, w) => Ok((lit(*v, *w), *w)),
        Expr::Var(name, sort) => vars(name, *sort),
        Expr::Not(a) => {
            let (s, _) = expr_to_sv(a, vars, Some(1))?;
            Ok((format!("(!{s})"), 1))
        }
        Expr::And(v) => {
            if v.is_empty() {
                return Ok(("1'b1".into(), 1));
            }
            let parts: Result<Vec<_>, _> =
                v.iter().map(|x| expr_to_sv(x, vars, Some(1))).collect();
            Ok((
                format!(
                    "({})",
                    parts?
                        .into_iter()
                        .map(|(s, _)| s)
                        .collect::<Vec<_>>()
                        .join(" && ")
                ),
                1,
            ))
        }
        Expr::Or(v) => {
            if v.is_empty() {
                return Ok(("1'b0".into(), 1));
            }
            let parts: Result<Vec<_>, _> =
                v.iter().map(|x| expr_to_sv(x, vars, Some(1))).collect();
            Ok((
                format!(
                    "({})",
                    parts?
                        .into_iter()
                        .map(|(s, _)| s)
                        .collect::<Vec<_>>()
                        .join(" || ")
                ),
                1,
            ))
        }
        Expr::Implies(a, b) => {
            let (sa, _) = expr_to_sv(a, vars, Some(1))?;
            let (sb, _) = expr_to_sv(b, vars, Some(1))?;
            Ok((format!("(!{sa} || {sb})"), 1))
        }
        Expr::Eq(a, b) => {
            let w = expect_width_of(a, vars).max(expect_width_of(b, vars));
            let (sa, wa) = expr_to_sv(a, vars, w)?;
            let (sb, wb) = expr_to_sv(b, vars, w)?;
            let w = wa.max(wb);
            Ok((
                format!(
                    "({} == {})",
                    width_adjust(&sa, wa, w),
                    width_adjust(&sb, wb, w)
                ),
                1,
            ))
        }
        Expr::Ite(c, a, b) => {
            let (sc, _) = expr_to_sv(c, vars, Some(1))?;
            let w = expect
                .or_else(|| expect_width_of(a, vars))
                .or_else(|| expect_width_of(b, vars));
            let (sa, wa) = expr_to_sv(a, vars, w)?;
            let (sb, wb) = expr_to_sv(b, vars, w)?;
            let w = wa.max(wb);
            Ok((
                format!(
                    "({sc} ? {} : {})",
                    width_adjust(&sa, wa, w),
                    width_adjust(&sb, wb, w)
                ),
                w,
            ))
        }
        Expr::BvBin(op, a, b) => {
            let w = expect
                .or_else(|| expect_width_of(a, vars))
                .or_else(|| expect_width_of(b, vars))
                .unwrap_or(32);
            let (sa, wa) = expr_to_sv(a, vars, Some(w))?;
            let (sb, wb) = expr_to_sv(b, vars, Some(w))?;
            let sa = width_adjust(&sa, wa, w);
            let sb = width_adjust(&sb, wb, w);
            let s = match *op {
                "bvadd" | "+" => format!("({sa} + {sb})"),
                "bvsub" | "-" => format!("({sa} - {sb})"),
                "bvmul" | "*" => format!("({sa} * {sb})"),
                // SMT-LIB div/rem by zero are total (all-ones /
                // dividend); SV / and % by zero are x. Guard to
                // the SMT semantics so the reference matches the
                // encoding exactly, fault obligations aside.
                "bvudiv" => format!("({sb} == {w}'b0 ? {} : ({sa} / {sb}))", lit(u128::MAX, w)),
                "bvurem" => format!("({sb} == {w}'b0 ? {sa} : ({sa} % {sb}))"),
                "bvsdiv" => format!(
                    "({sb} == {w}'b0 ? ($signed({sa}) < 0 ? {w}'h1 : {}) : ($signed({sa}) / $signed({sb})))",
                    lit(u128::MAX, w)
                ),
                "bvsrem" => {
                    format!("({sb} == {w}'b0 ? {sa} : ($signed({sa}) % $signed({sb})))")
                }
                "bvand" => format!("({sa} & {sb})"),
                "bvor" => format!("({sa} | {sb})"),
                "bvxor" => format!("({sa} ^ {sb})"),
                "bvshl" => format!("({sa} << {sb})"),
                "bvlshr" => format!("({sa} >> {sb})"),
                "bvashr" => format!("($signed({sa}) >>> {sb})"),
                other => return Err(format!("Expr op `{other}` has no SV form (refused by name)")),
            };
            Ok((s, w))
        }
        Expr::BvCmp(op, a, b) => {
            let w = expect_width_of(a, vars)
                .max(expect_width_of(b, vars))
                .unwrap_or(32);
            let (sa, wa) = expr_to_sv(a, vars, Some(w))?;
            let (sb, wb) = expr_to_sv(b, vars, Some(w))?;
            let sa = width_adjust(&sa, wa, w);
            let sb = width_adjust(&sb, wb, w);
            let s = match *op {
                "bvult" | "<" => format!("({sa} < {sb})"),
                "bvule" | "<=" => format!("({sa} <= {sb})"),
                "bvugt" | ">" => format!("({sa} > {sb})"),
                "bvuge" | ">=" => format!("({sa} >= {sb})"),
                "bvslt" => format!("($signed({sa}) < $signed({sb}))"),
                "bvsle" => format!("($signed({sa}) <= $signed({sb}))"),
                "bvsgt" => format!("($signed({sa}) > $signed({sb}))"),
                "bvsge" => format!("($signed({sa}) >= $signed({sb}))"),
                other => return Err(format!("Expr cmp `{other}` has no SV form (refused by name)")),
            };
            Ok((s, 1))
        }
        Expr::BvNot(a) => {
            let (s, w) = expr_to_sv(a, vars, expect)?;
            Ok((format!("(~{s})"), w))
        }
        Expr::BvNeg(a) => {
            let (s, w) = expr_to_sv(a, vars, expect)?;
            Ok((format!("(-{s})"), w))
        }
        Expr::ZExt(a, w) => {
            let (s, wa) = expr_to_sv(a, vars, None)?;
            Ok((width_adjust(&s, wa, *w), *w))
        }
        Expr::SExt(a, w) => {
            let (s, wa) = expr_to_sv(a, vars, None)?;
            if wa >= *w {
                Ok((width_adjust(&s, wa, *w), *w))
            } else {
                // s may be a slice; replication needs a simple
                // name for the sign bit. Materialize via a
                // concatenation select on a parenthesized form
                // is illegal, so use $signed resize through a
                // sized cast expression yosys/iverilog accept:
                // {{rep{s[hi]}}, s} requires s simple.
                if s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
                    Ok((
                        format!("{{{{{} {{{s}[{}]}}}}, {s}}}", w - wa, wa - 1),
                        *w,
                    ))
                } else {
                    Err(format!(
                        "sign-extend of non-simple expression `{s}` (refused by name; materialize first)"
                    ))
                }
            }
        }
        Expr::Extract(a, hi, lo) => {
            let (s, wa) = expr_to_sv(a, vars, None)?;
            if s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
                Ok((slice_expr_pub(&s, *hi, *lo, wa), hi - lo + 1))
            } else {
                // Shift-and-truncate form for compound operands.
                let w = hi - lo + 1;
                Ok((
                    width_adjust(&format!("({s} >> {})", lit(*lo as u128, 32)), wa, w),
                    w,
                ))
            }
        }
        Expr::Concat(a, b) => {
            let (sa, wa) = expr_to_sv(a, vars, None)?;
            let (sb, wb) = expr_to_sv(b, vars, None)?;
            Ok((format!("{{{sa}, {sb}}}"), wa + wb))
        }
    }
}

fn slice_expr_pub(signal: &str, hi: u32, lo: u32, total: u32) -> String {
    if lo == 0 && hi + 1 == total {
        signal.to_string()
    } else if hi == lo {
        format!("{signal}[{hi}]")
    } else {
        format!("{signal}[{hi}:{lo}]")
    }
}

fn expect_width_of(
    e: &Expr,
    vars: &dyn Fn(&str, Sort) -> Result<(String, u32), String>,
) -> Option<u32> {
    match e.sort() {
        Sort::Bool => Some(1),
        Sort::Bv(w) => Some(w),
        Sort::Int => match e {
            Expr::Var(name, sort) => vars(name, *sort).ok().map(|(_, w)| w),
            Expr::Ite(_, a, b) => expect_width_of(a, vars).or_else(|| expect_width_of(b, vars)),
            Expr::BvBin(_, a, b) => {
                expect_width_of(a, vars).or_else(|| expect_width_of(b, vars))
            }
            _ => None,
        },
    }
}

// ===================== tool runner =====================

/// Tool discovery mirroring the ratchet-sv discipline:
/// explicit env path, then PATH; absence is an explicit
/// skip-with-lines, or a failure under
/// `RATCHET_FORMAL_REQUIRE_TOOLS=1`.
pub fn find_tool(env_var: &str, prog: &str) -> Option<PathBuf> {
    if let Ok(p) = std::env::var(env_var) {
        let p = PathBuf::from(p);
        if p.exists() {
            return Some(p);
        }
    }
    if let Ok(path) = std::env::var("PATH") {
        for dir in path.split(':') {
            let p = PathBuf::from(dir).join(prog);
            if p.exists() {
                return Some(p);
            }
        }
    }
    None
}

pub fn require_tools() -> bool {
    std::env::var("RATCHET_FORMAL_REQUIRE_TOOLS")
        .map(|v| v == "1")
        .unwrap_or(false)
}

/// Returns false (with a SKIP line) when the tool is absent
/// and not required; panics when required and absent.
pub fn tool_gate(test: &str, env_var: &str, prog: &str) -> Option<PathBuf> {
    match find_tool(env_var, prog) {
        Some(p) => Some(p),
        None => {
            if require_tools() {
                panic!(
                    "{test}: {prog} not found (set {env_var} or PATH) and RATCHET_FORMAL_REQUIRE_TOOLS=1"
                );
            }
            println!(
                "SKIP: {test}: {prog} not found (set {env_var} or PATH); check not run"
            );
            None
        }
    }
}

pub struct ToolRun {
    pub success: bool,
    pub stdout: String,
    pub stderr: String,
    pub elapsed: Duration,
    pub timed_out: bool,
}

/// Run a tool with a timeout; a timeout is `timed_out`
/// (Unknown), never a pass.
pub fn run_tool(
    program: &PathBuf,
    args: &[&str],
    cwd: &std::path::Path,
    timeout: Duration,
) -> ToolRun {
    run_tool_env(program, args, cwd, timeout, &[])
}

pub fn run_tool_env(
    program: &PathBuf,
    args: &[&str],
    cwd: &std::path::Path,
    timeout: Duration,
    env: &[(&str, String)],
) -> ToolRun {
    let start = Instant::now();
    let mut cmd = Command::new(program);
    cmd.args(args).current_dir(cwd);
    for (k, v) in env {
        cmd.env(k, v);
    }
    let mut child = match cmd
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
    {
        Ok(c) => c,
        Err(e) => {
            return ToolRun {
                success: false,
                stdout: String::new(),
                stderr: format!("spawn {}: {e}", program.display()),
                elapsed: start.elapsed(),
                timed_out: false,
            }
        }
    };
    loop {
        match child.try_wait() {
            Ok(Some(_)) => break,
            Ok(None) => {
                if start.elapsed() > timeout {
                    let _ = child.kill();
                    let out = child.wait_with_output().ok();
                    return ToolRun {
                        success: false,
                        stdout: out
                            .as_ref()
                            .map(|o| String::from_utf8_lossy(&o.stdout).into_owned())
                            .unwrap_or_default(),
                        stderr: out
                            .as_ref()
                            .map(|o| String::from_utf8_lossy(&o.stderr).into_owned())
                            .unwrap_or_default(),
                        elapsed: start.elapsed(),
                        timed_out: true,
                    };
                }
                std::thread::sleep(Duration::from_millis(20));
            }
            Err(e) => {
                return ToolRun {
                    success: false,
                    stdout: String::new(),
                    stderr: format!("wait: {e}"),
                    elapsed: start.elapsed(),
                    timed_out: false,
                };
            }
        }
    }
    match child.wait_with_output() {
        Ok(out) => ToolRun {
            success: out.status.success(),
            stdout: String::from_utf8_lossy(&out.stdout).into_owned(),
            stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
            elapsed: start.elapsed(),
            timed_out: false,
        },
        Err(e) => ToolRun {
            success: false,
            stdout: String::new(),
            stderr: format!("output: {e}"),
            elapsed: start.elapsed(),
            timed_out: false,
        },
    }
}

// ===================== corpus specialization =====================

/// Translate an encoder specialization to the SV emitter's
/// specialization at the same parameters, so the formal
/// encoding and the emitted module describe the same
/// instance. Bool const generics become 0/1 consts;
/// `Bits::<W>::ZERO` config values become SV literals.
/// Other config values pass through as Rust expression text
/// (the emitter's config-literal form); a value it cannot
/// lower is its named error, never a silent substitution.
pub fn emit_config_for(cfg: &crate::encode::EncodeConfig) -> ratchet_sv::EmitConfig {
    let mut out = ratchet_sv::EmitConfig::new(&cfg.component);
    for (k, v) in &cfg.type_params {
        out = out.type_param(k, v);
    }
    for (k, v) in &cfg.const_params {
        out = out.const_param(k, *v);
    }
    for (k, v) in &cfg.bool_params {
        out = out.const_param(k, *v as i64);
    }
    for (k, v) in &cfg.field_lens {
        out = out.field_len(k, *v);
    }
    for (k, v) in &cfg.config_values {
        let value = if let Some(rest) = v.strip_prefix("Bits::<") {
            match rest.strip_suffix(">::ZERO") {
                Some(w) => format!("{w}'h0"),
                None => v.clone(),
            }
        } else {
            v.clone()
        };
        out = out.config_value(k, &value);
    }
    for (k, v) in &cfg.method_sites {
        out = out.method_sites(k, *v);
    }
    for (a, b) in &cfg.order_before {
        out = out.order_before(a, b);
    }
    out
}
