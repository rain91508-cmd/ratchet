//! Register-mapped two-design equivalence (SV<->SV miter).
//!
//! C3 (`refine`) proves generated SV against the formal
//! reference encoding of the *same* Ratchet source. This
//! module proves two independent SV designs against each
//! other -- the ported design against its original -- at
//! internal-register granularity, not just IO ports.
//!
//! The correspondence is data: a map pairing register
//! expressions on each side (whole registers, bit slices,
//! or constants), each pair keyed by an origin name (the
//! translator annotation key; renaming/flattening on either
//! side does not break the map as long as the expressions
//! are updated), with an optional condition expression
//! under which equality is required (slot payload only
//! while valid, Poison payload only while init -- the C3
//! conditional-correspondence pattern).
//!
//! Proof shape is simultaneous induction, the C3 sliced
//! decomposition generalized: assume every mapped pair
//! equal at the induction start (`$initstate`, prove mode)
//! and every non-asserted pair at every past cycle (the
//! hypothesis; asserted pairs are never assumed in the
//! same cycle, so no slice is trivial), plus aligned
//! reset and equal inputs (shared miter inputs drive both
//! designs through the connection map); assert one pair
//! (a slice) at every following cycle. The BMC base leg
//! carries no pair assumptions: each slice base is
//! established from reset alone.
//! Each register slice therefore sees one next-state cone
//! pair, assuming its input cone already mapped and
//! equivalent. The conjunction of slices covering every
//! pair plus the `io` output slice, each with a BMC base
//! from reset, is the equivalence theorem;
//! `check_slice_coverage` is the coverage gate (every pair
//! asserted in some slice -- an assumed pair asserted
//! nowhere is an unproven hypothesis).
//!
//! Soundness rests on map completeness, so both netlists
//! are censused: every register (statement-start
//! nonblocking-assignment target in the module, width from
//! its `logic`/`reg` declaration) must be covered bit for
//! bit by mapped slices or ledgered as an exclusion with
//! a reason (dead unselected state, debug counters).
//! Unmapped state, uncovered bits, overlapping slices,
//! width mismatches, and reason-less exclusions refuse by
//! name -- never silent. Census boundary: nonblocking
//! targets not at statement start, unpacked arrays, and
//! memories are not recognized; a design using them for
//! state must spell the register so the census sees it or
//! the map refuses as unmapped/unknown.
//!
//! Boundaries: cycle-level equivalence under aligned
//! edge reset and equal inputs; mid-cycle/async behavior,
//! multi-clock, retiming phase offsets, and encoding
//! relations (one-hot vs binary) are outside this spike
//! (priced separately in the register-equivalence pricing
//! note). Discharge is sby prove (k-induction) + BMC base
//! per slice via `refine::sby_config`, pair-required any
//! two independent engines, mutant FAIL control per
//! design pair.

use crate::refine::Miter;
use crate::sv::sanitize;
use std::collections::BTreeMap;

/// One side of the equivalence: an SV module and its
/// clock/reset port spelling.
#[derive(Clone, Debug)]
pub struct RegEquivSide {
    pub module: String,
    pub sv: String,
    pub clock_port: String,
    pub reset_port: String,
    pub reset_active_low: bool,
}

/// One mapped register pair. `a_expr`/`b_expr` are
/// expressions in each instance scope: a register name,
/// a bit slice `name[hi:lo]` / `name[i]`, or a sized
/// constant. `cond` is a miter-scope expression over
/// observation wires `obs_a_<reg>`/`obs_b_<reg>` and map
/// wires; equality is required only while it holds.
#[derive(Clone, Debug)]
pub struct RegPair {
    pub origin: String,
    pub a_expr: String,
    pub b_expr: String,
    pub width: u32,
    pub cond: Option<String>,
}

impl RegPair {
    pub fn new(origin: &str, a_expr: &str, b_expr: &str, width: u32) -> Self {
        RegPair {
            origin: origin.into(),
            a_expr: a_expr.into(),
            b_expr: b_expr.into(),
            width,
            cond: None,
        }
    }
    pub fn cond(mut self, cond: &str) -> Self {
        self.cond = Some(cond.into());
        self
    }
}

/// One mapped output pair, asserted in the `io` slice
/// while not in reset. Expressions are miter-scope: wires
/// declared in `RegEquivMap::wires` and connected to the
/// design outputs through the connection map, observation
/// wires `obs_a_<reg>`/`obs_b_<reg>`, or constants.
/// Hierarchical references are not used anywhere in the
/// emitted miter: the yosys AST frontend implicitly
/// declares them as undef wires (measured 2026-12-28), so
/// registers are observed through observation ports
/// injected into the miter copies of both designs.
#[derive(Clone, Debug)]
pub struct IoPair {
    pub origin: String,
    pub a_expr: String,
    pub b_expr: String,
    pub width: u32,
}

/// The correspondence map. `inputs` are shared miter
/// inputs; `a_conns`/`b_conns` connect design ports to
/// expressions over them (packed arguments, tied valids).
/// Clock/reset connections are generated from the sides.
#[derive(Clone, Debug, Default)]
pub struct RegEquivMap {
    pub inputs: Vec<(String, u32)>,
    /// Miter-scope wires (output connection targets).
    pub wires: Vec<(String, u32)>,
    pub a_conns: Vec<(String, String)>,
    pub b_conns: Vec<(String, String)>,
    pub registers: Vec<RegPair>,
    pub outputs: Vec<IoPair>,
    /// Ledgered unmapped registers: (name, reason).
    pub exclude_a: Vec<(String, String)>,
    pub exclude_b: Vec<(String, String)>,
}

fn strip_comments(sv: &str) -> String {
    let mut out = String::with_capacity(sv.len());
    let bytes = sv.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
        } else if bytes[i] == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
            i += 2;
            while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                if bytes[i] == b'\n' {
                    out.push('\n');
                }
                i += 1;
            }
            i = (i + 2).min(bytes.len());
        } else {
            out.push(bytes[i] as char);
            i += 1;
        }
    }
    out
}

fn is_ident(s: &str) -> bool {
    !s.is_empty()
        && s.chars().next().is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
        && s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// Census the registers of one module: statement-start
/// nonblocking-assignment targets with declared widths.
/// Returns name -> width, sorted.
pub fn census_registers(sv: &str, module: &str) -> Result<BTreeMap<String, u32>, String> {
    let text = strip_comments(sv);
    let mut body: Option<&str> = None;
    for (idx, _) in text.match_indices("module") {
        let rest = text[idx + 6..].trim_start();
        if rest.starts_with(module)
            && rest[module.len()..]
                .chars()
                .next()
                .is_some_and(|c| !(c.is_ascii_alphanumeric() || c == '_'))
        {
            let end = text[idx..]
                .find("endmodule")
                .ok_or_else(|| format!("reg_equiv census: module {module} has no endmodule"))?;
            body = Some(&text[idx..idx + end]);
            break;
        }
    }
    let body = body
        .ok_or_else(|| format!("reg_equiv census: module {module} not found (refused by name)"))?;

    // Declarations: `logic|reg [signed] [hi:lo] name, ...;`
    let mut decls: BTreeMap<String, u32> = BTreeMap::new();
    for stmt in body.split(';') {
        let toks: Vec<&str> = stmt.split_whitespace().collect();
        if toks.first().is_some_and(|t| *t == "logic" || *t == "reg") {
            let mut i = 1;
            if toks.get(i).is_some_and(|t| *t == "signed" || *t == "unsigned") {
                i += 1;
            }
            let mut width = 1u32;
            let joined = toks[i..].join(" ");
            let mut rest = joined.as_str();
            if let Some(r) = rest.strip_prefix('[') {
                let close = r
                    .find(']')
                    .ok_or_else(|| "reg_equiv census: unterminated packed dimension".to_string())?;
                let dim = &r[..close];
                let (hi, lo) = dim
                    .split_once(':')
                    .ok_or_else(|| format!("reg_equiv census: bad packed dimension [{dim}]"))?;
                let hi: i64 = hi.trim().parse().map_err(|_| {
                    format!("reg_equiv census: non-constant packed dimension [{dim}] (refused by name)")
                })?;
                let lo: i64 = lo.trim().parse().map_err(|_| {
                    format!("reg_equiv census: non-constant packed dimension [{dim}] (refused by name)")
                })?;
                width = (hi - lo).unsigned_abs() as u32 + 1;
                rest = r[close + 1..].trim_start();
            }
            for name in rest.split(',') {
                let name = name.trim();
                let name = name.split('=').next().unwrap_or(name).trim();
                if name.contains('[') {
                    return Err(format!(
                        "reg_equiv census: unpacked array declaration `{name}` in {module} (refused by name; memories are outside the spike)"
                    ));
                }
                if is_ident(name) {
                    decls.insert(name.to_string(), width);
                }
            }
        }
    }

    // Nonblocking targets at statement start (line start,
    // optionally after begin/else/end keywords on the line).
    let mut regs: BTreeMap<String, u32> = BTreeMap::new();
    for line in body.lines() {
        let mut s = line.trim();
        loop {
            let mut stripped = false;
            for kw in ["begin", "else", "end"] {
                if let Some(r) = s.strip_prefix(kw) {
                    if r.chars().next().is_some_and(|c| c.is_whitespace()) {
                        s = r.trim_start();
                        stripped = true;
                    }
                }
            }
            if !stripped {
                break;
            }
        }
        let ident_end = s
            .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
            .unwrap_or(s.len());
        if ident_end == 0 {
            continue;
        }
        let name = &s[..ident_end];
        let mut rest = s[ident_end..].trim_start();
        if let Some(r) = rest.strip_prefix('[') {
            if let Some(close) = r.find(']') {
                rest = r[close + 1..].trim_start();
            }
        }
        if rest.starts_with("<=") && !rest.starts_with("<==") {
            if let Some(w) = decls.get(name) {
                regs.insert(name.to_string(), *w);
            }
        }
    }
    Ok(regs)
}

/// Parse a map expression: sized constant, register name,
/// or bit slice. Returns (base register, lo, hi) or None
/// for a constant; validates width.
fn parse_expr(
    expr: &str,
    width: u32,
    census: &BTreeMap<String, u32>,
    side: &str,
    origin: &str,
) -> Result<Option<(String, u32, u32)>, String> {
    let e = expr.trim();
    if let Some((n, rest)) = e.split_once('\'') {
        if let Ok(n) = n.trim().parse::<u32>() {
            if rest.starts_with(['b', 'h', 'd', 'o', 'B', 'H', 'D', 'O']) {
                if n != width {
                    return Err(format!(
                        "reg_equiv map `{origin}`: {side} constant `{e}` is {n} bits, pair width {width} (refused by name)"
                    ));
                }
                return Ok(None);
            }
        }
    }
    let (name, slice) = match e.split_once('[') {
        Some((n, r)) => {
            let r = r.strip_suffix(']').ok_or_else(|| {
                format!("reg_equiv map `{origin}`: {side} expression `{e}` malformed slice")
            })?;
            (n.trim(), Some(r.trim()))
        }
        None => (e, None),
    };
    if !is_ident(name) {
        return Err(format!(
            "reg_equiv map `{origin}`: {side} expression `{e}` is not a register, slice, or sized constant (refused by name)"
        ));
    }
    let decl_w = census.get(name).ok_or_else(|| {
        format!(
            "reg_equiv map `{origin}`: {side} register `{name}` not in census (refused by name; census sees statement-start nonblocking targets)"
        )
    })?;
    let (lo, hi) = match slice {
        None => (0, decl_w - 1),
        Some(s) => match s.split_once(':') {
            Some((h, l)) => {
                let hi: u32 = h.trim().parse().map_err(|_| {
                    format!("reg_equiv map `{origin}`: {side} slice `{e}` non-constant bound")
                })?;
                let lo: u32 = l.trim().parse().map_err(|_| {
                    format!("reg_equiv map `{origin}`: {side} slice `{e}` non-constant bound")
                })?;
                (lo, hi)
            }
            None => {
                let i: u32 = s.parse().map_err(|_| {
                    format!("reg_equiv map `{origin}`: {side} slice `{e}` non-constant index")
                })?;
                (i, i)
            }
        },
    };
    if hi >= *decl_w || lo > hi {
        return Err(format!(
            "reg_equiv map `{origin}`: {side} slice `{e}` outside declared width {decl_w} (refused by name)"
        ));
    }
    if hi - lo + 1 != width {
        return Err(format!(
            "reg_equiv map `{origin}`: {side} expression `{e}` is {} bits, pair width {width} (refused by name)",
            hi - lo + 1
        ));
    }
    Ok(Some((name.to_string(), lo, hi)))
}

fn check_side(
    side: &str,
    census: &BTreeMap<String, u32>,
    covered: &BTreeMap<String, Vec<(u32, u32, String)>>,
    excludes: &[(String, String)],
) -> Result<(), String> {
    let mut excluded: BTreeMap<&str, &str> = BTreeMap::new();
    for (name, reason) in excludes {
        if reason.trim().is_empty() {
            return Err(format!(
                "reg_equiv census {side}: exclusion of `{name}` has no reason (refused by name; ledgered exclusions carry a reason)"
            ));
        }
        if !census.contains_key(name) {
            return Err(format!(
                "reg_equiv census {side}: excluded register `{name}` not in census (refused by name)"
            ));
        }
        if covered.contains_key(name) {
            return Err(format!(
                "reg_equiv census {side}: register `{name}` is both mapped and excluded (refused by name)"
            ));
        }
        excluded.insert(name, reason);
    }
    for (name, w) in census {
        if excluded.contains_key(name.as_str()) {
            continue;
        }
        let slices = covered.get(name).ok_or_else(|| {
            format!(
                "reg_equiv census {side}: register `{name}` ({w} bits) is unmapped and not ledgered (refused by name; unmapped state is the soundness hole)"
            )
        })?;
        let mut bits = vec![false; *w as usize];
        for (lo, hi, origin) in slices {
            for b in *lo..=*hi {
                if bits[b as usize] {
                    return Err(format!(
                        "reg_equiv census {side}: register `{name}` bit {b} mapped twice (pair `{origin}` overlaps; refused by name)"
                    ));
                }
                bits[b as usize] = true;
            }
        }
        if let Some(b) = bits.iter().position(|x| !x) {
            return Err(format!(
                "reg_equiv census {side}: register `{name}` bit {b} uncovered by the map (refused by name)"
            ));
        }
    }
    Ok(())
}

/// Coverage gate: every register pair and the `io` slice
/// must be asserted in some slice of the decomposition.
pub fn check_slice_coverage(map: &RegEquivMap, slices: &[&str]) -> Result<(), String> {
    let mut asserted: Vec<&str> = Vec::new();
    for s in slices {
        asserted.extend(s.split('+'));
    }
    for p in &map.registers {
        if !asserted.contains(&p.origin.as_str()) {
            return Err(format!(
                "reg_equiv coverage: register pair `{}` asserted in no slice (unproven hypothesis; refused by name)",
                p.origin
            ));
        }
    }
    if !map.outputs.is_empty() && !asserted.contains(&"io") {
        return Err(
            "reg_equiv coverage: output `io` slice asserted nowhere (refused by name)".into(),
        );
    }
    Ok(())
}


/// Inject observation output ports for every census
/// register into a copy of the design module, so the
/// miter references registers through ports/wires, never
/// hierarchical references. Header boundary: the port
/// list ends at the first `);` after the module name
/// (the Ratchet emitter and hand-written ANSI headers
/// both spell it so); anything else refuses by name.
fn inject_obs_ports(sv: &str, module: &str, census: &BTreeMap<String, u32>) -> Result<String, String> {
    let text = sv;
    let start = text
        .match_indices("module")
        .find(|(idx, _)| {
            let rest = text[idx + 6..].trim_start();
            rest.starts_with(module)
                && rest[module.len()..]
                    .chars()
                    .next()
                    .is_some_and(|c| !(c.is_ascii_alphanumeric() || c == '_'))
        })
        .map(|(idx, _)| idx)
        .ok_or_else(|| format!("reg_equiv obs injection: module {module} not found"))?;
    let close = text[start..]
        .find(");")
        .map(|i| start + i)
        .ok_or_else(|| format!("reg_equiv obs injection: module {module} port list not found (refused by name)"))?;
    let mut ports = String::new();
    for (name, w) in census {
        ports.push_str(&format!(",\n    output {} __reg_equiv_obs_{name}", logic_decl(*w)));
    }
    let mut out = String::with_capacity(text.len() + ports.len() + 256);
    out.push_str(&text[..close]);
    out.push_str(&ports);
    out.push_str(&text[close..]);
    let end = out
        .rfind("endmodule")
        .ok_or_else(|| format!("reg_equiv obs injection: module {module} has no endmodule"))?;
    let mut assigns = String::new();
    for name in census.keys() {
        assigns.push_str(&format!("    assign __reg_equiv_obs_{name} = {name};\n"));
    }
    out.insert_str(end, &assigns);
    Ok(out)
}

fn logic_decl(w: u32) -> String {
    if w <= 1 {
        "logic".into()
    } else {
        format!("logic [{}:0]", w - 1)
    }
}

/// Emit the two-design miter. `slice` is None (all pairs
/// + io), one origin, `io`, or origins joined by `+`.
/// Assumptions are identical in every slice: aligned
/// reset, shared inputs, and (prove mode) every mapped
/// pair at `$initstate`.
pub fn emit_reg_equiv_miter(
    a: &RegEquivSide,
    b: &RegEquivSide,
    map: &RegEquivMap,
    slice: Option<&str>,
) -> Result<Miter, String> {
    if map.registers.is_empty() {
        return Err("reg_equiv map: no register pairs (refused by name)".into());
    }
    let census_a = census_registers(&a.sv, &a.module)?;
    let census_b = census_registers(&b.sv, &b.module)?;
    let mut covered_a: BTreeMap<String, Vec<(u32, u32, String)>> = BTreeMap::new();
    let mut covered_b: BTreeMap<String, Vec<(u32, u32, String)>> = BTreeMap::new();
    let mut origins: Vec<&str> = Vec::new();
    for p in &map.registers {
        if origins.contains(&p.origin.as_str()) || p.origin == "io" {
            return Err(format!(
                "reg_equiv map: duplicate/reserved origin `{}` (refused by name)",
                p.origin
            ));
        }
        origins.push(&p.origin);
        if let Some((n, lo, hi)) = parse_expr(&p.a_expr, p.width, &census_a, "a", &p.origin)? {
            covered_a.entry(n).or_default().push((lo, hi, p.origin.clone()));
        }
        if let Some((n, lo, hi)) = parse_expr(&p.b_expr, p.width, &census_b, "b", &p.origin)? {
            covered_b.entry(n).or_default().push((lo, hi, p.origin.clone()));
        }
    }
    check_side("a", &census_a, &covered_a, &map.exclude_a)?;
    check_side("b", &census_b, &covered_b, &map.exclude_b)?;

    let (assert_regs, assert_io): (Vec<&RegPair>, bool) = match slice {
        None => (map.registers.iter().collect(), true),
        Some(s) => {
            let mut regs = Vec::new();
            let mut io = false;
            for term in s.split('+') {
                if term == "io" {
                    io = true;
                } else if let Some(p) = map.registers.iter().find(|p| p.origin == term) {
                    regs.push(p);
                } else {
                    return Err(format!(
                        "reg_equiv slice `{term}` unknown (refused by name; origins {:?} plus io, joined by +)",
                        origins
                    ));
                }
            }
            (regs, io)
        }
    };

    let top = "reg_equiv_miter".to_string();
    let mut m = String::new();
    m.push_str(&format!("module {top} (\n    input logic clk,\n    input logic rst"));
    for (name, w) in &map.inputs {
        m.push_str(&format!(",\n    input {} {}", logic_decl(*w), name));
    }
    m.push_str("\n);\n");
    for (name, w) in &map.wires {
        m.push_str(&format!("    wire {} {};\n", logic_decl(*w), name));
    }
    for (name, w) in &census_a {
        m.push_str(&format!("    wire {} obs_a_{name};\n", logic_decl(*w)));
    }
    for (name, w) in &census_b {
        m.push_str(&format!("    wire {} obs_b_{name};\n", logic_decl(*w)));
    }
    let inst = |m: &mut String, side: &RegEquivSide, inst: &str, conns: &[(String, String)]| {
        m.push_str(&format!("    {} {} (\n", side.module, inst));
        let rst_expr = if side.reset_active_low { "!rst" } else { "rst" };
        m.push_str(&format!(
            "        .{} (clk),\n        .{} ({})",
            side.clock_port, side.reset_port, rst_expr
        ));
        for (port, expr) in conns {
            m.push_str(&format!(",\n        .{port} ({expr})"));
        }
        m.push_str("\n    );\n");
    };
    let mut a_conns = map.a_conns.clone();
    for name in census_a.keys() {
        a_conns.push((format!("__reg_equiv_obs_{name}"), format!("obs_a_{name}")));
    }
    let mut b_conns = map.b_conns.clone();
    for name in census_b.keys() {
        b_conns.push((format!("__reg_equiv_obs_{name}"), format!("obs_b_{name}")));
    }
    inst(&mut m, a, "u_a", &a_conns);
    inst(&mut m, b, "u_b", &b_conns);

    let hier = |side: &str, expr: &str| -> String {
        let e = expr.trim();
        if e.contains('\'') {
            e.to_string()
        } else {
            let (name, rest) = match e.split_once('[') {
                Some((n, r)) => (n.trim(), format!("[{r}")),
                None => (e, String::new()),
            };
            format!("obs_{side}_{name}{rest}")
        }
    };
    let mut clause_wires: Vec<String> = Vec::new();
    for p in &map.registers {
        let wire = format!("map_{}", sanitize(&p.origin));
        let eq = format!(
            "({} == {})",
            hier("a", &p.a_expr),
            hier("b", &p.b_expr)
        );
        let clause = match &p.cond {
            Some(c) => format!("(!({c}) || {eq})"),
            None => eq,
        };
        m.push_str(&format!("    wire {wire} = {clause};\n"));
        clause_wires.push(wire);
    }
    if !map.outputs.is_empty() {
        let parts: Vec<String> = map
            .outputs
            .iter()
            .map(|o| format!("({} == {})", o.a_expr, o.b_expr))
            .collect();
        m.push_str(&format!("    wire io_clause = ({});\n", parts.join(" && ")));
    }

    m.push_str(
        "`ifdef RATCHET_FORMAL_ASSERT\n    reg past_valid = 0;\n    always @(posedge clk) past_valid <= 1;\n    always @(posedge clk) begin\n        if (!past_valid) assume (rst); else assume (!rst);\n",
    );
    m.push_str("`ifdef RATCHET_FORMAL_PROVE\n        if ($initstate) begin\n");
    for w in &clause_wires {
        m.push_str(&format!("            assume ({w});\n"));
    }
    m.push_str("        end\n`endif\n");
    // Simultaneous-induction hypothesis (prove only):
    // every pair not asserted in this slice is assumed at
    // every past cycle. The BMC base assumes nothing.
    let asserted: Vec<&str> = assert_regs.iter().map(|p| p.origin.as_str()).collect();
    m.push_str("`ifdef RATCHET_FORMAL_PROVE\n        if (past_valid) begin\n");
    for p in &map.registers {
        if !asserted.contains(&p.origin.as_str()) {
            m.push_str(&format!("            assume (map_{});\n", sanitize(&p.origin)));
        }
    }
    m.push_str("        end\n`endif\n");
    m.push_str("        if (past_valid) begin\n");
    for p in &assert_regs {
        m.push_str(&format!("            assert (map_{});\n", sanitize(&p.origin)));
    }
    m.push_str("        end\n");
    if assert_io && !map.outputs.is_empty() {
        m.push_str("        if (!rst) begin\n            assert (io_clause);\n        end\n");
    }
    m.push_str("    end\n`endif\nendmodule\n");

    let mut notes = vec![format!(
        "reg_equiv census: a {} registers, b {} registers, {} pairs, {} outputs, exclusions a {:?} b {:?}",
        census_a.len(),
        census_b.len(),
        map.registers.len(),
        map.outputs.len(),
        map.exclude_a,
        map.exclude_b
    )];
    if let Some(s) = slice {
        notes.push(format!("reg_equiv sliced miter: asserting only `{s}`"));
    }
    Ok(Miter {
        sv: format!(
            "{}\n{}\n{m}",
            inject_obs_ports(&a.sv, &a.module, &census_a)?,
            inject_obs_ports(&b.sv, &b.module, &census_b)?
        ),
        top,
        notes,
    })
}
