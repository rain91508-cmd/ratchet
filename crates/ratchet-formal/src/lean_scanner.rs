//! Tier 3 scanner re-derivation generator: actual Rust
//! scanner derivation (`Encoded::scanner`) -> Lean corpus
//! modules carrying census + abstract method/helper ASTs +
//! binds/actions/witnesses and the actual scanner outputs,
//! with a `decide` theorem that the Lean mirror
//! (`RatchetFormalLean/Scanner.lean::deriveAll`) recomputes
//! summaries, slot vis, DAG edges, and order exactly.
//! Byte-compared against regeneration in the suite
//! (`tests/tier3_scanner.rs`); refused entries are named in
//! the registry, never omitted silently.

use crate::corpus::{encode_corpus_entry, STDLIB_CORPUS};
use crate::encode::{
    CensusField, ScanAction, ScanExprAst, ScanHelper, ScanMethod, ScanStmtAst,
    ScanSummary, ScannerDerivation,
};
use std::fmt::Write as _;

fn esc(s: &str) -> String {
    s.replace('\\', "\\\\").replace('"', "\\\"")
}

fn q(s: &str) -> String {
    format!("\"{}\"", esc(s))
}

fn opt_nat(v: Option<usize>) -> String {
    match v {
        Some(n) => format!("(some {n})"),
        None => "none".into(),
    }
}

fn opt_str(v: &Option<String>) -> String {
    match v {
        Some(s) => format!("(some {})", q(s)),
        None => "none".into(),
    }
}

fn opt_vis(v: &Option<String>) -> String {
    match v.as_deref() {
        Some("bypass") => "(some .bypass)".into(),
        Some("pipe") => "(some .pipe)".into(),
        Some(other) => panic!("vis {other}"),
        None => "none".into(),
    }
}

fn list(items: Vec<String>) -> String {
    format!("[{}]", items.join(", "))
}

fn cons_list(items: Vec<String>) -> String {
    let mut out = ".nil".to_string();
    for item in items.into_iter().rev() {
        out = format!("(.cons {item} {out})");
    }
    out
}

fn opt_expr(v: &Option<Box<ScanExprAst>>) -> String {
    match v {
        Some(e) => format!("(.someE {})", expr(e)),
        None => ".noneE".into(),
    }
}

fn expr(e: &ScanExprAst) -> String {
    use ScanExprAst as A;
    match e {
        A::MethodCall {
            method,
            receiver,
            args,
        } => format!(
            "(.methodCall {} {} {})",
            q(method),
            expr(receiver),
            cons_list(args.iter().map(expr).collect())
        ),
        A::Call { fname, args } => format!(
            "(.call {} {})",
            opt_str(fname),
            cons_list(args.iter().map(expr).collect())
        ),
        A::Field { base, member } => {
            format!("(.field {} {})", expr(base), q(member))
        }
        A::Index { base, index } => {
            format!("(.index {} {})", expr(base), expr(index))
        }
        A::Assign { left, right } => {
            format!("(.assign {} {})", expr(left), expr(right))
        }
        A::Binary {
            compound_assign,
            left,
            right,
        } => format!(
            "(.binary {compound_assign} {} {})",
            expr(left),
            expr(right)
        ),
        A::If {
            cond,
            then_block,
            else_branch,
        } => format!(
            "(.ifE {} {} {})",
            expr(cond),
            block(then_block),
            opt_expr(else_branch)
        ),
        A::Match { scrut, arms } => format!(
            "(.matchE {} {})",
            expr(scrut),
            cons_list(
                arms.iter()
                    .map(|(pat, guard, body)| format!(
                        "(.arm {} {} {})",
                        q(pat),
                        opt_expr(guard),
                        expr(body)
                    ))
                    .collect()
            )
        ),
        A::While { cond, body } => {
            format!("(.whileE {} {})", expr(cond), block(body))
        }
        A::ForLoop { expr: e, body } => {
            format!("(.forLoop {} {})", expr(e), block(body))
        }
        A::Loop(body) => format!("(.loopE {})", block(body)),
        A::Block(body) => format!("(.block {})", block(body)),
        A::Paren(e) => format!("(.paren {})", expr(e)),
        A::Group(e) => format!("(.group {})", expr(e)),
        A::Unary { deref, expr: e } => {
            format!("(.unary {deref} {})", expr(e))
        }
        A::Cast(e) => format!("(.cast {})", expr(e)),
        A::Reference(e) => format!("(.reference {})", expr(e)),
        A::Return(e) => format!("(.returnE {})", opt_expr(e)),
        A::Tuple(elems) => format!(
            "(.tuple {})",
            cons_list(elems.iter().map(expr).collect())
        ),
        A::Array(elems) => format!(
            "(.array {})",
            cons_list(elems.iter().map(expr).collect())
        ),
        A::Repeat { expr: e, len } => {
            format!("(.repeat {} {})", expr(e), expr(len))
        }
        A::Struct { fields, rest } => format!(
            "(.structE {} {})",
            cons_list(fields.iter().map(expr).collect()),
            opt_expr(rest)
        ),
        A::Range { start, end } => format!(
            "(.range {} {})",
            opt_expr(start),
            opt_expr(end)
        ),
        A::Let(e) => format!("(.letE {})", expr(e)),
        A::Macro { name, args } => format!(
            "(.macroE {} {})",
            q(name),
            cons_list(args.iter().map(expr).collect())
        ),
        A::Path { name, single } => {
            format!("(.path {} {single})", q(name))
        }
        A::LitInt(n) => format!("(.litInt {n})"),
        A::Other => ".other".into(),
    }
}

fn stmt(s: &ScanStmtAst) -> String {
    match s {
        ScanStmtAst::Local { init, diverge } => format!(
            "(.stmtLocal {} {})",
            opt_expr(init),
            opt_expr(diverge)
        ),
        ScanStmtAst::Expr(e) => format!("(.stmtExpr {})", expr(e)),
        ScanStmtAst::Macro { name, args } => format!(
            "(.stmtMacro {} {})",
            q(name),
            cons_list(args.iter().map(expr).collect())
        ),
        ScanStmtAst::Other => ".stmtOther".into(),
    }
}

fn block(b: &[ScanStmtAst]) -> String {
    cons_list(b.iter().map(stmt).collect())
}

fn field(f: &CensusField) -> String {
    format!(
        "⟨{}, .{}, {}, {}, {}⟩",
        q(&f.name),
        f.kind,
        opt_vis(&f.vis),
        opt_nat(f.family),
        opt_nat(f.cap)
    )
}

fn method(m: &ScanMethod) -> String {
    format!(
        "⟨{}, .{}, {}, {}, {}, {}, {}, {}⟩",
        q(&m.name),
        m.kind,
        opt_vis(&m.vis),
        m.family,
        opt_str(&m.family_param),
        m.usable,
        match &m.guard {
            Some(g) => format!("(.someE {})", expr(g)),
            None => ".noneE".into(),
        },
        block(&m.block)
    )
}

fn helper(h: &ScanHelper) -> String {
    format!(
        "⟨{}, {}, {}⟩",
        q(&h.name),
        list(h.args.iter().map(|a| q(a)).collect()),
        block(&h.block)
    )
}

fn elem(s: &str) -> String {
    match s {
        "whole" => ".whole".into(),
        "family" => ".family".into(),
        "dynamic" => ".dynamic".into(),
        _ => {
            let n = s.strip_prefix("index:").expect("elem form");
            format!("(.index {n})")
        }
    }
}

fn op(s: &str) -> &'static str {
    match s {
        "set" => ".set",
        "consume" => ".consume",
        "payload-write" => ".payloadWrite",
        "valid-test" => ".validTest",
        "peek" => ".peek",
        "consumed-test" => ".consumedTest",
        "len-test" => ".controlTest",
        "next-write" => ".nextWrite",
        "next-read" => ".nextRead",
        "next-take" => ".nextTake",
        other => panic!("op {other}"),
    }
}

fn summary(s: &ScanSummary) -> String {
    format!(
        "⟨{}, {}, {}⟩",
        list(
            s.touches
                .iter()
                .map(|t| format!(
                    "⟨{}, {}, {}⟩",
                    q(&t.field),
                    elem(&t.elem),
                    op(&t.op)
                ))
                .collect()
        ),
        list(s.state_reads.iter().map(|r| q(r)).collect()),
        list(s.state_writes.iter().map(|r| q(r)).collect())
    )
}

fn action(a: &ScanAction) -> String {
    format!(
        "⟨{}, {}, .{}, {}, {}⟩",
        q(&a.method),
        q(&a.display),
        a.kind,
        opt_nat(a.family_idx),
        a.site
    )
}

fn pairs_str(pairs: &[(String, String)]) -> String {
    list(
        pairs
            .iter()
            .map(|(a, b)| format!("({}, {})", q(a), q(b)))
            .collect(),
    )
}

fn gen_component(name: &str, d: &ScannerDerivation, out: &mut String) {
    let _ = writeln!(
        out,
        "/-! {name}: fields={} methods={} helpers={} actions={} edges={} -/",
        d.fields.len(),
        d.methods.len(),
        d.helpers.len(),
        d.actions.len(),
        d.edges.len()
    );
    let _ = writeln!(
        out,
        "def {name}_fields : List CensusField := {}",
        list(d.fields.iter().map(field).collect())
    );
    let _ = writeln!(
        out,
        "def {name}_methods : List Method := {}",
        list(d.methods.iter().map(method).collect())
    );
    let _ = writeln!(
        out,
        "def {name}_helpers : List Helper := {}",
        list(d.helpers.iter().map(helper).collect())
    );
    let _ = writeln!(
        out,
        "def {name}_binds : List (String × String) := {}",
        pairs_str(&d.binds)
    );
    let _ = writeln!(
        out,
        "def {name}_actions : List ActionInput := {}",
        list(d.actions.iter().map(action).collect())
    );
    let _ = writeln!(
        out,
        "def {name}_orderBefore : List (String × String) := {}",
        pairs_str(&d.order_before)
    );
    let _ = writeln!(
        out,
        "def {name}_expected : Derivation := ⟨{}, {}, {}, {}⟩",
        list(d.actions.iter().map(|a| summary(&a.summary)).collect()),
        list(
            d.slot_vis
                .iter()
                .map(|(f, v)| format!("({}, .{v})", q(f)))
                .collect()
        ),
        list(
            d.edges
                .iter()
                .map(|(a, b)| format!("({a}, {b})"))
                .collect()
        ),
        list(d.order.iter().map(|n| n.to_string()).collect())
    );
    let _ = writeln!(
        out,
        "theorem {name}_derive : deriveAll {name}_fields {name}_methods \
         {name}_helpers {name}_binds {name}_actions {name}_orderBefore \
         = some {name}_expected := by decide"
    );
}

/// Generate Lean scanner corpus modules: (relative path,
/// content), one per encoded component plus the registry.
pub fn generate_scanner_files() -> Result<Vec<(String, String)>, String> {
    let mut files = Vec::new();
    let mut comps = Vec::new();
    let mut refused = Vec::new();
    for entry in STDLIB_CORPUS {
        match encode_corpus_entry(entry) {
            Ok(enc) => {
                let mut out = String::from(
                    "import RatchetFormalLean.Scanner\n\n\
                     set_option maxHeartbeats 1000000\n\
                     set_option maxRecDepth 10000\n\
                     namespace RatchetFormalLean.ScannerCorpus\n\n\
                     open RatchetFormalLean.Scanner\n\n",
                );
                gen_component(entry.name, &enc.scanner, &mut out);
                out.push_str("\nend RatchetFormalLean.ScannerCorpus\n");
                files.push((
                    format!("RatchetFormalLean/ScannerCorpus/{}.lean", entry.name),
                    out,
                ));
                comps.push(entry.name);
            }
            Err(e) => refused.push(format!("{}: {e}", entry.name)),
        }
    }
    let mut reg = String::new();
    for n in &comps {
        let _ = writeln!(reg, "import RatchetFormalLean.ScannerCorpus.{n}");
    }
    reg.push_str("\nnamespace RatchetFormalLean.ScannerCorpus\n\n");
    let _ = writeln!(
        reg,
        "def components : List String := {}",
        list(comps.iter().map(|n| q(n)).collect())
    );
    for r in &refused {
        let _ = writeln!(reg, "-- refused-named: {r}");
    }
    reg.push_str("\nend RatchetFormalLean.ScannerCorpus\n");
    files.push(("RatchetFormalLean/ScannerCorpus.lean".to_string(), reg));
    Ok(files)
}
