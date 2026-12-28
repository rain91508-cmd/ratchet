// Signed-div census: every bvsdiv/bvsrem/bvashr node in the
// corpus transition systems (the expressions `expr_to_sv`
// spells into the C3 reference module), classified by
// ancestor context. Pre-fix exposure (measured 2026-12-25,
// iverilog): bvsdiv/bvsrem were wrong in EVERY context --
// their own zero-guard ternary has an unsigned branch, and
// SV signedness propagates through ternary branches into
// the division, so `($signed(a)/$signed(b))` divided
// unsigned even at assignment root (-2/2 = 0x7fffffff).
// bvashr was wrong only under a context-propagating
// ancestor (ternary branch, unsigned binary op, unsigned
// comparison/equality); root, concat, unary -/~, extract
// and width-adjust concat are self-determined/safe.
use ratchet_formal::corpus::{encode_corpus_entry, STDLIB_CORPUS};
use ratchet_formal::smt::Expr;
use std::collections::BTreeMap;

fn walk(e: &Expr, ctx: &mut Vec<String>, out: &mut Vec<(String, String)>) {
    match e {
        Expr::Bool(_) | Expr::Bv(..) | Expr::Var(..) => {}
        Expr::Not(a) | Expr::BvNot(a) | Expr::BvNeg(a) => {
            ctx.push("unary".into());
            walk(a, ctx, out);
            ctx.pop();
        }
        Expr::And(v) | Expr::Or(v) => {
            ctx.push("bool".into());
            for x in v {
                walk(x, ctx, out);
            }
            ctx.pop();
        }
        Expr::Implies(a, b) => {
            ctx.push("bool".into());
            walk(a, ctx, out);
            walk(b, ctx, out);
            ctx.pop();
        }
        Expr::Eq(a, b) => {
            ctx.push("eq".into());
            walk(a, ctx, out);
            walk(b, ctx, out);
            ctx.pop();
        }
        Expr::Ite(c, a, b) => {
            ctx.push("ite-cond".into());
            walk(c, ctx, out);
            ctx.pop();
            ctx.push("ite-branch".into());
            walk(a, ctx, out);
            walk(b, ctx, out);
            ctx.pop();
        }
        Expr::BvBin(op, a, b) => {
            if matches!(*op, "bvsdiv" | "bvsrem" | "bvashr") {
                out.push((op.to_string(), ctx.join("/")));
            }
            ctx.push(format!("bvbin:{op}"));
            walk(a, ctx, out);
            walk(b, ctx, out);
            ctx.pop();
        }
        Expr::BvCmp(op, a, b) => {
            ctx.push(format!("bvcmp:{op}"));
            walk(a, ctx, out);
            walk(b, ctx, out);
            ctx.pop();
        }
        Expr::ZExt(a, _) => {
            ctx.push("zext".into());
            walk(a, ctx, out);
            ctx.pop();
        }
        Expr::SExt(a, _) => {
            ctx.push("sext".into());
            walk(a, ctx, out);
            ctx.pop();
        }
        Expr::Extract(a, ..) => {
            ctx.push("extract".into());
            walk(a, ctx, out);
            ctx.pop();
        }
        Expr::Concat(a, b) => {
            ctx.push("concat".into());
            walk(a, ctx, out);
            walk(b, ctx, out);
            ctx.pop();
        }
        Expr::App(_, args, _) | Expr::DataApp(_, args, _) => {
            ctx.push("app".into());
            for x in args {
                walk(x, ctx, out);
            }
            ctx.pop();
        }
        Expr::Forall(_, body) | Expr::Exists(_, body) => walk(body, ctx, out),
    }
}

fn exposed(op: &str, ctx: &str) -> bool {
    if op != "bvashr" {
        return true; // own zero-guard ternary poisons
    }
    // Context-propagating ancestors for ashr.
    ctx.split('/').any(|c| {
        c == "ite-branch"
            || c == "eq"
            || c.starts_with("bvbin:")
            || matches!(
                c,
                "bvcmp:bvult" | "bvcmp:bvule" | "bvcmp:bvugt" | "bvcmp:bvuge"
            )
    })
}

fn main() {
    let mut total = 0usize;
    let mut exposed_components = Vec::new();
    for entry in STDLIB_CORPUS {
        let enc = match encode_corpus_entry(entry) {
            Ok(e) => e,
            Err(e) => {
                println!("{} REFUSED {e}", entry.name);
                continue;
            }
        };
        let ts = &enc.ts;
        let mut fields: Vec<(&str, &Expr)> = Vec::new();
        for (_, e) in &ts.init {
            fields.push(("init", e));
        }
        for a in &ts.step {
            fields.push(("step", &a.expr));
        }
        for e in &ts.constraints {
            fields.push(("constraints", e));
        }
        for (_, e) in &ts.next_state {
            fields.push(("next_state", e));
        }
        for (_, e) in &ts.post_commit {
            fields.push(("post_commit", e));
        }
        for (_, e) in &ts.outputs {
            fields.push(("outputs", e));
        }
        for (_, e) in &ts.leaves {
            fields.push(("leaves", e));
        }
        for (_, e) in &ts.obligations {
            fields.push(("obligations", e));
        }
        if let Some(e) = &ts.auto_invariant {
            fields.push(("auto_invariant", e));
        }
        // Step assignments are the reference wires; other
        // fields mostly re-reference step internals by name,
        // so count step separately from the rest to avoid
        // double-counting the same node spelled once.
        let mut counts: BTreeMap<(String, String, bool), usize> = BTreeMap::new();
        let mut step_exposed = 0usize;
        for (field, e) in fields {
            let mut out = Vec::new();
            walk(e, &mut Vec::new(), &mut out);
            for (op, ctx) in out {
                let ex = exposed(&op, &ctx);
                if field == "step" && ex {
                    step_exposed += 1;
                }
                *counts
                    .entry((format!("{field}:{op}"), ctx, ex))
                    .or_default() += 1;
            }
        }
        if !counts.is_empty() {
            total += 1;
            if step_exposed > 0 {
                exposed_components.push(entry.name);
            }
            println!("{} step_exposed={step_exposed}", entry.name);
            for ((k, ctx, ex), n) in &counts {
                println!("  {k} x{n} exposed={ex} ctx=[{ctx}]");
            }
        }
    }
    println!(
        "SUMMARY components_with_signed_ops={total} exposed_in_step={} {:?}",
        exposed_components.len(),
        exposed_components
    );
}
