//! Spike corpus encodings that are not source-derived:
//! the StorageManager projection abstraction.
//!
//! StorageManager (Nova) is outside the single-slot encoder
//! subset (PendingBatch, Option links, list walks). For the
//! spike it is encoded as a *projection abstraction* over the
//! quantities the free-count invariant and P1/P2 mention:
//! committed `free_count`/`count` (FTQ mode, one thread) plus
//! pending batch occupancies. The abstraction is differentially
//! gated against the simulator (tests/spike.rs) — it is an
//! intermediate model in the TheoremV sense, not a claim of
//! full-component encoding. Batch occupancy enters as bounded
//! counts, which is exactly the kill-criterion surface
//! (solver times on batch occupancy).

use crate::prop::Prop;
use crate::smt::{Expr, Sort};
use crate::ts::{Env, TransitionSystem, Var};

pub const SM_DEPTH: u128 = 4;
// Count projection in Int (QF_LIA): BV subtraction chains
// bit-blast explosively at BMC depth (measured, spike G3).

fn bv(v: u128) -> Expr {
    Expr::int(v as i128)
}
fn var(n: &str) -> Expr {
    Expr::int_var(n)
}

/// StorageManager projection: DEPTH=4, 1 thread, FTQ mode,
/// caps alloc/push 2, pop/release/clear/reset 1 per cycle.
/// Tick = COMMIT applies last cycle's batches in source order
/// (alloc, push, release, pop, clear, reset), then ONCE issues
/// new requests under the source guards
/// (`free_count > reservations` for alloc/push).
pub fn storage_manager_projection() -> TransitionSystem {
    let mut ts = TransitionSystem {
        name: "StorageManagerProjection".into(),
        ..Default::default()
    };
    let state_names = ["free", "cnt", "pa", "pp", "ppop", "prel", "pclear", "preset"];
    for n in state_names {
        ts.state.push(Var {
            name: n.into(),
            sort: Sort::Int,
        });
    }
    ts.init = vec![
        ("free".into(), bv(SM_DEPTH)),
        ("cnt".into(), bv(0)),
        ("pa".into(), bv(0)),
        ("pp".into(), bv(0)),
        ("ppop".into(), bv(0)),
        ("prel".into(), bv(0)),
        ("pclear".into(), bv(0)),
        ("preset".into(), bv(0)),
    ];
    let input_names = ["i_alloc", "i_push", "i_pop", "i_rel", "i_clear", "i_reset"];
    for n in input_names {
        ts.inputs.push(Var {
            name: n.into(),
            sort: Sort::Int,
        });
    }
    let mut env = Env::new();
    for n in state_names {
        env.define(n, var(n));
    }
    // COMMIT: alloc + push apply.
    let applied = Expr::add(env.read("pa"), env.read("pp"));
    env.assign("free", Expr::sub(env.read("free"), applied.clone()));
    env.assign("cnt", Expr::add(env.read("cnt"), applied));
    // release: free min(prel, cnt)
    let freed_rel = Expr::ite(
        Expr::ult(env.read("prel"), env.read("cnt")),
        env.read("prel"),
        env.read("cnt"),
    );
    env.assign("free", Expr::add(env.read("free"), freed_rel.clone()));
    env.assign("cnt", Expr::sub(env.read("cnt"), freed_rel));
    // pop: count at pop application point is a property leaf.
    let cnt_at_pop = env.assign("cnt_at_pop", env.read("cnt"));
    let freed_pop = Expr::ite(
        Expr::ult(env.read("ppop"), env.read("cnt")),
        env.read("ppop"),
        env.read("cnt"),
    );
    let pop_accepted = env.assign(
        "pop_accepted",
        Expr::ite(Expr::ugt(freed_pop.clone(), bv(0)), bv(1), bv(0)),
    );
    env.assign("free", Expr::add(env.read("free"), freed_pop.clone()));
    env.assign("cnt", Expr::sub(env.read("cnt"), freed_pop));
    // clear, then reset: free whole list.
    for p in ["pclear", "preset"] {
        let active = Expr::ugt(env.read(p), bv(0));
        let freed = Expr::ite(active, env.read("cnt"), bv(0));
        env.assign("free", Expr::add(env.read("free"), freed.clone()));
        env.assign("cnt", Expr::sub(env.read("cnt"), freed));
    }
    let free_after_commit = env.read("free");
    // ONCE legality: caps + alloc/push guard
    // (free_count > reservations at each call => total <= free).
    let mut constraints = vec![
        Expr::ule(bv(0), var("i_alloc")),
        Expr::ule(bv(0), var("i_push")),
        Expr::ule(bv(0), var("i_pop")),
        Expr::ule(bv(0), var("i_rel")),
        Expr::ule(bv(0), var("i_clear")),
        Expr::ule(bv(0), var("i_reset")),
        Expr::ule(var("i_alloc"), bv(2)),
        Expr::ule(var("i_push"), bv(2)),
        Expr::ule(var("i_pop"), bv(1)),
        Expr::ule(var("i_rel"), bv(1)),
        Expr::ule(var("i_clear"), bv(1)),
        Expr::ule(var("i_reset"), bv(1)),
        Expr::ule(
            Expr::add(var("i_alloc"), var("i_push")),
            free_after_commit,
        ),
    ];
    ts.constraints.append(&mut constraints);
    // Next boundary: free/cnt after commit; pendings = issued.
    ts.next_state = vec![
        ("free".into(), env.read("free")),
        ("cnt".into(), env.read("cnt")),
        ("pa".into(), var("i_alloc")),
        ("pp".into(), var("i_push")),
        ("ppop".into(), var("i_pop")),
        ("prel".into(), var("i_rel")),
        ("pclear".into(), var("i_clear")),
        ("preset".into(), var("i_reset")),
    ];
    ts.step = env.assigns;
    ts.leaves.insert("count".into(), var("cnt"));
    ts.leaves.insert("free_count".into(), var("free"));
    ts.leaves.insert("count_at_pop".into(), cnt_at_pop);
    ts.leaves.insert("pop_accepted".into(), pop_accepted);
    ts.leaves.insert(
        "reset".into(),
        Expr::ite(Expr::ugt(var("preset"), bv(0)), bv(1), bv(0)),
    );
    ts.outputs.push(("count".into(), var("cnt")));
    ts.outputs.push(("free_count".into(), var("free")));
    ts
}

/// Free-count invariant: free + count == DEPTH at every
/// boundary (alloc/push/pop/release/clear/reset all conserve
/// the sum), with each term in range.
pub fn sm_invariant() -> Expr {
    Expr::and(vec![
        Expr::eq(Expr::add(var("free"), var("cnt")), bv(SM_DEPTH)),
        Expr::ule(var("cnt"), bv(SM_DEPTH)),
        Expr::ule(var("free"), bv(SM_DEPTH)),
        Expr::ule(Expr::add(var("pa"), var("pp")), var("free")),
        Expr::ule(var("pa"), bv(2)),
        Expr::ule(var("pp"), bv(2)),
        Expr::ule(var("ppop"), bv(1)),
        Expr::ule(var("prel"), bv(1)),
        Expr::ule(var("pclear"), bv(1)),
        Expr::ule(var("preset"), bv(1)),
    ])
}

/// P1: pop accepted (applied, frees an entry) => count at the
/// pop application point > 0. (Nova's pop_front has no rdy
/// guard — a pop on an empty list is dropped at COMMIT — so
/// "accepted" is the freeing application, named in the spike
/// report as a judgment call.)
pub fn sm_p1() -> Prop {
    Prop::Overlap(
        Box::new(Prop::leaf("pop_accepted")),
        Box::new(Prop::cmp("count_at_pop", ">", 0)),
    )
}

/// Planted false variant: count > 1.
pub fn sm_p1_planted() -> Prop {
    Prop::Overlap(
        Box::new(Prop::leaf("pop_accepted")),
        Box::new(Prop::cmp("count_at_pop", ">", 1)),
    )
}

/// P2: reset applied this cycle => next boundary count == 0.
pub fn sm_p2() -> Prop {
    Prop::NonOverlap(
        Box::new(Prop::leaf("reset")),
        Box::new(Prop::cmp("count", "==", 0)),
    )
}

/// BypassQueueCL invariant over the encoded boundary state.
pub fn bypass_queue_invariant(n: u128) -> Expr {
    let count = Expr::bv_var("count", 32);
    let head = Expr::bv_var("head", 32);
    let tail = Expr::bv_var("tail", 32);
    Expr::and(vec![
        Expr::ule(count.clone(), Expr::bv(n, 32)),
        Expr::ult(head.clone(), Expr::bv(n, 32)),
        Expr::ult(tail.clone(), Expr::bv(n, 32)),
        Expr::eq(
            tail,
            Expr::urem(Expr::add(head, count.clone()), Expr::bv(n, 32)),
        ),
        // pending lifecycle at the boundary
        Expr::implies(
            Expr::bool_var("push_req.valid"),
            Expr::ult(count.clone(), Expr::bv(n, 32)),
        ),
        Expr::implies(
            Expr::bool_var("pop_req.valid"),
            Expr::ugt(count.clone(), Expr::bv(0, 32)),
        ),
        Expr::implies(
            Expr::bool_var("bypassed.valid"),
            Expr::and(vec![
                Expr::eq(count, Expr::bv(0, 32)),
                Expr::bool_var("push_req.valid"),
            ]),
        ),
    ])
}
