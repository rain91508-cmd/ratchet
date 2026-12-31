//! Compile-verified examples for docs/FORMAL_GUIDE.md.
//! Every Rust snippet in the guide appears here (or is a
//! corpus contract cited by file) so guide drift fails CI.

use ratchet_formal::coverage::{
    Bin, Covergroup, Coverpoint, Cross, PerInstanceCovergroups, SequenceBin,
    TemporalCoverpoint, TemporalCross,
};
use ratchet_formal::crg::{RandVar, Randomizer};
use ratchet_formal::smt::{Expr, Query, Sort};
use ratchet_formal::ts::{TransitionSystem, Var};
use ratchet_formal::{solver_gate, ProofCache, SolverConfig};
use std::collections::BTreeMap;

#[test]
fn guide_sva_and_ltl_examples() {
    let props = ratchet::sva! {
        census(count, pop_accepted, reset, req, grant, busy, done);
        p1: assert property (@(posedge clk) pop_accepted |-> count > 0);
        p2: assert property (@(posedge clk) reset |=> count == 0);
        resp: assert property (@(posedge clk) req |-> s_eventually grant);
        fair: assume property (@(posedge clk) always s_eventually grant);
        hold: assert property (@(posedge clk) busy s_until done);
        weak: assert property (@(posedge clk) busy until done);
        g2: assert property (@(posedge clk) grant[->2:4]);
        g3: assert property (@(posedge clk) req |-> grant[->2]);
        th: assert property (@(posedge clk) busy throughout grant[->2 within 4]);
        resp2: assert property (@(posedge clk) disable iff (reset) req |-> ##[1:4] grant);
    };
    assert_eq!(props.len(), 10);
    assert!(props[9].prop.contains_disable());
    assert!(props[2].prop.is_liveness());
    assert!(props[7].prop.is_liveness(), "unbounded goto is liveness");
}

#[test]
fn guide_repetition_examples() {
    let rep = ratchet::sva! {
        census(req, ack, grant, busy, done);
        opt: assert property (@(posedge clk) req ##1 ack[*0:1] ##1 done);
        run: cover property (@(posedge clk) busy[*2:4]);
        both: cover property (@(posedge clk) (req ##1 ack) and busy[*2]);
        resp: assert property (@(posedge clk) (req ##1 ack) |-> grant);
        eventually_done: assert property (@(posedge clk) req ##[*] done);
        two_grants: cover property (@(posedge clk) grant[=2]);
    };
    assert_eq!(rep.len(), 6);
    assert!(!rep[0].prop.is_liveness());
    assert!(rep[4].prop.is_liveness(), "##[*] is liveness");
    assert!(rep[5].prop.is_liveness(), "[=2] is liveness");
}

#[test]
fn guide_const_bounds_examples() {
    let cb = ratchet::sva! {
        census(req, grant, busy);
        parameter int LAT = 1 + 1;
        localparam HI = LAT * 3;
        resp: assert property (@(posedge clk) req |-> ##[1:HI] grant);
        run: cover property (@(posedge clk) busy[*LAT:HI - 2]);
    };
    assert_eq!(cb.len(), 2);
}

#[test]
fn guide_sysfn_examples() {
    let sys = ratchet::sva! {
        census(req, grant, count, busy);
        edge: assert property (@(posedge clk) $rose(req) |-> ##[1:4] busy);
        quiet: assert property (@(posedge clk) $fell(req) |=> $stable(count));
        arb: assert property (@(posedge clk) $onehot0(grant) && $countones(grant) <= 1);
        masked: assert property (@(posedge clk) $onehot(grant & count, @(posedge clk)));
        prev: assert property (@(posedge clk) $past(count, 2) == $sampled(count));
        gated: assert property (@(posedge clk) busy |-> $past(req, 1, busy));
    };
    assert_eq!(sys.len(), 6);
}

#[test]
fn guide_tail_examples() {
    let tail = ratchet::sva! {
        census(req, grant, count, busy);
        sequence handshake; req ##1 grant; endsequence
        done: cover property (@(posedge clk) handshake.triggered);
        known: assert property (@(posedge clk) !$isunknown(count));
        arb2: assert property (@(posedge clk) grant[->2 within 4].triggered |-> busy);
    };
    assert_eq!(tail.len(), 3);
}

#[test]
fn guide_property_ops_examples() {
    let ops = ratchet::sva! {
        census(req, grant, busy, done, mode);
        p1: assert property (@(posedge clk) req implies grant);
        p2: assert property (@(posedge clk) if (req) ##[1:4] grant else not busy);
        p3: assert property (@(posedge clk) case (mode) 1: grant; 2, 3: busy; default: not req; endcase);
        p4: assert property (@(posedge clk) busy until_with done);
        p5: assert property (@(posedge clk) req |-> nexttime [2] grant);
        p6: assert property (@(posedge clk) req and busy or done iff grant);
    };
    assert_eq!(ops.len(), 6);
    assert!(ops[3].prop.is_liveness(), "until_with is liveness");
}

#[test]
fn guide_abort_ranged_examples() {
    let abort_ranged = ratchet::sva! {
        census(reset, req, grant, busy);
        a1: assert property (@(posedge clk) accept_on (reset) req ##1 grant);
        a2: assert property (@(posedge clk) sync_reject_on (reset) busy);
        a3: assert property (@(posedge clk) weak(req ##1 grant));
        a4: assert property (@(posedge clk) s_always [1:3] grant);
        a5: assert property (@(posedge clk) eventually [0:4] grant);
    };
    assert_eq!(abort_ranged.len(), 5);
    assert!(abort_ranged[0].prop.contains_abort());
}

#[test]
fn guide_stmt_examples() {
    let stmt = ratchet::sva! {
        census(req, grant, reset, count);
        r1: restrict property (@(posedge clk) req |-> ##[1:4] grant);
        cs: cover sequence (@(posedge clk) req ##1 grant) $display("hit");
        ia: assert (req || grant) $info("ok") else $error("bad");
        d0: assert #0 (req || reset) else $warning("d0");
        ap: assert property (@(posedge clk) req |-> ##1 grant)
            begin
                $display("pass count=%0d", count);
                if (count == 2) $info("two");
                else $info("notwo");
            end
            else begin $error("fail count=%0d", count); $finish(1); end
        ex: expect (@(posedge clk) req ##[1:3] grant) $display("expass") else $error("exfail");
    };
    assert_eq!(stmt.len(), 6);
    assert_eq!(stmt[0].kind, ratchet_formal::prop::PropKind::Restrict);
    assert_eq!(stmt[5].kind, ratchet_formal::prop::PropKind::Expect);
    assert_eq!(stmt[4].action.as_ref().unwrap().pass.len(), 3);
    assert_eq!(stmt[4].action.as_ref().unwrap().fail.len(), 2);
}

#[test]
fn guide_expr_examples() {
    let expr = ratchet::sva! {
        census(req, grant, count, i, mask);
        e1: assert property (@(posedge clk) (count & mask) == 4'b0010);
        e2: cover property (@(posedge clk) (req ? count[3:2] : count[i +: 2]) == 2'b10);
        e3: assert property (@(posedge clk) ((count << 1) & 8'h10) != 0 |-> ^count);
        e4: assert property (@(posedge clk) &count |-> count == 4'hf);
        e5: cover property (@(posedge clk) {count[3:2], mask[1:0]} == 4'b1010);
        e6: assert property (@(posedge clk) count inside {0, [3:5], 8, 10, 15});
        e7: cover property (@(posedge clk) count ==? 4'b10??);
        e8: assert property (@(posedge clk) count + count == 4'd14 |-> count == 4'd7 || count == 4'd15);
        e9: cover property (@(posedge clk) {<<4{count, mask}} == {mask, count});
    };
    assert_eq!(expr.len(), 9);
}

#[test]
fn guide_function_examples() {
    let funcs = ratchet::sva! {
        census(req, count, cap);
        function automatic int room(input int count, input int cap);
            return cap - count;
        endfunction
        function bit full(input int count, input int cap);
            return count >= cap;
        endfunction
        f1: assert property (@(posedge clk) req |-> room(count, cap) > 0);
        f2: cover property (@(posedge clk) full(count, cap));
    };
    assert_eq!(funcs.len(), 2);
}

#[test]
fn guide_ports_examples() {
    let ports = ratchet::sva! {
        census(req, grant, data, out_data);
        sequence hs(sequence a, sequence b = grant);
            a ##1 b;
        endsequence
        property pipe;
            local int x;
            (req, x = data) |-> ##2 (out_data == x);
        endproperty
        property pipe_var;
            local int x;
            (req, x = data) |-> ##[1:3] (out_data == x);
        endproperty
        p1: assert property (@(posedge clk) hs(req));
        p2: assert property (@(posedge clk) pipe);
        p3: cover property (@(posedge clk) hs(req, grant).triggered);
        p4: assert property (@(posedge clk) pipe_var);
    };
    assert_eq!(ports.len(), 4);
}

#[test]
fn guide_let_clocking_examples() {
    let let_clocking = ratchet::sva! {
        census(req, grant, count, reset);
        let ready = req && grant;
        let room(n = 4) = count < n;
        default clocking cb @(posedge clk); endclocking
        default disable iff (reset);
        p1: assert property (ready |-> ##1 grant);
        p2: assert property (@cb room(2) |-> grant);
        p3: assert property (disable iff (!reset) req |-> grant);
    };
    assert_eq!(let_clocking.len(), 3);
}

#[test]
fn guide_multiclock_checker_examples() {
    let multiclock = ratchet::sva! {
        census(req, grant, reset);
        clocking cb @(posedge clk2); endclocking
        p1: assert property (@cb req |-> @(posedge clk) grant);
        sequence hs; req ##1 grant; endsequence
        p2: assert property (@(posedge clk2) hs.matched |-> grant);
        checker chk(input logic clk2, req, grant);
            p3: assert property (@(posedge clk2) req |-> grant);
            p4: cover property (@(posedge clk) grant);
        endchecker : chk
    };
    assert_eq!(multiclock.len(), 4);
    assert!(multiclock
        .iter()
        .all(|p| p.prop.native_only_error().is_some()));
    let checker_inst = ratchet::sva! {
        census(req, grant, reset, busy);
        checker hs(input logic a, b = grant, input c);
            p_resp: assert property (@(posedge clk) disable iff (c) a |-> ##1 b);
        endchecker
        hs u1 (.a(req), .c(reset));
        hs u2 (busy, req, reset);
    };
    assert_eq!(checker_inst.len(), 2);
    assert_eq!(checker_inst[0].name.as_deref(), Some("u1.p_resp"));
    assert_eq!(checker_inst[1].name.as_deref(), Some("u2.p_resp"));
    assert!(checker_inst
        .iter()
        .all(|p| p.prop.native_only_error().is_none()));
}

#[test]
fn guide_crg_and_coverage_examples() {
    if !solver_gate("guide_crg_and_coverage_examples") {
        return;
    }
    let mut r = Randomizer::new(99);
    r.add_var(RandVar::bv_range("x", 8, 0, 7).randc());
    let v = r.randomize().expect("randc");
    assert!(v["x"] <= 7);

    let mut g = Covergroup::new("bypass_cg");
    g.add_point(
        Coverpoint::new("count_cp", "count")
            .bins_split("cnt", 0, 4, 5)
            .illegal_bin(Bin::range("overflow", 5, 255)),
    )
    .expect("count_cp");
    g.add_point(
        Coverpoint::new("enq_cp", "enq_called")
            .bin(Bin::value("idle", 0))
            .bin(Bin::value("enq", 1)),
    )
    .expect("enq_cp");
    g.add_cross(Cross::new("enq_x_count", &["enq_cp", "count_cp"]))
        .expect("cross");
    let mut row = BTreeMap::new();
    row.insert("count".to_string(), 2u128);
    row.insert("enq_called".to_string(), 1u128);
    g.sample(&row).expect("sample");
    // Runtime collection switch + JSON export (guide text).
    g.set_enabled(false);
    g.sample(&row).expect("disabled sample is a no-op");
    assert_eq!(g.report().samples, 1);
    g.set_enabled(true);
    let json = g.export_json();
    assert!(json.contains("\"schema\":\"ratchet.coverage/1\""));
    assert!(json.contains("\"count\":1"));
    let path = std::env::temp_dir().join(format!(
        "ratchet-guide-coverage-{}.json",
        std::process::id()
    ));
    g.export_json_to(&path).expect("export json");
    assert_eq!(std::fs::read_to_string(&path).expect("read"), json);
    let _ = std::fs::remove_file(&path);
    // UCIS 1.0 XML interchange export (guide text).
    let ucis = g.export_ucis_xml();
    assert!(ucis.contains("<UCIS xmlns=\"UCIS\" ucisVersion=\"1.0\""));
    ratchet_formal::validate_ucis_xml(&ucis).expect("ucis validates");
    assert!(ucis.contains("<cgInstance name=\"bypass_cg\""));
    assert!(ucis.contains("coverageCount=\"1\""));
    let xpath = std::env::temp_dir().join(format!(
        "ratchet-guide-coverage-{}.xml",
        std::process::id()
    ));
    g.export_ucis_xml_to(&xpath).expect("export ucis");
    let from_file = std::fs::read_to_string(&xpath).expect("read xml");
    ratchet_formal::validate_ucis_xml(&from_file).expect("file ucis validates");
    let _ = std::fs::remove_file(&xpath);
    // Consolidating the same run twice doubles counts.
    let merged =
        ratchet_formal::coverage::merge_coverage_json(&[&json, &json]).expect("merge runs");
    assert!(merged.contains("\"samples\":2"));
    assert!(merged.contains("\"id\":\"bypass_cg/count_cp/cnt_2\""));
}

#[test]
fn guide_per_instance_coverage_example() {
    // docs/FORMAL_GUIDE.md per-instance covergroups.
    let mut template = Covergroup::new("fifo_cg");
    template
        .add_point(
            Coverpoint::new("count_cp", "count")
                .bin(Bin::range("lo", 0, 1))
                .bin(Bin::range("hi", 2, 3)),
        )
        .expect("count_cp");
    let mut c = PerInstanceCovergroups::new(
        template.with_per_instance(true).with_merge_instances(true),
    )
    .expect("collection");
    c.add_instance("top.u0").expect("u0");
    c.add_instance_with("top.u1", 2, 90).expect("u1");
    let mut hierarchy_row = BTreeMap::new();
    hierarchy_row.insert("top.u0.count".to_string(), 0u128);
    hierarchy_row.insert("top.u1.count".to_string(), 3u128);
    c.sample_prefixed(&hierarchy_row).expect("sample");
    let report = c.report();
    assert_eq!(report.get_coverage(), 100.0, "merged lo+hi");
    assert_eq!(report.get_inst_coverage("top.u0"), Some(50.0));
    assert_eq!(report.get_inst_coverage("top.u1"), Some(50.0));
    let json = c.export_json();
    assert!(json.contains("\"schema\":\"ratchet.coverage-instances/1\""));
    assert!(json.contains("\"id\":\"top.u0/fifo_cg/count_cp/lo\""));
    let ucis = c.export_ucis_xml();
    ratchet_formal::validate_ucis_xml(&ucis).expect("ucis validates");
    assert_eq!(ucis.matches("<instanceCoverages").count(), 2);
    assert!(ucis.contains("per_instance=\"true\" merge_instances=\"true\""));
    let merged = ratchet_formal::coverage::merge_per_instance_coverage_json(&[&json, &json])
        .expect("merge runs");
    assert!(merged.contains("\"samples\":4"), "{merged}");
}

#[test]
fn guide_solver_config_example() {
    let map: BTreeMap<String, String> = [
        ("RATCHET_FORMAL_SOLVERS", "bitwuzla,z3"),
        ("RATCHET_FORMAL_SOLVER_TIMEOUT_SECS", "60"),
    ]
    .iter()
    .map(|(k, v)| (k.to_string(), v.to_string()))
    .collect();
    let cfg = SolverConfig::from_env_map(&|k| map.get(k).cloned()).expect("config");
    assert_eq!(cfg.engine_names(), "bitwuzla, z3");
}

#[test]
fn guide_proof_cache_example() {
    if !solver_gate("guide_proof_cache_example") {
        return;
    }
    // Guide snippet with a memory cache: second identical
    // discharge answers from cache, named on the results.
    let cfg = SolverConfig::from_env()
        .expect("config")
        .with_proof_cache(ProofCache::memory_only());
    let mut query = Query::new();
    query.assert(Expr::eq(Expr::bv_var("x", 8), Expr::bv(3, 8)));
    let rs = cfg.check(&query).expect("fresh discharge");
    assert!(rs.iter().all(|r| r.is_sat() && !r.cached), "{rs:?}");
    let rs = cfg.check(&query).expect("cached discharge");
    assert!(rs.iter().all(|r| r.is_sat() && r.cached), "{rs:?}");
}

#[test]
fn guide_portfolio_example() {
    if !solver_gate("guide_portfolio_example") {
        return;
    }
    // Guide snippet: bounded concurrent legs + batch,
    // verdicts identical to sequential discharge.
    let cfg = SolverConfig::from_env()
        .expect("config")
        .with_portfolio_workers(4);
    let mut query = Query::new();
    query.assert(Expr::eq(Expr::bv_var("x", 8), Expr::bv(3, 8)));
    let rs = cfg.check(&query).expect("portfolio discharge");
    assert!(rs.iter().all(|r| r.is_sat()), "{rs:?}");
    let batch = cfg.check_many(&[query]).expect("portfolio batch");
    assert_eq!(batch.len(), 1);
    assert!(batch[0].iter().all(|r| r.is_sat()), "{batch:?}");
}

#[test]
fn guide_counterexample_fst_example() -> std::io::Result<()> {
    // Counter reaching 3 at cycle 3 under inc@0..2.
    let count = Expr::bv_var("count", 8);
    let ts = TransitionSystem {
        name: "counter".into(),
        state: vec![Var {
            name: "count".into(),
            sort: Sort::Bv(8),
        }],
        inputs: vec![Var {
            name: "inc".into(),
            sort: Sort::Bool,
        }],
        init: vec![("count".into(), Expr::bv(0, 8))],
        next_state: vec![(
            "count".into(),
            Expr::ite(
                Expr::bool_var("inc"),
                Expr::add(count.clone(), Expr::bv(1, 8)),
                count.clone(),
            ),
        )],
        obligations: vec![(
            "count_limit".into(),
            Expr::eq(count.clone(), Expr::bv(3, 8)),
        )],
        ..Default::default()
    };
    let bad = Expr::eq(count, Expr::bv(3, 8));
    let depth = 4;
    let mut model = BTreeMap::new();
    for t in 0..3 {
        model.insert(format!("inc@{t}"), 1u128);
    }
    let dir = std::env::temp_dir().join(format!("ratchet-guide-cex-{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    let (path, trace) =
        ts.write_counterexample_fst_in_dir(&dir, "counter.inc", &model, depth, Some(&bad))?;
    assert_eq!(trace.violation_cycle, Some(3));
    assert_eq!(
        path.file_name().unwrap().to_str().unwrap(),
        "counter_counter_inc_count_limit_cycle3.fst"
    );
    assert!(ts
        .counterexample_replay_mismatches(&model, &trace)
        .is_empty());
    // Guide minimization snippet: this witness is already
    // 1-minimal, so minimization keeps its shape.
    let min = ts.minimize_counterexample(&model, depth, Some(&bad));
    assert!(min.complete);
    assert_eq!(min.trace.violation_cycle, Some(3));
    assert_eq!(min.depth, 4);
    Ok(())
}

#[test]
fn guide_probe_layers_example() {
    // Guide "Probe layers": stripped fields are listed in
    // `encoded.probe_layers`, never silently dropped, and a
    // read probe reaches assertions as a derived leaf.
    const SRC: &str = r#"
use ratchet::{cl_component, cl_impl, Next, Probe};
#[cl_component]
pub struct CounterCL {
    #[state(default = 0)]
    pub count: u64,
    #[next]
    pub count_next: Next<u64>,
    #[probe(layer = "debug", expr = self.count)]
    pub count_probe: Probe<u64>,
}
impl CounterCL {
    pub fn construct() -> Self { Self::cl_new() }
}
#[cl_impl]
impl CounterCL {
    #[once]
    pub fn step(&mut self) { self.count_next.set(self.count + 1); }
}
"#;
    let encoded = ratchet_formal::encode(&[SRC], &ratchet_formal::EncodeConfig::new("CounterCL"))
    .expect("encode probe example");
    for p in &encoded.probe_layers {
        assert_eq!(p.field, "count_probe");
        assert_eq!(p.layer, "debug");
        assert!(!p.rw);
    }
    assert_eq!(encoded.probe_layers.len(), 1);
    assert_eq!(encoded.probe_leaves, vec!["count_probe"]);
    assert!(encoded.ts.leaves.contains_key("count_probe"));
}

#[test]
fn guide_followed_by_examples() {
    let followed = ratchet::sva! {
        census(req, grant, busy, done);
        f1: assert property (@(posedge clk) req ##1 grant #-# busy);
        f2: assert property (@(posedge clk) req #=# grant);
        f3: cover property (@(posedge clk) req |-> grant #-# busy |-> done);
    };
    assert_eq!(followed.len(), 3);
    assert!(matches!(
        followed[0].prop,
        ratchet_formal::prop::Prop::FollowedBy(true, ..)
    ));
    assert!(matches!(
        followed[1].prop,
        ratchet_formal::prop::Prop::FollowedBy(false, ..)
    ));
}

#[test]
fn guide_spec_datatype_example() {
    // docs/FORMAL_GUIDE.md "Spec inductive datatypes".
    use ratchet_formal::contract::{lower_contract_expr, ContractCensus};
    use ratchet_formal::smt::Query;
    use ratchet_formal::spec::parse_specs;
    let src = r#"
        #[spec(datatype)]
        pub enum List { Nil, Cons(u32, Box<List>) }
        #[spec(recursive)]
        pub fn len(xs: List) -> u32 {
            match xs {
                List::Nil => 0,
                List::Cons(_, t) => 1 + len(*t),
            }
        }
    "#;
    let file: syn::File = syn::parse_str(src).unwrap();
    let specs = parse_specs(&[file]).unwrap();
    let census = ContractCensus { specs, ..Default::default() };
    let expr: syn::Expr =
        syn::parse_str("len(List::Cons(1, Box::new(List::Nil))) == 1").unwrap();
    let (pred, defs, _used, _guards, dts) =
        lower_contract_expr(&expr, &census, true, "guide").unwrap();
    let mut q = Query::new();
    q.define_datatypes(&dts);
    q.define_all(&defs);
    q.assert(pred.not());
    let text = q.to_smtlib();
    assert!(text.contains("declare-datatypes"), "{text}");
    assert!(text.contains("define-fun-rec"), "{text}");
}

#[test]
fn guide_data_induction_example() {
    // docs/FORMAL_GUIDE.md "Datatype induction (SMT)".
    if !solver_gate("guide_data_induction_example") {
        return;
    }
    use ratchet_formal::contract::{lower_contract_expr, ContractCensus};
    use ratchet_formal::data_induction::prove_forall_by_induction;
    use ratchet_formal::spec::parse_specs;
    let src = r#"
        #[spec(datatype)]
        pub enum List { Nil, Cons(u32, Box<List>) }
        #[spec(recursive)]
        pub fn len(xs: List) -> u32 {
            match xs {
                List::Nil => 0,
                List::Cons(_, t) => 1 + len(*t),
            }
        }
        #[spec(recursive)]
        pub fn append(xs: List, ys: List) -> List {
            match xs {
                List::Nil => ys,
                List::Cons(h, t) => List::Cons(h, Box::new(append(*t, ys))),
            }
        }
    "#;
    let file: syn::File = syn::parse_str(src).unwrap();
    let specs = parse_specs(&[file]).unwrap();
    let census = ContractCensus { specs, ..Default::default() };
    let expr: syn::Expr = syn::parse_str(
        "forall(xs, List, forall(ys, List, len(append(xs, ys)) == len(xs) + len(ys)))",
    )
    .unwrap();
    let (theorem, defs, _used, _guards, dts) =
        lower_contract_expr(&expr, &census, true, "guide").unwrap();
    let report = prove_forall_by_induction(&dts, &defs, &theorem, "xs").unwrap();
    assert!(report.proven(), "{}", report.summary());
}

#[test]
fn guide_data_induction_nested_example() {
    // docs/FORMAL_GUIDE.md "Datatype induction (SMT)",
    // nested recursion: Rose = Leaf | Node(ListRose) with
    // only a Rose motive; the ListRose lifted motive is
    // synthesized and joins the induction.
    if !solver_gate("guide_data_induction_nested_example") {
        return;
    }
    use ratchet_formal::data_induction::{prove_by_induction, InductionMotive};
    use ratchet_formal::smt::DataTypeDef;
    use ratchet_formal::spec::SpecPredicate;
    use ratchet_formal::{Expr, Sort};
    let rose = DataTypeDef::new(
        "GRose",
        vec![
            ("GRose_Leaf".into(), Vec::new()),
            (
                "GRose_Node".into(),
                vec![("GRose_Node_0".into(), Sort::Data("GList"))],
            ),
        ],
    )
    .unwrap();
    let list = DataTypeDef::new(
        "GList",
        vec![
            ("GList_Nil".into(), Vec::new()),
            (
                "GList_Cons".into(),
                vec![
                    ("GList_Cons_0".into(), Sort::Data("GRose")),
                    ("GList_Cons_1".into(), Sort::Data("GList")),
                ],
            ),
        ],
    )
    .unwrap();
    let dts = vec![rose.clone(), list.clone()];
    let r = Expr::var("r", rose.sort());
    let xs = Expr::var("xs", list.sort());
    let ph = |name: &'static str, var: &str, sort: Sort| {
        SpecPredicate::new_recursive(name, vec![(var.into(), sort, false)], Expr::int(0))
            .unwrap()
            .with_datatypes(dts.clone())
    };
    let nr_ph = ph("gnodes_rose", "r", rose.sort());
    let nl_ph = ph("gnodes_list", "xs", list.sort());
    let nr = SpecPredicate::new_recursive(
        "gnodes_rose",
        vec![("r".into(), rose.sort(), false)],
        Expr::ite(
            rose.is_ctor("GRose_Leaf", r.clone()).unwrap(),
            Expr::int(1),
            Expr::add(
                Expr::int(1),
                nl_ph
                    .self_call(vec![rose.select("GRose_Node", 0, r.clone()).unwrap()])
                    .unwrap(),
            ),
        ),
    )
    .unwrap()
    .with_datatypes(dts.clone());
    let nl = SpecPredicate::new_recursive(
        "gnodes_list",
        vec![("xs".into(), list.sort(), false)],
        Expr::ite(
            list.is_ctor("GList_Nil", xs.clone()).unwrap(),
            Expr::int(0),
            Expr::add(
                nr_ph
                    .self_call(vec![list.select("GList_Cons", 0, xs.clone()).unwrap()])
                    .unwrap(),
                nl_ph
                    .self_call(vec![list.select("GList_Cons", 1, xs.clone()).unwrap()])
                    .unwrap(),
            ),
        ),
    )
    .unwrap()
    .with_datatypes(dts.clone());
    let group = vec![nr.clone(), nl.clone()];
    let defs = SpecPredicate::fun_defs_group(&group).unwrap();
    let motive = InductionMotive::new(
        "r",
        "GRose",
        Expr::sle(Expr::int(1), nr.group_call(&group, vec![r]).unwrap()),
    );
    let report = prove_by_induction(&dts, &defs, motive).unwrap();
    assert!(report.proven(), "{}", report.summary());
    assert_eq!(report.nested, vec!["GList"]);
}

#[test]
fn guide_reg_equiv_example() {
    // docs/FORMAL_GUIDE.md "Register-mapped two-design
    // equivalence (SV<->SV)".
    use ratchet_formal::reg_equiv::{
        check_slice_coverage, emit_reg_equiv_miter, IoPair, RegEquivMap, RegEquivSide, RegPair,
    };
    let orig = RegEquivSide {
        module: "orig".into(),
        sv: "module orig (input logic clk_i, input logic rst_ni, \
             input logic en_i, input logic [7:0] d_i, \
             output logic [7:0] q_o);\n\
             logic [8:0] count_q;\n\
             always_ff @(posedge clk_i or negedge rst_ni) begin\n\
             if (!rst_ni) begin\n count_q <= 9'b0;\n end else if (en_i) begin\n \
             count_q <= count_q + {1'b0, d_i};\n end\n end\n\
             assign q_o = count_q[7:0];\nendmodule\n"
            .into(),
        clock_port: "clk_i".into(),
        reset_port: "rst_ni".into(),
        reset_active_low: true,
    };
    let ported = RegEquivSide {
        module: "ported".into(),
        sv: "module ported (input logic clk, input logic rst, \
             input logic en, input logic [7:0] d, \
             output logic [7:0] q_ret);\n\
             logic [7:0] q_q;\n logic ext_q;\n logic sticky_q;\n\
             always_ff @(posedge clk or posedge rst) begin\n\
             if (rst) begin\n q_q <= 8'b0;\n ext_q <= 1'b0;\n sticky_q <= 1'b0;\n\
             end else if (en) begin\n q_q <= q_q + d;\n end\n end\n\
             assign q_ret = q_q;\nendmodule\n"
            .into(),
        clock_port: "clk".into(),
        reset_port: "rst".into(),
        reset_active_low: false,
    };
    let map = RegEquivMap {
        inputs: vec![("en".into(), 1), ("d".into(), 8)],
        wires: vec![("a_q".into(), 8), ("b_q".into(), 8)],
        a_conns: vec![
            ("en_i".into(), "en".into()),
            ("d_i".into(), "d".into()),
            ("q_o".into(), "a_q".into()),
        ],
        b_conns: vec![
            ("en".into(), "en".into()),
            ("d".into(), "d".into()),
            ("q_ret".into(), "b_q".into()),
        ],
        registers: vec![
            RegPair::new("q", "count_q[7:0]", "q_q", 8),
            RegPair::new("ext", "count_q[8]", "ext_q", 1),
        ],
        outputs: vec![IoPair {
            origin: "q_o".into(),
            a_expr: "a_q".into(),
            b_expr: "b_q".into(),
            width: 8,
        }],
        exclude_b: vec![("sticky_q".into(), "dead unselected bit".into())],
        ..Default::default()
    };
    let miter = emit_reg_equiv_miter(&orig, &ported, &map, Some("q")).unwrap();
    assert!(miter.sv.contains("assert (map_q)"));
    assert!(miter.sv.contains("__reg_equiv_obs_count_q"));
    check_slice_coverage(&map, &["q", "ext", "io"]).unwrap();

    // Hard-case map data from the guide snippet.
    let hard = vec![
        RegPair::new("acc", "acc_q", "{hi_q, lo_q}", 9), // split/merged
        RegPair::new("state", "bin_q", "onehot_q", 2)
            .relation(4, "$b == (4'b0001 << $a)"), // encoding
        RegPair::new("q", "q_q", "q_q", 8).phase(1), // b lags a 1 cycle
        RegPair::new("mem", "mem", "{bank1, bank0}", 16).init_assumed(), // unreset memory
    ];
    assert_eq!(hard[1].b_width, Some(4));
    assert_eq!(hard[2].phase, 1);
    assert!(hard[3].init_assumed);
    // Phase + memory emission over tiny sides: $past in
    // the clocked block, flattened memory observation.
    let side = |module: &str, sv: &str| RegEquivSide {
        module: module.into(),
        sv: sv.into(),
        clock_port: "clk".into(),
        reset_port: "rst".into(),
        reset_active_low: false,
    };
    let a = side(
        "ha",
        "module ha (input logic clk, input logic rst, input logic [7:0] d);\n\
         logic [7:0] q_q;\n logic [1:0] mem [0:7];\n\
         always_ff @(posedge clk) begin\n q_q <= d;\n mem[0] <= d[1:0];\n end\nendmodule\n",
    );
    let b = side(
        "hb",
        "module hb (input logic clk, input logic rst, input logic [7:0] d);\n\
         logic [7:0] stage_q;\n logic [7:0] q_q;\n\
         logic [1:0] bank0 [0:3];\n logic [1:0] bank1 [0:3];\n\
         always_ff @(posedge clk) begin\n stage_q <= d;\n q_q <= stage_q;\n\
         bank0[0] <= d[1:0];\n bank1[0] <= d[1:0];\n end\nendmodule\n",
    );
    let map = RegEquivMap {
        inputs: vec![("d".into(), 8)],
        a_conns: vec![("d".into(), "d".into())],
        b_conns: vec![("d".into(), "d".into())],
        registers: vec![
            RegPair::new("stage", "q_q", "stage_q", 8),
            RegPair::new("q", "q_q", "q_q", 8).phase(1),
            RegPair::new("mem", "mem", "{bank1, bank0}", 16).init_assumed(),
        ],
        io_phase: 1,
        ..Default::default()
    };
    let miter = emit_reg_equiv_miter(&a, &b, &map, None).unwrap();
    assert!(miter.sv.contains("$past(obs_a_q_q, 1)"), "{}", miter.sv);
    assert!(miter.sv.contains("assign __reg_equiv_obs_mem = {mem[7]"));
    assert!(miter.notes.iter().any(|n| n.contains("init_assumed")));
}

#[test]
fn guide_spec_refined_example() {
    // docs/FORMAL_GUIDE.md "Dependent (refinement) types".
    use ratchet_formal::contract::{lower_contract_expr, ContractCensus};
    use ratchet_formal::spec::parse_specs;
    let src = r#"
        #[spec(datatype)]
        pub enum List { Nil, Cons(u32, Box<List>) }
        #[spec(recursive)]
        pub fn len(xs: List) -> u32 {
            match xs {
                List::Nil => 0,
                List::Cons(_, t) => 1 + len(*t),
            }
        }
        #[spec(invariant = "len(self) == N && N <= 1024")]
        pub struct Queue<const N: u32>(pub List);
        #[spec(invariant = "self < 1024")]
        pub struct Small(pub u32);
        #[spec]
        pub fn empty() -> Queue<0> { List::Nil }
        #[spec]
        pub fn push(n: Small, x: u32, q: Queue<n>) -> Queue<{n + 1}> {
            List::Cons(x, Box::new(q))
        }
        #[spec]
        pub fn pop(n: Small, q: Queue<{n + 1}>) -> Queue<n> {
            match q {
                List::Nil => List::Nil,
                List::Cons(_, t) => *t,
            }
        }
    "#;
    let file: syn::File = syn::parse_str(src).unwrap();
    let specs = parse_specs(&[file]).unwrap();
    assert!(specs.refined_type("Queue").is_some());
    let census = ContractCensus { specs, ..Default::default() };
    let expr: syn::Expr =
        syn::parse_str("len(pop(0, push(0, 7, empty()))) == 0").unwrap();
    let (_pred, _defs, _used, obligations, _dts) =
        lower_contract_expr(&expr, &census, true, "guide").unwrap();
    // Return well-typedness obligations plus Small index
    // obligations; Queue arguments are by construction.
    assert!(!obligations.is_empty());
}

#[test]
fn guide_buchi_examples() {
    // docs/FORMAL_GUIDE.md "Full LTL (liveness)":
    // Büchi product snippet, over the gated reload
    // counter (grant = count == 0, decrement/reload
    // only on en ticks).
    use ratchet_formal::buchi::{
        buchi_automaton, find_lasso_counterexample, prove_ltl_buchi,
        LassoVerdict, BUCHI_STATE_VAR,
    };
    use ratchet_formal::prop::Prop;
    if !solver_gate("guide_buchi_examples") {
        return;
    }
    let count = Expr::int_var("count");
    let step = Expr::ite(
        Expr::eq(count.clone(), Expr::int(0)),
        Expr::int(3),
        Expr::sub(count.clone(), Expr::int(1)),
    );
    let next = Expr::ite(
        Expr::eq(Expr::int_var("en"), Expr::int(1)),
        step,
        count.clone(),
    );
    let mut leaves = BTreeMap::new();
    leaves.insert(
        "grant".to_string(),
        Expr::eq(count.clone(), Expr::int(0)),
    );
    leaves.insert(
        "en".to_string(),
        Expr::eq(Expr::int_var("en"), Expr::int(1)),
    );
    let ts = TransitionSystem {
        name: "gated-counter".into(),
        state: vec![Var {
            name: "count".into(),
            sort: Sort::Int,
        }],
        inputs: vec![Var {
            name: "en".into(),
            sort: Sort::Int,
        }],
        init: vec![("count".into(), Expr::int(3))],
        step: vec![],
        constraints: vec![],
        next_state: vec![("count".into(), next)],
        post_commit: vec![],
        outputs: vec![],
        leaves,
        obligations: vec![],
        auto_invariant: None,
        schedule: vec![],
        assumptions: vec![],
        shapes: vec![],
    };
    let gf = |name: &str| {
        Prop::StrongAlways(Box::new(Prop::StrongEventually(Box::new(
            Prop::leaf(name),
        ))))
    };
    let prop = gf("grant");
    let gf_en = gf("en");
    let fairness = vec![("fair: GF en".to_string(), gf_en)];
    let aut = buchi_automaton(&prop, &fairness).unwrap();
    let inv = Expr::and(vec![
        Expr::uge(Expr::int_var("count"), Expr::int(0)),
        Expr::ule(Expr::int_var("count"), Expr::int(3)),
        Expr::uge(Expr::int_var(BUCHI_STATE_VAR), Expr::int(0)),
        Expr::ult(
            Expr::int_var(BUCHI_STATE_VAR),
            Expr::int(aut.states.len() as i128),
        ),
    ]);
    // Product potential: constant 4 before the automaton
    // commits to G !grant, then the countdown.
    let mut potential = Expr::int(4);
    for (i, state) in aut.states.iter().enumerate() {
        if state.formulas.iter().any(|f| f == "(false R !atom0)") {
            potential = Expr::ite(
                Expr::eq(
                    Expr::int_var(BUCHI_STATE_VAR),
                    Expr::int(i as i128),
                ),
                Expr::int_var("count"),
                potential,
            );
        }
    }
    let ranks = vec![potential];
    let proof =
        prove_ltl_buchi(&ts, &prop, &fairness, &inv, &ranks).unwrap();
    assert!(proof.proven(), "{}", proof.summary());
    let lasso =
        find_lasso_counterexample(&ts, &prop, &fairness, 8).unwrap();
    assert!(matches!(
        lasso.verdict,
        LassoVerdict::NoLassoWithinBound
    ));
}

#[test]
fn guide_rank_synthesis_example() {
    // docs/FORMAL_GUIDE.md "Full LTL (liveness)": rank
    // synthesis snippet, over the gated reload counter
    // (decrement/reload only on en ticks).
    use ratchet_formal::buchi::{buchi_automaton, BUCHI_STATE_VAR};
    use ratchet_formal::prop::Prop;
    use ratchet_formal::rank::{
        synthesize_buchi_rank, synthesize_buchi_rank_lexicographic,
        synthesize_eventually_rank, synthesize_eventually_rank_lexicographic,
        RankOptions,
    };
    if !solver_gate("guide_rank_synthesis_example") {
        return;
    }
    let count = Expr::int_var("count");
    let step = Expr::ite(
        Expr::eq(count.clone(), Expr::int(0)),
        Expr::int(3),
        Expr::sub(count.clone(), Expr::int(1)),
    );
    let next = Expr::ite(
        Expr::eq(Expr::int_var("en"), Expr::int(1)),
        step,
        count.clone(),
    );
    let mut leaves = BTreeMap::new();
    leaves.insert(
        "grant".to_string(),
        Expr::eq(count.clone(), Expr::int(0)),
    );
    leaves.insert(
        "en".to_string(),
        Expr::eq(Expr::int_var("en"), Expr::int(1)),
    );
    let ts = TransitionSystem {
        name: "gated-counter".into(),
        state: vec![Var {
            name: "count".into(),
            sort: Sort::Int,
        }],
        inputs: vec![Var {
            name: "en".into(),
            sort: Sort::Int,
        }],
        init: vec![("count".into(), Expr::int(3))],
        step: vec![],
        constraints: vec![],
        next_state: vec![("count".into(), next)],
        post_commit: vec![],
        outputs: vec![],
        leaves,
        obligations: vec![],
        auto_invariant: None,
        schedule: vec![],
        assumptions: vec![],
        shapes: vec![],
    };
    let inv = Expr::and(vec![
        Expr::uge(Expr::int_var("count"), Expr::int(0)),
        Expr::ule(Expr::int_var("count"), Expr::int(3)),
    ]);
    let goal = Expr::eq(Expr::int_var("count"), Expr::int(0));
    let fair = Expr::eq(Expr::int_var("en"), Expr::int(1));
    let synth = synthesize_eventually_rank(
        &ts,
        &inv,
        &goal,
        &fair,
        Some("fair: en"),
        &RankOptions::default(),
    )
    .unwrap();
    assert!(synth.proven(), "{}", synth.summary());
    let gf = |name: &str| {
        Prop::StrongAlways(Box::new(Prop::StrongEventually(Box::new(
            Prop::leaf(name),
        ))))
    };
    let prop = gf("grant");
    let fairness = vec![("fair: GF en".to_string(), gf("en"))];
    let aut = buchi_automaton(&prop, &fairness).unwrap();
    let inv = Expr::and(vec![
        inv,
        Expr::uge(Expr::int_var(BUCHI_STATE_VAR), Expr::int(0)),
        Expr::ult(
            Expr::int_var(BUCHI_STATE_VAR),
            Expr::int(aut.states.len() as i128),
        ),
    ]);
    let synth =
        synthesize_buchi_rank(&ts, &prop, &fairness, &inv, &RankOptions::default())
            .unwrap();
    assert!(synth.proven(), "{}", synth.summary());
    // Lexicographic tuple route over the same fixture
    // (the unbounded-reload shape it exists for is
    // gated in tests/rank_lexicographic.rs).
    let goal = Expr::eq(Expr::int_var("count"), Expr::int(0));
    let inv_scalar = Expr::and(vec![
        Expr::uge(Expr::int_var("count"), Expr::int(0)),
        Expr::ule(Expr::int_var("count"), Expr::int(3)),
    ]);
    let synth = synthesize_eventually_rank_lexicographic(
        &ts,
        &inv_scalar,
        &goal,
        &fair,
        Some("fair: en"),
        2,
        &RankOptions::default(),
    )
    .unwrap();
    assert!(synth.proven(), "{}", synth.summary());
    assert_eq!(synth.ranks.len(), 2);
    let synth = synthesize_buchi_rank_lexicographic(
        &ts,
        &prop,
        &fairness,
        &inv,
        2,
        &RankOptions::default(),
    )
    .unwrap();
    assert!(synth.proven(), "{}", synth.summary());
    assert_eq!(synth.ranks.len(), 2);
}

#[test]
fn guide_reg_manifest_example() {
    // docs/FORMAL_GUIDE.md "Register-mapped two-design
    // equivalence (SV<->SV)", manifest paragraph.
    use ratchet_formal::corpus::{corpus_config, stdlib_sources, STDLIB_CORPUS};
    use ratchet_formal::reg_equiv::{map_from_manifests, RegEquivMap, RegManifest};
    use ratchet_formal::sv::emit_config_for;
    use ratchet_sv::{emit, SourceFile};
    let entry = STDLIB_CORPUS.iter().find(|e| e.name == "CounterCL").unwrap();
    let sources: Vec<SourceFile> = stdlib_sources(entry.file)
        .into_iter()
        .enumerate()
        .map(|(i, t)| SourceFile::new(&format!("src{i}.rs"), t))
        .collect();
    let emitted = emit(&sources, &emit_config_for(&corpus_config("CounterCL"))).unwrap();
    let mut ported_manifest = RegManifest::from_emitted(&emitted);
    ported_manifest
        .excluded_origins
        .push(("sticky".into(), "dead unselected bit".into()));
    ported_manifest.check_census(&emitted.sv).unwrap();
    let json = ported_manifest.to_json(); // ratchet.reg-manifest/1
    assert!(json.contains("ratchet.reg-manifest/1"));
    let original_sv = "module orig (input logic clk_i, input logic rst_ni);\n\
        logic [8:0] count_q;\n\
        always_ff @(posedge clk_i or negedge rst_ni) begin\n\
        if (!rst_ni) begin\n count_q <= 9'b0;\n end\n end\nendmodule\n";
    let original_json = r#"{
      "schema": "ratchet.reg-manifest/1", "design": "orig", "module": "orig",
      "clock": "clk_i", "reset": "rst_ni", "reset_active_low": true,
      "registers": [
        {"origin": "q", "expr": "count_q[7:0]", "width": 8, "cond": null, "uninit": false},
        {"origin": "ext", "expr": "count_q[8]", "width": 1, "cond": null, "uninit": false},
        {"origin": "req.valid", "expr": "1'b0", "width": 1, "cond": null, "uninit": false},
        {"origin": "req.payload.clr", "expr": "1'b0", "width": 1, "cond": null, "uninit": false},
        {"origin": "req.payload.en", "expr": "1'b0", "width": 1, "cond": null, "uninit": false},
        {"origin": "req.payload.load", "expr": "1'b0", "width": 1, "cond": null, "uninit": false},
        {"origin": "req.payload.down", "expr": "1'b0", "width": 1, "cond": null, "uninit": false},
        {"origin": "req.payload.d", "expr": "8'b0", "width": 8, "cond": null, "uninit": false}
      ],
      "exclusions": [], "excluded_origins": []
    }"#;
    let original_manifest = RegManifest::from_json(original_json).unwrap();
    original_manifest.check_census(original_sv).unwrap();
    let template = RegEquivMap::default();
    let map = map_from_manifests(&original_manifest, &ported_manifest, template).unwrap();
    assert_eq!(map.registers.len(), 8);
    assert_eq!(map.exclude_b[0].0, "sticky_q");
}

#[test]
fn guide_reg_hierarchy_example() {
    // docs/FORMAL_GUIDE.md "Register-mapped two-design
    // equivalence (SV<->SV)", hierarchy paragraph.
    use ratchet_formal::corpus::{corpus_config, stdlib_sources, STDLIB_CORPUS};
    use ratchet_formal::reg_equiv::RegManifest;
    use ratchet_formal::sv::emit_config_for;
    use ratchet_sv::{emit_design, DesignConfig, SourceFile};
    let entry = STDLIB_CORPUS
        .iter()
        .find(|e| e.name == "BufferValidReadyCL")
        .unwrap();
    let sources: Vec<SourceFile> = stdlib_sources(entry.file)
        .into_iter()
        .enumerate()
        .map(|(i, t)| SourceFile::new(&format!("src{i}.rs"), t))
        .collect();
    let mut design = DesignConfig::new("BufferValidReadyCL");
    design.top = emit_config_for(&corpus_config("BufferValidReadyCL"));
    let emitted_design = emit_design(&sources, &design).unwrap();
    let design_manifest = RegManifest::from_emitted_design(&emitted_design).unwrap();
    design_manifest.check_census(&emitted_design.sv).unwrap();
    let design_json = design_manifest.to_json(); // ratchet.reg-manifest/2
    assert!(design_json.contains("ratchet.reg-manifest/2"));
    assert_eq!(design_manifest.instances.len(), 3);
    assert_eq!(
        design_manifest.registers[1].expr,
        "pipe_valid.out_payload_q"
    );
}

#[test]
fn guide_vacuity_example() {
    // docs/FORMAL_GUIDE.md SVA vacuity paragraph:
    // whole-block check modulo assume, automatic covers.
    use ratchet_formal::vacuity::{check_vacuity_block, vacuity_covers};
    if !solver_gate("guide_vacuity_example") {
        return;
    }
    let mut leaves = BTreeMap::new();
    for (name, var) in [("req", "req"), ("grant", "grant_q"), ("reset", "reset")] {
        leaves.insert(
            name.to_string(),
            Expr::eq(Expr::int_var(var), Expr::int(1)),
        );
    }
    let ts = TransitionSystem {
        name: "guide-vacuity".into(),
        state: vec![Var {
            name: "grant_q".into(),
            sort: Sort::Int,
        }],
        inputs: ["req", "reset"]
            .iter()
            .map(|n| Var {
                name: n.to_string(),
                sort: Sort::Int,
            })
            .collect(),
        init: vec![("grant_q".into(), Expr::int(0))],
        step: vec![],
        constraints: vec![],
        next_state: vec![("grant_q".into(), Expr::int_var("req"))],
        post_commit: vec![],
        outputs: vec![],
        leaves,
        obligations: vec![],
        auto_invariant: None,
        schedule: vec![],
        assumptions: vec![],
        shapes: vec![],
    };
    let props = ratchet::sva! {
        census(req, grant, reset);
        no_reset: assume property (@(posedge clk) !reset);
        resp: assert property (@(posedge clk) req |=> grant);
    };
    let reports = check_vacuity_block(&ts, &props, 8).unwrap();
    assert!(reports.iter().all(|r| r.non_vacuous()));
    let covers = vacuity_covers(&props[1]);
    assert_eq!(covers.len(), 1);
    assert_eq!(
        covers[0].name.as_deref(),
        Some("resp.vacuity.prop.antecedent")
    );
}

#[test]
fn guide_ic3_example() {
    // docs/FORMAL_GUIDE.md "Safety by IC3/PDR":
    // phase/count machine, count <= 2 true but not
    // inductive; IC3 discovers the strengthening.
    use ratchet_formal::ic3::prove_safety_ic3;
    if !solver_gate("guide_ic3_example") {
        return;
    }
    let phase = Expr::bool_var("phase");
    let count = Expr::int_var("count");
    let en = Expr::bool_var("en");
    let ts = TransitionSystem {
        name: "guide-ic3".into(),
        state: vec![
            Var {
                name: "phase".into(),
                sort: Sort::Bool,
            },
            Var {
                name: "count".into(),
                sort: Sort::Int,
            },
        ],
        inputs: vec![Var {
            name: "en".into(),
            sort: Sort::Bool,
        }],
        init: vec![
            ("phase".into(), Expr::Bool(false)),
            ("count".into(), Expr::int(0)),
        ],
        step: vec![],
        constraints: vec![],
        next_state: vec![
            (
                "phase".into(),
                Expr::ite(en.clone(), phase.clone().not(), phase.clone()),
            ),
            (
                "count".into(),
                Expr::ite(
                    en,
                    Expr::ite(
                        phase.not(),
                        Expr::add(count.clone(), Expr::int(1)),
                        Expr::ite(
                            Expr::uge(count.clone(), Expr::int(2)),
                            Expr::int(0),
                            count,
                        ),
                    ),
                    Expr::int_var("count"),
                ),
            ),
        ],
        post_commit: vec![],
        outputs: vec![],
        leaves: BTreeMap::new(),
        obligations: vec![],
        auto_invariant: None,
        schedule: vec![],
        assumptions: vec![],
        shapes: vec![],
    };
    let bad = Expr::ugt(Expr::int_var("count"), Expr::int(2));
    let report = prove_safety_ic3(&ts, &bad).unwrap();
    assert!(report.proven(), "{}", report.summary());
    // Relational derivation supplied constant-bound
    // predicates over the numeric cone (count).
    assert!(
        !report.relational_predicates.is_empty(),
        "derived relational predicates expected: {:?}",
        report.seed_notes
    );
    let invariant = report.invariant.expect("discovered invariant");
    let excluded: BTreeMap<String, u128> =
        BTreeMap::from([("phase".into(), 0), ("count".into(), 2)]);
    assert_eq!(invariant.eval(&excluded), 0);
}

#[test]
fn guide_cegar_example() {
    // docs/FORMAL_GUIDE.md "CEGAR slicing automation":
    // phase/count machine plus junk noise state; the
    // first abstraction tracks only count, refinement
    // adds phase, noise is never tracked.
    use ratchet_formal::cegar::prove_safety_cegar;
    if !solver_gate("guide_cegar_example") {
        return;
    }
    let phase = Expr::bool_var("phase");
    let count = Expr::int_var("count");
    let en = Expr::bool_var("en");
    let ts = TransitionSystem {
        name: "guide-cegar".into(),
        state: vec![
            Var { name: "phase".into(), sort: Sort::Bool },
            Var { name: "count".into(), sort: Sort::Int },
            Var { name: "noise".into(), sort: Sort::Int },
        ],
        inputs: vec![Var { name: "en".into(), sort: Sort::Bool }],
        init: vec![
            ("phase".into(), Expr::Bool(false)),
            ("count".into(), Expr::int(0)),
            ("noise".into(), Expr::int(7)),
        ],
        step: vec![],
        constraints: vec![],
        next_state: vec![
            (
                "phase".into(),
                Expr::ite(en.clone(), phase.clone().not(), phase.clone()),
            ),
            (
                "count".into(),
                Expr::ite(
                    en,
                    Expr::ite(
                        phase.not(),
                        Expr::add(count.clone(), Expr::int(1)),
                        Expr::ite(
                            Expr::uge(count.clone(), Expr::int(2)),
                            Expr::int(0),
                            count,
                        ),
                    ),
                    Expr::int_var("count"),
                ),
            ),
            (
                "noise".into(),
                Expr::add(Expr::int_var("noise"), Expr::int(3)),
            ),
        ],
        post_commit: vec![],
        outputs: vec![],
        leaves: BTreeMap::new(),
        obligations: vec![],
        auto_invariant: None,
        schedule: vec![],
        assumptions: vec![],
        shapes: vec![],
    };
    let bad = Expr::ugt(Expr::int_var("count"), Expr::int(2));
    let report = prove_safety_cegar(&ts, &bad).unwrap();
    assert!(report.proven(), "{}", report.summary());
    assert!(report.refinements >= 1, "{}", report.summary());
    assert!(!report.tracked.iter().any(|n| n == "noise"));
}

#[test]
fn guide_mutation_example() {
    // docs/FORMAL_GUIDE.md formal mutation score paragraph:
    // bounded kill discharge, adjusted score summary.
    use ratchet_formal::mutation::check_mutation_score;
    if !solver_gate("guide_mutation_example") {
        return;
    }
    let mut leaves = BTreeMap::new();
    for (name, var) in [("req", "req"), ("grant", "grant_q"), ("reset", "reset")] {
        leaves.insert(
            name.to_string(),
            Expr::eq(Expr::int_var(var), Expr::int(1)),
        );
    }
    let ts = TransitionSystem {
        name: "guide-mutation".into(),
        state: vec![Var {
            name: "grant_q".into(),
            sort: Sort::Int,
        }],
        inputs: ["req", "reset"]
            .iter()
            .map(|n| Var {
                name: n.to_string(),
                sort: Sort::Int,
            })
            .collect(),
        init: vec![("grant_q".into(), Expr::int(0))],
        step: vec![],
        constraints: vec![],
        next_state: vec![("grant_q".into(), Expr::int_var("req"))],
        post_commit: vec![],
        outputs: vec![],
        leaves,
        obligations: vec![],
        auto_invariant: None,
        schedule: vec![],
        assumptions: vec![],
        shapes: vec![],
    };
    let props = ratchet::sva! {
        census(req, grant, reset);
        no_reset: assume property (@(posedge clk) !reset);
        resp: assert property (@(posedge clk) req |=> grant);
    };
    let report = check_mutation_score(&ts, &props, 8).unwrap();
    assert!(report.killed() > 0);
    assert!(report.summary().contains("mutation score"));
    assert_eq!(report.assumptions, vec!["no_reset".to_string()]);
}

#[test]
fn guide_fault_example() {
    // docs/FORMAL_GUIDE.md formal fault injection
    // paragraph: bounded campaign classification.
    use ratchet_formal::fault::check_fault_campaign;
    if !solver_gate("guide_fault_example") {
        return;
    }
    let mut leaves = BTreeMap::new();
    for (name, var) in [("req", "req"), ("grant", "grant_q")] {
        leaves.insert(name.to_string(), Expr::bool_var(var));
    }
    leaves.insert("count".to_string(), Expr::bv_var("count", 3));
    let ts = TransitionSystem {
        name: "guide-fault".into(),
        state: vec![
            Var { name: "count".into(), sort: Sort::Bv(3) },
            Var { name: "grant_q".into(), sort: Sort::Bool },
        ],
        inputs: vec![Var { name: "req".into(), sort: Sort::Bool }],
        init: vec![
            ("count".into(), Expr::bv(0, 3)),
            ("grant_q".into(), Expr::Bool(false)),
        ],
        step: vec![],
        constraints: vec![],
        next_state: vec![
            (
                "count".into(),
                Expr::add(Expr::bv_var("count", 3), Expr::bv(1, 3)),
            ),
            ("grant_q".into(), Expr::bool_var("req")),
        ],
        post_commit: vec![],
        outputs: vec![],
        leaves,
        obligations: vec![],
        auto_invariant: None,
        schedule: vec![],
        assumptions: vec![],
        shapes: vec![],
    };
    let correctness = ratchet::sva! {
        census(req, grant, count);
        resp: assert property (@(posedge clk) req |=> grant);
        bound: assert property (@(posedge clk) count <= 7);
    };
    let detection = ratchet::sva! {
        census(req, grant, count);
        over: assert property (@(posedge clk) count > 3);
    };
    let report = check_fault_campaign(&ts, &correctness, &detection, 4).unwrap();
    assert!(report.silent() > 0, "{}", report.render());
    assert!(report.detected() > 0, "{}", report.render());
    assert!(report.summary().contains("fault campaign"));
}

#[test]
fn guide_mutation_unbounded_example() {
    // docs/FORMAL_GUIDE.md unbounded mutation paragraph:
    // all-lengths kill discharge by IC3.
    use ratchet_formal::ic3::Ic3Options;
    use ratchet_formal::mutation::{
        check_mutation_score_unbounded_with, MutationKind, MutationOptions, MutationSiteKind,
    };
    if !solver_gate("guide_mutation_unbounded_example") {
        return;
    }
    let mut leaves = BTreeMap::new();
    for (name, var) in [("req", "req"), ("grant", "grant_q")] {
        leaves.insert(
            name.to_string(),
            Expr::eq(Expr::int_var(var), Expr::int(1)),
        );
    }
    let ts = TransitionSystem {
        name: "guide-mutation-unbounded".into(),
        state: vec![Var {
            name: "grant_q".into(),
            sort: Sort::Int,
        }],
        inputs: vec![Var {
            name: "req".into(),
            sort: Sort::Int,
        }],
        init: vec![("grant_q".into(), Expr::int(0))],
        step: vec![],
        constraints: vec![],
        next_state: vec![("grant_q".into(), Expr::int_var("req"))],
        post_commit: vec![],
        outputs: vec![],
        leaves,
        obligations: vec![],
        auto_invariant: None,
        schedule: vec![],
        assumptions: vec![],
        shapes: vec![],
    };
    let props = ratchet::sva! {
        census(req, grant);
        resp: assert property (@(posedge clk) req |=> grant);
    };
    // Guide snippet is the plain call; the test caps the
    // mutant set for suite time.
    let report = check_mutation_score_unbounded_with(
        &ts,
        &props,
        &MutationOptions {
            kinds: vec![MutationKind::StuckAtZero],
            sites: vec![MutationSiteKind::NextState],
            ..Default::default()
        },
        &Ic3Options::default(),
    )
    .unwrap();
    assert!(report.killed() > 0, "{}", report.render());
    assert!(report.summary().contains("unbounded mutation score"));
}

#[test]
fn guide_fault_unbounded_example() {
    // docs/FORMAL_GUIDE.md unbounded fault paragraph:
    // any-cycle transient injection, all-lengths
    // classification. Count saturates at 3 so detection
    // never fires unfaulted; dead_q flips are masked.
    use ratchet_formal::fault::{
        check_fault_campaign_unbounded_with, FaultKind, FaultOptions, FaultSiteKind,
    };
    use ratchet_formal::ic3::Ic3Options;
    if !solver_gate("guide_fault_unbounded_example") {
        return;
    }
    let mut leaves = BTreeMap::new();
    for (name, var) in [("req", "req"), ("grant", "grant_q")] {
        leaves.insert(name.to_string(), Expr::bool_var(var));
    }
    leaves.insert("count".to_string(), Expr::bv_var("count", 3));
    let ts = TransitionSystem {
        name: "guide-fault-unbounded".into(),
        state: vec![
            Var { name: "count".into(), sort: Sort::Bv(3) },
            Var { name: "grant_q".into(), sort: Sort::Bool },
            Var { name: "dead_q".into(), sort: Sort::Bv(2) },
        ],
        inputs: vec![Var { name: "req".into(), sort: Sort::Bool }],
        init: vec![
            ("count".into(), Expr::bv(0, 3)),
            ("grant_q".into(), Expr::Bool(false)),
            ("dead_q".into(), Expr::bv(0, 2)),
        ],
        step: vec![],
        constraints: vec![],
        next_state: vec![
            (
                "count".into(),
                Expr::ite(
                    Expr::ult(Expr::bv_var("count", 3), Expr::bv(3, 3)),
                    Expr::add(Expr::bv_var("count", 3), Expr::bv(1, 3)),
                    Expr::bv_var("count", 3),
                ),
            ),
            ("grant_q".into(), Expr::bool_var("req")),
            ("dead_q".into(), Expr::bv(0, 2)),
        ],
        post_commit: vec![],
        outputs: vec![],
        leaves,
        obligations: vec![],
        auto_invariant: None,
        schedule: vec![],
        assumptions: vec![],
        shapes: vec![],
    };
    let correctness = ratchet::sva! {
        census(req, grant, count);
        resp: assert property (@(posedge clk) req |=> grant);
    };
    let detection = ratchet::sva! {
        census(req, grant, count);
        over: assert property (@(posedge clk) count > 3);
    };
    // Guide snippet is the plain call; the test caps the
    // fault set for suite time.
    let report = check_fault_campaign_unbounded_with(
        &ts,
        &correctness,
        &detection,
        &FaultOptions {
            kinds: vec![FaultKind::TransientStateFlip],
            sites: vec![FaultSiteKind::State],
            ..Default::default()
        },
        &Ic3Options::default(),
    )
    .unwrap();
    assert!(report.masked() > 0, "{}", report.render());
    assert!(report.summary().contains("unbounded fault campaign"));
}

#[test]
fn guide_multi_bit_higher_order_example() {
    // docs/FORMAL_GUIDE.md multi-bit / higher-order
    // paragraph: generation widenings, capped.
    use ratchet_formal::fault::{generate_faults, FaultOptions};
    use ratchet_formal::mutation::{generate_mutants, MutationOptions};
    let mut leaves = BTreeMap::new();
    leaves.insert("grant".to_string(), Expr::bool_var("grant_q"));
    let ts = TransitionSystem {
        name: "guide-multi-bit-higher-order".into(),
        state: vec![
            Var { name: "count".into(), sort: Sort::Bv(3) },
            Var { name: "grant_q".into(), sort: Sort::Bool },
        ],
        inputs: vec![Var { name: "req".into(), sort: Sort::Bool }],
        init: vec![
            ("count".into(), Expr::bv(0, 3)),
            ("grant_q".into(), Expr::Bool(false)),
        ],
        step: vec![],
        constraints: vec![],
        next_state: vec![
            ("count".into(), Expr::add(Expr::bv_var("count", 3), Expr::bv(1, 3))),
            ("grant_q".into(), Expr::bool_var("req")),
        ],
        post_commit: vec![],
        outputs: vec![("count_out".into(), Expr::bv_var("count", 3))],
        leaves,
        obligations: vec![],
        auto_invariant: None,
        schedule: vec![],
        assumptions: vec![],
        shapes: vec![],
    };
    let faults = generate_faults(&ts, &FaultOptions {
        max_bits: 2, max_faults: Some(64), ..Default::default()
    });
    assert!(faults.iter().any(|f| f.bit_sites.len() == 2));
    let mutants = generate_mutants(&ts, &MutationOptions {
        order: 2, max_mutants: Some(64), ..Default::default()
    });
    assert!(!mutants.is_empty());
    assert!(mutants.iter().all(|m| m.order == 2));
}

#[test]
fn guide_protocol_example() {
    // docs/FORMAL_GUIDE.md protocol packs paragraph.
    use ratchet_formal::protocol::{ready_valid, ReadyValid};
    let pack = ready_valid(&ReadyValid {
        prefix: "in".into(), valid: "in_valid".into(),
        ready: "in_ready".into(), data: Some("in_data".into()),
        reset: Some("reset".into()), ..Default::default()
    }).unwrap();
    assert!(pack.names().contains(&"in.data_stable_until_ready".to_string()));
    assert_eq!(pack.covers().len(), 2);
    assert!(pack.assumptions().is_empty(), "liveness never silently assumed");
}

#[test]
fn guide_throughput_example() {
    // docs/FORMAL_GUIDE.md throughput bounds paragraph:
    // grant toggles every cycle, so at least 1 grant
    // in every 2-cycle window with pending held
    // throughout, proven all lengths + bounded.
    use ratchet_formal::throughput::{
        check_throughput_bmc, prove_throughput, ThroughputBmcVerdict, ThroughputBound,
    };
    if !solver_gate("guide_throughput_example") {
        return;
    }
    let ts = TransitionSystem {
        name: "guide-throughput".into(),
        state: vec![Var { name: "grant_q".into(), sort: Sort::Bool }],
        inputs: vec![Var { name: "pending".into(), sort: Sort::Bool }],
        init: vec![("grant_q".into(), Expr::Bool(false))],
        step: vec![],
        constraints: vec![],
        next_state: vec![("grant_q".into(), Expr::bool_var("grant_q").not())],
        post_commit: vec![],
        outputs: vec![],
        leaves: BTreeMap::from([("grant".into(), Expr::bool_var("grant_q"))]),
        obligations: vec![],
        auto_invariant: None,
        schedule: vec![],
        assumptions: vec![],
        shapes: vec![],
    };
    let bound = ThroughputBound::at_least_leaf(
        &ts, "svc", "grant", Some("pending"), 1, 2).unwrap();
    let report = prove_throughput(&ts, &bound).unwrap();
    assert!(report.proven(), "{}", report.summary());
    assert_eq!(report.vacuous, Some(false));
    let bounded = check_throughput_bmc(&ts, &bound, 8).unwrap();
    assert!(matches!(
        bounded.verdict,
        ThroughputBmcVerdict::NoViolationWithinBound
    ));
}

#[test]
fn guide_code_coverage_example() {
    // docs/FORMAL_GUIDE.md code coverage paragraph.
    use ratchet_formal::code_coverage::{CodeCoverage, CodeCoverageKind};
    let ts = TransitionSystem {
        name: "guide-code-coverage".into(),
        state: vec![Var { name: "count".into(), sort: Sort::Bv(3) }],
        inputs: vec![Var { name: "en".into(), sort: Sort::Bool }],
        init: vec![("count".into(), Expr::bv(0, 3))],
        step: vec![],
        constraints: vec![],
        next_state: vec![(
            "count".into(),
            Expr::ite(
                Expr::bool_var("en"),
                Expr::add(Expr::bv_var("count", 3), Expr::bv(1, 3)),
                Expr::bv_var("count", 3),
            ),
        )],
        post_commit: vec![],
        outputs: vec![],
        leaves: BTreeMap::new(),
        obligations: vec![],
        auto_invariant: None,
        schedule: vec![],
        assumptions: vec![],
        shapes: vec![],
    };
    let input_rows = vec![
        BTreeMap::from([("en".to_string(), 1u128)]),
        BTreeMap::from([("en".to_string(), 0u128)]),
    ];
    let mut cc = CodeCoverage::new(ts).unwrap();
    cc.sample_trace(&input_rows).unwrap();
    let report = cc.report();
    assert_eq!(report.category(CodeCoverageKind::Branch), (2, 2));
    assert_eq!(report.category(CodeCoverageKind::Path), (2, 2));
    assert!(report.uncovered_paths().is_empty());
    assert!(report.to_json().contains("ratchet.code-coverage/1"));
    assert!(report.to_ucis_xml().contains("branchCoverage"));
    assert!(report.to_ucis_xml().contains("statementType=\"path\""));
}

#[test]
fn guide_mcdc_masking_example() {
    // docs/FORMAL_GUIDE.md code coverage paragraph,
    // mcdc-masking: coupled conditions x / y (y = !x in
    // every sampled row) show masking independence that
    // unique-cause over the same conditions cannot.
    use ratchet_formal::code_coverage::{CodeCoverage, CodeCoverageKind};
    let ts = TransitionSystem {
        name: "guide-mcdc-masking".into(),
        state: vec![],
        inputs: ["x", "b", "y", "e"]
            .iter()
            .map(|n| Var { name: (*n).into(), sort: Sort::Bool })
            .collect(),
        init: vec![],
        step: vec![],
        constraints: vec![],
        next_state: vec![],
        post_commit: vec![],
        outputs: vec![(
            "out".into(),
            Expr::or(vec![
                Expr::and(vec![Expr::bool_var("x"), Expr::bool_var("b")]),
                Expr::and(vec![Expr::bool_var("y"), Expr::bool_var("e")]),
            ]),
        )],
        leaves: BTreeMap::new(),
        obligations: vec![],
        auto_invariant: None,
        schedule: vec![],
        assumptions: vec![],
        shapes: vec![],
    };
    let row = |x: u128, b: u128, e: u128| {
        BTreeMap::from([
            ("x".to_string(), x),
            ("b".to_string(), b),
            ("y".to_string(), 1 - x),
            ("e".to_string(), e),
        ])
    };
    let mut cc = CodeCoverage::new(ts).unwrap();
    cc.sample_trace(&[row(1, 1, 0), row(0, 1, 0), row(1, 0, 1), row(0, 0, 1)])
        .unwrap();
    let report = cc.report();
    assert_eq!(report.category(CodeCoverageKind::McDcMasking), (4, 4));
    assert_eq!(cc.mcdc_masking_witnesses().len(), 4);
    assert!(report.to_json().contains("mcdcMaskingPatterns"));
}

#[test]
fn guide_source_span_example() {
    // docs/FORMAL_GUIDE.md source-span attribution paragraph.
    use ratchet_formal::code_coverage::CodeCoverage;
    use ratchet_formal::{encode, EncodeConfig};
    let src = r#"
use ratchet::{cl_component, cl_impl, Next, Pending};
#[cl_component]
pub struct GuideSpanCL {
    #[state(default = 0)]
    pub count: u64,
    #[next]
    pub count_next: Next<u64>,
    #[pending(vis = bypass)]
    pub req: Pending<bool>,
}
impl GuideSpanCL {
    pub fn construct() -> Self { Self::cl_new() }
}
#[cl_impl]
impl GuideSpanCL {
    #[callee(vis = bypass)]
    pub fn push(&mut self, v: bool) { self.req.set(v); }
    #[once]
    pub fn step(&mut self) {
        if self.req.valid() {
            self.count_next.set(self.count + 1);
            let _ = self.req.consume();
        }
    }
}
"#;
    let cfg = EncodeConfig::new("GuideSpanCL")
        .source_names(vec!["guide_span.rs".to_string()]);
    let enc = encode(&[src], &cfg).unwrap();
    let mut cc = CodeCoverage::from_encoded(&enc).unwrap();
    let input_rows: Vec<BTreeMap<String, u128>> = vec![enc
        .ts
        .inputs
        .iter()
        .map(|v| (v.name.clone(), 0))
        .collect()];
    cc.sample_trace(&input_rows).unwrap();
    let report = cc.report();
    assert!(!report.source_lines().is_empty());
    assert!(report
        .source_lines()
        .iter()
        .all(|l| l.source_name == "guide_span.rs"));
    assert!(report.to_json().contains("\"lines\":["));
}

#[test]
fn guide_coverage_closure_example() {
    // docs/FORMAL_GUIDE.md coverage closure paragraph:
    // phase/count machine, count 3 + illegal overflow
    // proven unreachable, reachable legs closable.
    use ratchet_formal::closure::check_coverage_closure;
    if !solver_gate("guide_coverage_closure_example") {
        return;
    }
    let phase = Expr::bool_var("phase");
    let count = Expr::int_var("count");
    let en = Expr::bool_var("en");
    let mut leaves = BTreeMap::new();
    leaves.insert("count".to_string(), Expr::int_var("count"));
    leaves.insert("en".to_string(), Expr::bool_var("en"));
    let ts = TransitionSystem {
        name: "guide-closure".into(),
        state: vec![
            Var { name: "phase".into(), sort: Sort::Bool },
            Var { name: "count".into(), sort: Sort::Int },
        ],
        inputs: vec![Var { name: "en".into(), sort: Sort::Bool }],
        init: vec![
            ("phase".into(), Expr::Bool(false)),
            ("count".into(), Expr::int(0)),
        ],
        step: vec![],
        constraints: vec![],
        next_state: vec![
            (
                "phase".into(),
                Expr::ite(en.clone(), phase.clone().not(), phase.clone()),
            ),
            (
                "count".into(),
                Expr::ite(
                    en,
                    Expr::ite(
                        phase.not(),
                        Expr::add(count.clone(), Expr::int(1)),
                        Expr::ite(
                            Expr::uge(count.clone(), Expr::int(2)),
                            Expr::int(0),
                            count,
                        ),
                    ),
                    Expr::int_var("count"),
                ),
            ),
        ],
        post_commit: vec![],
        outputs: vec![],
        leaves,
        obligations: vec![],
        auto_invariant: None,
        schedule: vec![],
        assumptions: vec![],
        shapes: vec![],
    };
    let mut g = Covergroup::new("cg");
    g.add_point(
        Coverpoint::new("count_cp", "count")
            .bins_split("cnt", 0, 3, 4)
            .illegal_bin(Bin::range("overflow", 4, 9)),
    )
    .expect("count_cp");
    g.add_point(
        Coverpoint::new("en_cp", "en")
            .bin(Bin::value("idle", 0))
            .bin(Bin::value("active", 1)),
    )
    .expect("en_cp");
    let report = check_coverage_closure(&ts, &g, 8).unwrap();
    println!("{}", report.summary());
    assert!(report.closable());
    assert!(!report.closed());
    assert_eq!(report.proven_unreachable(), 2);
}

#[test]
fn guide_info_flow_example() {
    // docs/FORMAL_GUIDE.md information-flow paragraph.
    use ratchet_formal::info_flow::{prove_info_flow_step, InfoFlowPolicy};
    if !solver_gate("guide_info_flow_example") {
        return;
    }
    let mut leaves = BTreeMap::new();
    leaves.insert(
        "grant".to_string(),
        Expr::eq(Expr::int_var("grant_q"), Expr::int(1)),
    );
    let ts = TransitionSystem {
        name: "guide-info-flow".into(),
        state: vec![
            Var { name: "key_q".into(), sort: Sort::Int },
            Var { name: "grant_q".into(), sort: Sort::Int },
        ],
        inputs: vec![
            Var { name: "key_in".into(), sort: Sort::Int },
            Var { name: "en".into(), sort: Sort::Int },
        ],
        init: vec![
            ("key_q".into(), Expr::int(0)),
            ("grant_q".into(), Expr::int(0)),
        ],
        step: vec![],
        constraints: vec![],
        next_state: vec![
            ("key_q".into(), Expr::int_var("key_in")),
            ("grant_q".into(), Expr::int_var("en")),
        ],
        post_commit: vec![],
        outputs: vec![],
        leaves,
        obligations: vec![],
        auto_invariant: None,
        schedule: vec![],
        assumptions: vec![],
        shapes: vec![],
    };
    let policy = InfoFlowPolicy::new(vec!["key_in".into()], vec!["grant".into()])
        .with_secret_state(vec!["key_q".into()]);
    let report = prove_info_flow_step(&ts, &policy).unwrap();
    assert!(report.proven(), "{}", report.summary());
}

#[test]
fn guide_parametric_example() {
    // docs/FORMAL_GUIDE.md "Parametric proofs, all N":
    // capacity counter proved for every N >= 1 at once.
    use ratchet_formal::parametric::{prove_safety_parametric, ParametricSystem};
    if !solver_gate("guide_parametric_example") {
        return;
    }
    let count = Expr::int_var("count");
    let n = Expr::int_var("N");
    let push = Expr::bool_var("push");
    let pop = Expr::bool_var("pop");
    let next = Expr::ite(
        Expr::and(vec![push, Expr::ult(count.clone(), n.clone())]),
        Expr::add(count.clone(), Expr::int(1)),
        Expr::ite(
            Expr::and(vec![pop, Expr::ugt(count.clone(), Expr::int(0))]),
            Expr::sub(count.clone(), Expr::int(1)),
            count,
        ),
    );
    let ts = TransitionSystem {
        name: "guide-capacity".into(),
        state: vec![Var { name: "count".into(), sort: Sort::Int }],
        inputs: vec![
            Var { name: "push".into(), sort: Sort::Bool },
            Var { name: "pop".into(), sort: Sort::Bool },
        ],
        init: vec![("count".into(), Expr::int(0))],
        step: vec![],
        constraints: vec![],
        next_state: vec![("count".into(), next)],
        post_commit: vec![],
        outputs: vec![],
        leaves: BTreeMap::new(),
        obligations: vec![],
        auto_invariant: None,
        schedule: vec![],
        assumptions: vec![],
        shapes: vec![],
    };
    let invariant = Expr::and(vec![
        Expr::uge(Expr::int_var("count"), Expr::int(0)),
        Expr::ule(Expr::int_var("count"), Expr::int_var("N")),
    ]);
    let bad = Expr::or(vec![
        Expr::ult(Expr::int_var("count"), Expr::int(0)),
        Expr::ugt(Expr::int_var("count"), Expr::int_var("N")),
    ]);
    let sys = ParametricSystem::new(ts, vec![Var {
        name: "N".into(), sort: Sort::Int,
    }], Expr::uge(Expr::int_var("N"), Expr::int(1))).unwrap();
    let report = prove_safety_parametric(&sys, &invariant, &bad).unwrap();
    assert!(report.proven(), "{}", report.summary());
    let inst = sys.instantiate(&BTreeMap::from([("N".to_string(), 4)])).unwrap();
    assert_eq!(inst.name, "guide-capacity[N=4]");
}

#[test]
fn guide_structural_example() {
    // docs/FORMAL_GUIDE.md "Structural proofs, all
    // family lengths": N slots with saturating age,
    // proved for every N >= 1 and LIMIT >= 0 at once.
    use ratchet_formal::structural::{
        prove_safety_structural, FamilyField, StructuralProperty, StructuralSystem,
    };
    if !solver_gate("guide_structural_example") {
        return;
    }
    let occ = Expr::bool_var("occ");
    let age = Expr::int_var("age");
    let limit = Expr::int_var("LIMIT");
    let fill = Expr::bool_var("fill");
    let drain = Expr::bool_var("drain");
    let sys = StructuralSystem::new(StructuralSystem {
        name: "slots".into(),
        size_param: "N".into(),
        second_size_param: None,
        params: vec![Var {
            name: "LIMIT".into(),
            sort: Sort::Int,
        }],
        domain: Expr::and(vec![
            Expr::uge(Expr::int_var("N"), Expr::int(1)),
            Expr::uge(limit.clone(), Expr::int(0)),
        ]),
        scalar_state: vec![],
        scalar_init: vec![],
        scalar_next: vec![],
        shared_inputs: vec![],
        family_inputs: vec![
            Var {
                name: "fill".into(),
                sort: Sort::Bool,
            },
            Var {
                name: "drain".into(),
                sort: Sort::Bool,
            },
        ],
        fields: vec![
            FamilyField {
                name: "occ".into(),
                sort: Sort::Bool,
                init: Expr::Bool(false),
                next: Expr::or(vec![
                    fill.clone(),
                    Expr::and(vec![occ.clone(), drain.clone().not()]),
                ]),
            },
            FamilyField {
                name: "age".into(),
                sort: Sort::Int,
                init: Expr::int(0),
                next: Expr::ite(
                    Expr::and(vec![occ, drain.not(), fill.not()]),
                    Expr::ite(
                        Expr::ult(age.clone(), limit.clone()),
                        Expr::add(age, Expr::int(1)),
                        limit,
                    ),
                    Expr::int(0),
                ),
            },
        ],
        scalar_constraints: vec![],
        cell_constraints: vec![],
        assumptions: vec![],
    })
    .unwrap();
    let prop = StructuralProperty::cell_only(
        Expr::and(vec![
            Expr::uge(Expr::int_var("age"), Expr::int(0)),
            Expr::ule(Expr::int_var("age"), Expr::int_var("LIMIT")),
            Expr::implies(
                Expr::bool_var("occ").not(),
                Expr::eq(Expr::int_var("age"), Expr::int(0)),
            ),
        ]),
        Expr::ugt(Expr::int_var("age"), Expr::int_var("LIMIT")),
    );
    let report = prove_safety_structural(&sys, &prop).unwrap();
    assert!(report.proven(), "{}", report.summary());
    let inst = sys
        .instantiate(&BTreeMap::from([
            ("N".to_string(), 8),
            ("LIMIT".to_string(), 3),
        ]))
        .unwrap();
    assert_eq!(inst.name, "slots[N=8, LIMIT=3]");
}

#[test]
fn guide_structural_neighbour_aggregate_example() {
    // docs/FORMAL_GUIDE.md "Structural proofs": a
    // neighbour pipeline (cell 0 takes the capped shared
    // input, every other cell its clamped @prev
    // neighbour) with an aggregate count invariant,
    // proved for every N >= 1 and LIMIT >= 0 at once.
    use ratchet_formal::structural::{
        prove_safety_structural, structural_count, structural_prev, FamilyField,
        StructuralProperty, StructuralSystem,
    };
    if !solver_gate("guide_structural_neighbour_aggregate_example") {
        return;
    }
    let limit = Expr::int_var("LIMIT");
    let pipeline = StructuralSystem::new(StructuralSystem {
        name: "pipeline".into(),
        size_param: "N".into(),
        second_size_param: None,
        params: vec![Var {
            name: "LIMIT".into(),
            sort: Sort::Int,
        }],
        domain: Expr::and(vec![
            Expr::uge(Expr::int_var("N"), Expr::int(1)),
            Expr::uge(limit.clone(), Expr::int(0)),
        ]),
        scalar_state: vec![],
        scalar_init: vec![],
        scalar_next: vec![],
        shared_inputs: vec![Var {
            name: "inp".into(),
            sort: Sort::Int,
        }],
        family_inputs: vec![Var {
            name: "fill".into(),
            sort: Sort::Bool,
        }],
        fields: vec![
            FamilyField {
                name: "val".into(),
                sort: Sort::Int,
                init: Expr::int(0),
                next: Expr::ite(
                    Expr::eq(Expr::int_var("i"), Expr::int(0)),
                    Expr::int_var("inp"),
                    structural_prev("val", Sort::Int),
                ),
            },
            FamilyField {
                name: "occ".into(),
                sort: Sort::Bool,
                init: Expr::Bool(false),
                next: Expr::bool_var("fill"),
            },
        ],
        scalar_constraints: vec![
            Expr::uge(Expr::int_var("inp"), Expr::int(0)),
            Expr::ule(Expr::int_var("inp"), limit),
        ],
        cell_constraints: vec![],
        assumptions: vec![],
    })
    .unwrap();
    let pipeline_prop = StructuralProperty {
        scalar_invariant: Expr::ule(structural_count("occ"), Expr::int_var("N")),
        cell_invariant: Expr::and(vec![
            Expr::uge(Expr::int_var("val"), Expr::int(0)),
            Expr::ule(Expr::int_var("val"), Expr::int_var("LIMIT")),
        ]),
        scalar_bad: Expr::ugt(structural_count("occ"), Expr::int_var("N")),
        cell_bad: Expr::ugt(Expr::int_var("val"), Expr::int_var("LIMIT")),
    };
    let report = prove_safety_structural(&pipeline, &pipeline_prop).unwrap();
    assert!(report.proven(), "{}", report.summary());
    let inst = pipeline
        .instantiate(&BTreeMap::from([
            ("N".to_string(), 4),
            ("LIMIT".to_string(), 3),
        ]))
        .unwrap();
    assert_eq!(inst.name, "pipeline[N=4, LIMIT=3]");
}

#[test]
fn guide_float_example() {
    // docs/FORMAL_GUIDE.md "Floating point": addition
    // commutes under SMT equality (NaN included).
    use ratchet_formal::float::{prove_fp, FpExpr, FpFormat, FpPred, RoundingMode};
    if !solver_gate("guide_float_example") {
        return;
    }
    let x = FpExpr::var("x", FpFormat::F32);
    let goal = FpPred::smt_eq(
        FpExpr::add(RoundingMode::Rne, x.clone(), FpExpr::var("y", FpFormat::F32)),
        FpExpr::add(RoundingMode::Rne, FpExpr::var("y", FpFormat::F32), x));
    let report = prove_fp(&[], &goal).unwrap();
    assert!(report.proven(), "{}", report.summary());
}

#[test]
fn guide_float_bits_example() {
    // docs/FORMAL_GUIDE.md "Floating point": quieting an
    // sNaN yields a qNaN with payload preserved.
    use ratchet_formal::float::{
        bits_is_qnan, bits_is_snan, bits_payload, bits_quiet_nan, prove_fp, FpFormat, FpPred,
    };
    use ratchet_formal::smt::Expr;
    if !solver_gate("guide_float_bits_example") {
        return;
    }
    let f = FpFormat::F32;
    let p = Expr::bv_var("p", 32);
    let quieted = bits_quiet_nan(f, p.clone()).unwrap();
    let goal = FpPred::implies(
        FpPred::bv(bits_is_snan(f, p.clone()).unwrap()),
        FpPred::and(vec![
            FpPred::bv(bits_is_qnan(f, quieted.clone()).unwrap()),
            FpPred::bv(Expr::eq(
                bits_payload(f, quieted).unwrap(),
                bits_payload(f, p).unwrap(),
            )),
        ]),
    );
    let report = prove_fp(&[], &goal).unwrap();
    assert!(report.proven(), "{}", report.summary());
}

#[test]
fn guide_signoff_example() {
    // docs/FORMAL_GUIDE.md "Signoff bundle": fold a proven
    // obligation plus a named exclusion into one artifact.
    use ratchet_formal::signoff::{
        SignoffBundle, SignoffObligation, SignoffObligationStatus, SignoffStatus,
    };
    let mut bundle = SignoffBundle::new("release");
    bundle.add_obligation(SignoffObligation::new(
        "count-safety",
        "ic3",
        SignoffObligationStatus::Proven,
        "ic3 proven",
    ));
    bundle.add_exclusion("legacy-pair", "owner", "no original-form SV authored yet");
    assert!(bundle.signoff_ready(), "{}", bundle.summary());
    assert_eq!(bundle.status(), SignoffStatus::Conditional);
    let json = bundle.to_json();
    assert!(json.contains("ratchet.signoff/1"), "{json}");
    let render = bundle.render();
    assert!(render.contains("legacy-pair"), "{render}");

}

#[test]
fn guide_requirements_example() {
    // docs/FORMAL_GUIDE.md "Requirement traceability":
    // requirements linked to signoff evidence, status
    // derived, gaps folded back into the bundle.
    use ratchet_formal::requirements::{
        trace_requirements, EvidenceLink, Requirement, RequirementKind, RequirementSet,
        RequirementStatus,
    };
    use ratchet_formal::signoff::{SignoffBundle, SignoffObligation, SignoffObligationStatus};
    let mut bundle = SignoffBundle::new("release");
    bundle.add_obligation(SignoffObligation::new(
        "count-safety",
        "ic3",
        SignoffObligationStatus::Proven,
        "ic3 proven",
    ));
    bundle.add_obligation(SignoffObligation::new(
        "grant-cover",
        "closure",
        SignoffObligationStatus::Bounded,
        "cover bins hit within bound",
    ));
    let mut set = RequirementSet::new("counter");
    set.add(
        Requirement::new(
            "REQ-1",
            "Count saturates",
            "count shall not exceed LIMIT",
            "spec §3.2",
        )
        .kind(RequirementKind::Safety)
        .evidence(&[EvidenceLink::verifies("count-safety")]),
    );
    set.add(
        Requirement::new(
            "REQ-2",
            "Grant latency",
            "grant within 4 cycles of req",
            "spec §3.3",
        )
        .evidence(&[EvidenceLink::covers("grant-cover")]),
    );
    let trace = trace_requirements(&set, &bundle).expect("trace");
    assert_eq!(trace.row("REQ-1").unwrap().status, RequirementStatus::Verified);
    assert_eq!(
        trace.row("REQ-2").unwrap().status,
        RequirementStatus::Conditional
    );
    assert!(trace.signoff_ready(), "{}", trace.summary());
    let matrix = trace.render();
    assert!(matrix.contains("REQ-1"), "{matrix}");
    let json = trace.to_json();
    assert!(json.contains("ratchet.requirement-trace/1"), "{json}");
    trace.add_to_bundle(&mut bundle);
    assert!(bundle.signoff_ready(), "{}", bundle.summary());
}

#[test]
fn guide_temporal_coverage_example() {
    // docs/FORMAL_GUIDE.md temporal coverpoints snippet.
    let row = |req: u128, grant: u128, state: u128| {
        BTreeMap::from([
            ("req".to_string(), req),
            ("grant".to_string(), grant),
            ("state".to_string(), state),
        ])
    };
    let rows = vec![row(1, 0, 0), row(0, 1, 1), row(0, 0, 1)];
    let mut g = Covergroup::new("handshake_cg");
    g.add_point(
        Coverpoint::new("state_cp", "state")
            .bin(Bin::value("idle", 0))
            .bin(Bin::value("busy", 1)),
    )
    .expect("state_cp");
    g.add_temporal_point(
        TemporalCoverpoint::new("handshake_tp")
            .bin(SequenceBin::latency("grant_1", "req", "grant", 1, 1))
            .bin(SequenceBin::latency("grant_2_3", "req", "grant", 2, 3))
            .bin(SequenceBin::transition("state_walk", "state", &[0, 1]))
            .illegal_bin(SequenceBin::transition("state_skip", "state", &[1, 0, 1])),
    )
    .expect("handshake_tp");
    g.add_temporal_cross(TemporalCross::new(
        "grant_x_state",
        "handshake_tp",
        "state_cp",
    ))
    .expect("grant_x_state");
    g.sample_trace(&rows).expect("sample");
    g.begin_run(); // next independent trace: no attempt spans
    let report = g.report();
    assert_eq!(report.temporal_points, vec![("handshake_tp".into(), 2, 3)]);
    assert!(g.has_uncovered_temporal());
    assert_eq!(g.uncovered_temporal_targets()[0].label, "handshake_tp.grant_2_3");
}

#[test]
fn guide_array_example() {
    // docs/FORMAL_GUIDE.md "Arrays": read-over-write.
    use ratchet_formal::array::{
        prove_arr, ArrExpr, ArrPred, ArrSort, ScalarExpr, ScalarSort,
    };
    if !solver_gate("guide_array_example") {
        return;
    }
    let mem = ArrSort::new(ScalarSort::Bv(8), ScalarSort::Bv(8));
    let a = ArrExpr::var("a", mem);
    let i = ScalarExpr::var("i", ScalarSort::Bv(8));
    let goal = ArrPred::eq(
        ScalarExpr::select(
            ArrExpr::store(a, i.clone(), ScalarExpr::bv(7, 8)),
            i,
        ),
        ScalarExpr::bv(7, 8),
    );
    let report = prove_arr(&[], &goal).unwrap();
    assert!(report.proven(), "{}", report.summary());
}

#[test]
fn guide_inv_synth_example() {
    // docs/FORMAL_GUIDE.md invariant synthesis snippet:
    // parametric capacity counter and Büchi gated
    // counter, neither invariant nor rank supplied.
    use ratchet_formal::inv_synth::{
        synthesize_buchi_invariant, synthesize_parametric_invariant,
        InvariantSynthOptions,
    };
    use ratchet_formal::parametric::ParametricSystem;
    use ratchet_formal::prop::Prop;
    if !solver_gate("guide_inv_synth_example") {
        return;
    }
    let count = Expr::int_var("count");
    let n = Expr::int_var("N");
    let next = Expr::ite(
        Expr::and(vec![
            Expr::bool_var("push"),
            Expr::ult(count.clone(), n.clone()),
        ]),
        Expr::add(count.clone(), Expr::int(1)),
        count.clone(),
    );
    let ts = TransitionSystem {
        name: "capacity".into(),
        state: vec![Var { name: "count".into(), sort: Sort::Int }],
        inputs: vec![Var { name: "push".into(), sort: Sort::Bool }],
        init: vec![("count".into(), Expr::int(0))],
        step: vec![],
        constraints: vec![],
        next_state: vec![("count".into(), next)],
        post_commit: vec![],
        outputs: vec![],
        leaves: BTreeMap::new(),
        obligations: vec![],
        auto_invariant: None,
        schedule: vec![],
        assumptions: vec![],
        shapes: vec![],
    };
    let sys = ParametricSystem::new(
        ts,
        vec![Var { name: "N".into(), sort: Sort::Int }],
        Expr::uge(n.clone(), Expr::int(1)),
    )
    .unwrap();
    let bad = Expr::ugt(count.clone(), n);
    let synth = synthesize_parametric_invariant(
        &sys,
        &bad,
        &InvariantSynthOptions::default(),
    )
    .unwrap();
    assert!(synth.proven(), "{}", synth.summary());

    let step = Expr::ite(
        Expr::eq(count.clone(), Expr::int(0)),
        Expr::int(3),
        Expr::sub(count.clone(), Expr::int(1)),
    );
    let next = Expr::ite(
        Expr::eq(Expr::int_var("en"), Expr::int(1)),
        step,
        count.clone(),
    );
    let leaves = BTreeMap::from([
        ("grant".to_string(), Expr::eq(count.clone(), Expr::int(0))),
        (
            "en".to_string(),
            Expr::eq(Expr::int_var("en"), Expr::int(1)),
        ),
    ]);
    let ts = TransitionSystem {
        name: "gated-counter".into(),
        state: vec![Var { name: "count".into(), sort: Sort::Int }],
        inputs: vec![Var { name: "en".into(), sort: Sort::Int }],
        init: vec![("count".into(), Expr::int(3))],
        step: vec![],
        constraints: vec![],
        next_state: vec![("count".into(), next)],
        post_commit: vec![],
        outputs: vec![],
        leaves,
        obligations: vec![],
        auto_invariant: None,
        schedule: vec![],
        assumptions: vec![],
        shapes: vec![],
    };
    let gf = |name: &str| {
        Prop::StrongAlways(Box::new(Prop::StrongEventually(Box::new(
            Prop::leaf(name),
        ))))
    };
    let prop = gf("grant");
    let fairness = vec![("fair: GF en".to_string(), gf("en"))];
    let synth = synthesize_buchi_invariant(
        &ts,
        &prop,
        &fairness,
        &InvariantSynthOptions::default(),
    )
    .unwrap();
    assert!(synth.proven(), "{}", synth.summary());
}

#[test]
fn guide_proof_certificate_example() {
    // docs/FORMAL_GUIDE.md "Proof certificates": capture,
    // independently check, JSON roundtrip.
    use ratchet_formal::cert::{
        certify_query, check_certificate, ProofCertificate,
    };
    if !solver_gate("guide_proof_certificate_example") {
        return;
    }
    let a = Expr::bool_var("a");
    let b = Expr::bool_var("b");
    let mut query = Query::new();
    query.assert(Expr::or(vec![a.clone(), b.clone()]));
    query.assert(a.not());
    query.assert(b.not());
    let cfg = SolverConfig::from_env().expect("env config");
    let cert = certify_query(&cfg, "bool-unsat", &query).expect("certify");
    let report = check_certificate(&cert, Some(&query));
    assert!(report.checked(), "{}", report.summary());
    let json = cert.to_json();
    let back = ProofCertificate::from_json(&json).expect("parse");
    assert_eq!(back, cert);
}

#[test]
fn guide_regression_impact_example() {
    // docs/FORMAL_GUIDE.md "Regression impact selection".
    use ratchet_formal::impact::{ImpactInput, ImpactObligation, RegressionManifest};
    let mut manifest = RegressionManifest::new("nightly");
    manifest.add_input(ImpactInput::of_bytes("counter.rs", b"v1"));
    manifest.add_input(ImpactInput::of_bytes("fifo.rs", b"v1"));
    manifest.add_obligation(ImpactObligation::new(
        "counter-safety", "ic3", &["counter.rs"]));
    manifest.add_obligation(ImpactObligation::new(
        "fifo-safety", "ic3", &["fifo.rs"]));
    manifest.record_verdict("counter-safety", "proven").unwrap();
    manifest.record_verdict("fifo-safety", "proven").unwrap();
    let current = vec![
        ImpactInput::of_bytes("counter.rs", b"v2"),
        ImpactInput::of_bytes("fifo.rs", b"v1"),
    ];
    let selection = manifest.select(&current).unwrap();
    assert_eq!(selection.affected_names(), vec!["counter-safety"]);
    assert_eq!(selection.carry_forward, vec!["fifo-safety"]);
    assert_eq!(selection.stale_verdicts, vec!["counter-safety"]);
}

#[test]
fn guide_impact_auto_example() {
    // docs/FORMAL_GUIDE.md "Auto-dependency extraction".
    use ratchet_formal::impact_auto::extract_rust_file_impact;
    let root = std::env::temp_dir().join(format!(
        "ratchet-guide-impact-auto-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("src")).unwrap();
    std::fs::write(root.join("src/lib.rs"), "pub mod counter;\n").unwrap();
    std::fs::write(root.join("src/counter.rs"), "pub struct Counter;\n").unwrap();
    let extracted = extract_rust_file_impact(
        "counter-safety", "ic3", &root, &["src/lib.rs"]).unwrap();
    let mut manifest = extracted.into_manifest("nightly").unwrap();
    manifest.record_verdict("counter-safety", "proven").unwrap();
    std::fs::write(root.join("src/counter.rs"), "pub struct Counter; // v2\n").unwrap();
    let current = extract_rust_file_impact(
        "counter-safety", "ic3", &root, &["src/lib.rs"]).unwrap();
    let selection = manifest.select(&current.inputs).unwrap();
    assert_eq!(selection.changed_inputs, vec!["src/counter.rs"]);
    assert_eq!(selection.affected_names(), vec!["counter-safety"]);
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn guide_nonlinear_example() {
    // docs/FORMAL_GUIDE.md rank/invariant synthesis:
    // nonlinear_basis / nonlinear_predicates opt-ins.
    use ratchet_formal::inv_synth::{
        synthesize_parametric_invariant, InvariantSynthOptions,
    };
    use ratchet_formal::parametric::ParametricSystem;
    use ratchet_formal::rank::{synthesize_eventually_rank, RankOptions};
    if !solver_gate("guide_nonlinear_example") {
        return;
    }
    // Unbounded reload countdown: rank needs y*y.
    let x = Expr::int_var("x");
    let y = Expr::int_var("y");
    let reload = Expr::and(vec![
        Expr::eq(x.clone(), Expr::int(0)),
        Expr::ugt(y.clone(), Expr::int(0)),
    ]);
    let ts = TransitionSystem {
        name: "unbounded-reload".into(),
        state: vec![
            Var { name: "x".into(), sort: Sort::Int },
            Var { name: "y".into(), sort: Sort::Int },
        ],
        inputs: vec![],
        init: vec![("x".into(), Expr::int(0)), ("y".into(), Expr::int(3))],
        step: vec![],
        constraints: vec![],
        next_state: vec![
            (
                "x".into(),
                Expr::ite(
                    Expr::ugt(x.clone(), Expr::int(0)),
                    Expr::sub(x.clone(), Expr::int(1)),
                    Expr::ite(
                        reload.clone(),
                        Expr::sub(y.clone(), Expr::int(1)),
                        Expr::int(0),
                    ),
                ),
            ),
            (
                "y".into(),
                Expr::ite(reload, Expr::sub(y.clone(), Expr::int(1)), y.clone()),
            ),
        ],
        post_commit: vec![],
        outputs: vec![],
        leaves: BTreeMap::new(),
        obligations: vec![],
        auto_invariant: None,
        schedule: vec![],
        assumptions: vec![],
        shapes: vec![],
    };
    let inv = Expr::and(vec![
        Expr::uge(x.clone(), Expr::int(0)),
        Expr::uge(y.clone(), Expr::int(0)),
        Expr::ule(x.clone(), y.clone()),
    ]);
    let goal = Expr::and(vec![
        Expr::eq(x.clone(), Expr::int(0)),
        Expr::eq(y.clone(), Expr::int(0)),
    ]);
    let fair = Expr::Bool(true);
    let nonlinear = RankOptions {
        nonlinear_basis: true,
        ..RankOptions::default()
    };
    let synth = synthesize_eventually_rank(
        &ts, &inv, &goal, &fair, Some("fair: en"), &nonlinear,
    )
    .unwrap();
    assert!(synth.proven(), "{}", synth.summary());

    // Token transfer: invariant needs x + y <= N.
    let n = Expr::int_var("N");
    let mv = Expr::bool_var("move");
    let to_y = Expr::and(vec![mv.clone(), Expr::ugt(x.clone(), Expr::int(0))]);
    let to_x = Expr::and(vec![mv.not(), Expr::ugt(y.clone(), Expr::int(0))]);
    let ts = TransitionSystem {
        name: "token-transfer".into(),
        state: vec![
            Var { name: "x".into(), sort: Sort::Int },
            Var { name: "y".into(), sort: Sort::Int },
        ],
        inputs: vec![Var { name: "move".into(), sort: Sort::Bool }],
        init: vec![("x".into(), n.clone()), ("y".into(), Expr::int(0))],
        step: vec![],
        constraints: vec![],
        next_state: vec![
            (
                "x".into(),
                Expr::ite(
                    to_y.clone(),
                    Expr::sub(x.clone(), Expr::int(1)),
                    Expr::ite(
                        to_x.clone(),
                        Expr::add(x.clone(), Expr::int(1)),
                        x.clone(),
                    ),
                ),
            ),
            (
                "y".into(),
                Expr::ite(
                    to_y,
                    Expr::add(y.clone(), Expr::int(1)),
                    Expr::ite(to_x, Expr::sub(y.clone(), Expr::int(1)), y.clone()),
                ),
            ),
        ],
        post_commit: vec![],
        outputs: vec![],
        leaves: BTreeMap::new(),
        obligations: vec![],
        auto_invariant: None,
        schedule: vec![],
        assumptions: vec![],
        shapes: vec![],
    };
    let sys = ParametricSystem::new(
        ts,
        vec![Var { name: "N".into(), sort: Sort::Int }],
        Expr::uge(n.clone(), Expr::int(1)),
    )
    .unwrap();
    let bad = Expr::or(vec![Expr::ugt(x, n.clone()), Expr::ugt(y, n)]);
    let nonlinear = InvariantSynthOptions {
        nonlinear_predicates: true,
        ..InvariantSynthOptions::default()
    };
    let synth = synthesize_parametric_invariant(&sys, &bad, &nonlinear).unwrap();
    assert!(synth.proven(), "{}", synth.summary());
}

#[test]
fn guide_connectivity_example() {
    use ratchet_formal::connectivity::{
        check_connectivity, connectivity_census, ConnectivityCheck,
    };
    if !solver_gate("guide_connectivity_example") {
        return;
    }
    let din = Expr::bv_var("din", 4);
    let mode = Expr::bv_var("mode", 2);
    let ts = TransitionSystem {
        name: "guide-conn".into(),
        state: vec![
            Var { name: "stage".into(), sort: Sort::Bv(4) },
            Var { name: "mode".into(), sort: Sort::Bv(2) },
        ],
        inputs: vec![Var { name: "din".into(), sort: Sort::Bv(4) }],
        init: vec![
            ("stage".into(), Expr::bv(0, 4)),
            ("mode".into(), Expr::bv(0, 2)),
        ],
        step: Vec::new(),
        constraints: Vec::new(),
        next_state: vec![
            ("stage".into(), din),
            (
                "mode".into(),
                Expr::ite(
                    Expr::eq(mode.clone(), Expr::bv(2, 2)),
                    Expr::bv(0, 2),
                    Expr::add(mode.clone(), Expr::bv(1, 2)),
                ),
            ),
        ],
        post_commit: Vec::new(),
        outputs: vec![
            ("dout".into(), Expr::bv_var("stage", 4)),
            ("grant0".into(), Expr::eq(mode.clone(), Expr::bv(0, 2))),
            ("grant1".into(), Expr::eq(mode, Expr::bv(0, 2)).not()),
        ],
        leaves: BTreeMap::new(),
        obligations: Vec::new(),
        auto_invariant: None,
        schedule: Vec::new(),
        assumptions: Vec::new(),
        shapes: Vec::new(),
    };
    let checks = vec![
        ConnectivityCheck::Connected {
            name: "pipe".into(),
            sink: "dout".into(),
            source: "din".into(),
            delay: 1,
            invert: false,
            when: None,
        },
        ConnectivityCheck::OneHot {
            name: "grants".into(),
            signals: vec!["grant0".into(), "grant1".into()],
            exactly: true,
        },
        ConnectivityCheck::DeadState {
            name: "mode3-dead".into(),
            state: "mode".into(),
            value: 3,
        },
    ];
    let report = check_connectivity(&ts, &checks).expect("guide connectivity");
    assert!(report.proven(), "{}", report.summary());
    let census = connectivity_census(&ts);
    assert!(census.clean(), "{}", census.summary());
}
