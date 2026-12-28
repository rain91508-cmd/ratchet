//! SVA named-refusal catalogue (2026-12-27 syntax
//! audit): every IEEE 1800 construct outside the sva!
//! fragment refuses naming the construct and the
//! supported alternative — never a generic parse error,
//! never silently dropped. Differential table: each
//! missing construct beside its supported near-miss
//! (positive controls below), so a refusal that starts
//! swallowing supported syntax, or a supported form
//! that starts refusing, fails here. Silent-drop
//! regressions pinned: $past/$rose extra arguments,
//! ternary in parentheses, leaf .matched/.ended were
//! accepted with tokens dropped before this landing.

use std::collections::BTreeSet;

fn expand(src: &str) -> Result<String, String> {
    let ts: proc_macro2::TokenStream = src.parse().expect("tokenizes");
    ratchet_derive::expand_sva(ts)
        .map(|out| out.to_string())
        .map_err(|e| e.to_string())
}

const CENSUS: &str = "census(req, grant, busy, done, count, reset, clk2, i, x, a, b, c); ";

#[test]
fn sva_missing_constructs_refuse_by_name() {
    // (source after census, construct needle)
    let cases: &[(&str, &str)] = &[
        // Assertion statements & declarations.
        // (restrict / cover sequence / immediate /
        // deferred / action blocks / expect are
        // supported since the statement-forms landing;
        // their remaining refusals are below and in
        // tests/sva_stmt.rs.)
        ("assert (req ##1 grant);", "temporal ## delay in immediate"),
        ("assert #1 (req);", "deferred assert #1"),
        ("restrict (req);", "immediate restrict"),
        (
            "restrict property (@(posedge clk) req) $error(\"x\");",
            "restrict property action block",
        ),
        (
            "cover property (@(posedge clk) req) $display(\"h\") else $error(\"x\");",
            "cover action block else",
        ),
        (
            "cover property (@(posedge clk) req) grant;",
            "action block statement",
        ),
        (
            "cover sequence (@(posedge clk) req |-> grant);",
            "cover sequence operand is a property form",
        ),
        ("assert sequence (@(posedge clk) req);", "assert sequence"),
        (
            "assert property (@(posedge clk) req) else $monitor(\"x\");",
            "continuous $monitor",
        ),
        (
            "sequence s(input a); req; endsequence",
            "directional formal",
        ),
        ("sequence s(local int x); req; endsequence", "local formal"),
        (
            "sequence s(int [7:0] x); req; endsequence",
            "packed-dimension formal",
        ),
        (
            "sequence s(sequence a); a ##1 grant; endsequence \
             assert property (@(posedge clk) s);",
            "has no actual and no default",
        ),
        (
            "sequence s(sequence a); a ##1 grant; endsequence \
             assert property (@(posedge clk) s(req, grant));",
            "too many actuals",
        ),
        (
            "sequence s(sequence a); a ##1 grant; endsequence \
             assert property (@(posedge clk) s(.b(req)));",
            "has no formal",
        ),
        ("sequence s; req; endsequence : other", "does not match"),
        (
            "sequence s; local int v; (req, y = count) ##1 grant; endsequence",
            "no declared local variable",
        ),
        (
            "sequence s; local int v; (req, v = count) ##[1:$] (count == v); endsequence",
            "variable-length delay",
        ),
        (
            "sequence s; local int v; first_match((req, v = count) ##[1:3] grant) ##1 (count == v); endsequence",
            "first_match/always/until/iff",
        ),
        (
            "sequence s; local int v; (req, v = count)[*0:2] ##1 grant; endsequence",
            "zero-admitting repetition",
        ),
        (
            "sequence s; local int v; ((req, v = count) ##[1:2] grant)[->2] ##1 (count == v); endsequence",
            "goto/non-consecutive repetition operand",
        ),
        (
            "sequence s; local int v; (req, foo(count)) ##1 grant; endsequence",
            "match-item subroutine call",
        ),
        (
            "sequence s; s ##1 grant; endsequence",
            "recursive sequence/property",
        ),
        (
            "property p; req |-> grant; endproperty \
             cover property (@(posedge clk) p.triggered);",
            ".triggered on property",
        ),
        (
            "assert property (@(posedge clk) (req ##1 grant, x = count));",
            "match item",
        ),
        // Multi-clock/checker authoring landed
        // 2026-12-27 (native-SVA only); malformed forms
        // refuse by name, supported forms below.
        ("checker chk; endchecker", "no statements"),
        (
            "checker chk; assert property (@(posedge clk) req); endchecker : other",
            "does not match checker",
        ),
        (
            "checker chk(output logic req); assert property (@(posedge clk) req); endchecker",
            "directional checker formal",
        ),
        (
            "checker chk; checker d; assert property (@(posedge clk) req); endchecker endchecker",
            "nested checker declaration",
        ),
        (
            "checker chk(unused); assert property (@(posedge clk) req); endchecker",
            "unused checker formal",
        ),
        // Checker instantiation landed 2026-12-27
        // (expansion identical to inline; supported
        // forms below); malformed instances refuse.
        (
            "checker chk; assert property (@(posedge clk) req); endchecker chk(req);",
            "unnamed checker instantiation",
        ),
        (
            "chk u1 (req);",
            "no checker `chk` declared",
        ),
        (
            "checker chk(a); assert property (@(posedge clk) a); endchecker chk u1 (req, grant);",
            "too many actuals",
        ),
        (
            "checker chk(a); assert property (@(posedge clk) a); endchecker chk u1 (.b(req));",
            "has no formal",
        ),
        (
            "checker chk(a, b); assert property (@(posedge clk) a |-> b); endchecker chk u1 (req);",
            "has no actual and no default",
        ),
        (
            "checker chk(a); assert property (@(posedge clk) a); endchecker chk u1 (req), u1 (grant);",
            "duplicates an instance name",
        ),
        (
            "checker chk(a); assert property (@(posedge clk) a); endchecker chk req (grant);",
            "shadows an existing binding",
        ),
        (
            "checker chk(a); assert property (@(posedge clk) a); endchecker chk #(1) u1 (req);",
            "checker parameter override",
        ),
        (
            "checker chk(a); assert property (@(posedge clk) a); endchecker chk u1 [2] (req);",
            "checker array instance range",
        ),
        (
            "checker chk(a); chk u_in (a); endchecker",
            "recursive checker instantiation",
        ),
        (
            "checker chk(a = ); assert property (@(posedge clk) a); endchecker",
            "default actual missing",
        ),
        (
            "assert property (@(posedge clk + grant) req);",
            "clocking event expression",
        ),
        // Let / clocking / default clocking / default
        // disable landed 2026-12-27; remaining
        // boundaries refuse by name.
        ("let r = r && req;", "recursive let"),
        ("let x = req;", "shadows an existing binding"),
        (
            "let r = req; cover property (@(posedge clk) r.triggered);",
            ".triggered on let",
        ),
        (
            "let r(n) = count < n; assert property (@(posedge clk) r);",
            "has no actual and no default",
        ),
        (
            "default clocking @(posedge clk); endclocking \
             default clocking @(posedge clk); endclocking",
            "second default clocking",
        ),
        (
            "default disable iff (reset); default disable iff (req);",
            "second default disable iff",
        ),
        (
            "clocking cb @(posedge clk); input #1 req; endclocking",
            "clocking block items",
        ),
        (
            "clocking cb @(posedge clk + grant); endclocking",
            "clocking event expression",
        ),
        (
            "assert property (@cb req);",
            "no clocking block `cb` declared",
        ),
        (
            "clocking cb @(posedge clk); endclocking : other",
            "does not match clocking",
        ),
        ("bind dut mon m();", "bind directive"),
        // Clocking.
        ("assert property (req);", "omitted clocking"),
        (
            "sequence handshake; req ##1 grant; endsequence \
             assert property (@(handshake) req);",
            "sequence as event control",
        ),
        (
            "assert property (@(posedge clk) req @(posedge clk2) grant);",
            "clocking event here",
        ),
        // Sequence operators. Repetition completion
        // (2026-12-27) supports [*m:n]/[*0]/[*m:$]/[*]/
        // [+], ##[*]/##[+]/##[m:$], [=n]/[=n:$], and
        // sequence and/or (positive controls below);
        // malformed bounds refuse.
        (
            "assert property (@(posedge clk) req[*+]);",
            "[*+] repetition (not IEEE",
        ),
        (
            "assert property (@(posedge clk) req[*2:1]);",
            "bad [*m:n] repetition range",
        ),
        (
            "assert property (@(posedge clk) req[*65]);",
            "bad [*n] repetition count",
        ),
        (
            "assert property (@(posedge clk) req[=0]);",
            "bad unbounded repetition count",
        ),
        (
            "assert property (@(posedge clk) req ##[2:1] grant);",
            "bad ##[m:n] bounds",
        ),
        (
            "sequence handshake; req ##1 grant; endsequence \
             assert property (@(posedge clk) handshake.ended);",
            ".ended sequence method",
        ),
        (
            "assert property (@(posedge clk) (req ##1 grant).ended);",
            ".ended sequence method",
        ),
        (
            "assert property (@(posedge clk) req.ended);",
            ".ended sequence method",
        ),
        (
            "assert property (@(posedge clk) req.matched);",
            ".matched on a bare leaf",
        ),
        (
            "assert property (@(posedge clk) req.triggered);",
            ".triggered on a bare leaf",
        ),
        (
            "assert property (@(posedge clk) req ##N grant);",
            "constant-expression/parameter bound",
        ),
        (
            "assert property (@(posedge clk) req[*N]);",
            "constant-expression/parameter bound",
        ),
        // Followed-by landed 2026-12-27; malformed
        // forms refuse by name.
        (
            "parameter [7:0] LAT = 2; assert property (@(posedge clk) req);",
            "packed-dimension parameter declaration",
        ),
        (
            "assert property (@(posedge clk) req |-> ##[1:4/0] grant);",
            "division by zero in a constant-expression bound",
        ),
        (
            "assert property (@(posedge clk) #-# grant);",
            "followed-by #-# without a left sequence",
        ),
        (
            "assert property (@(posedge clk) (req |-> grant) #-# busy);",
            "followed-by #-# left operand is not a sequence",
        ),
        (
            "assert property (@(posedge clk) (req implies grant) #=# busy);",
            "followed-by #=# left operand is not a sequence",
        ),
        (
            "cover sequence (@(posedge clk) req #-# grant);",
            "cover sequence operand is a property form (#-# followed-by",
        ),
        (
            "assert (req #-# grant);",
            "temporal #-# followed-by in immediate",
        ),
        // Abort / strength / ranged landed 2026-12-27;
        // IEEE-illegal and malformed forms refuse.
        (
            "assert property (@(posedge clk) s_always req);",
            "s_always without a bounded range",
        ),
        (
            "assert property (@(posedge clk) s_always [1:$] req);",
            "s_always [m:$] unbounded strong always",
        ),
        (
            "assert property (@(posedge clk) eventually req);",
            "eventually without a range",
        ),
        (
            "assert property (@(posedge clk) eventually [1:$] req);",
            "eventually [m:$] unbounded weak eventually",
        ),
        (
            "assert property (@(posedge clk) always [3:1] req);",
            "bad always range bounds",
        ),
        (
            "assert property (@(posedge clk) always [2] req);",
            "always [m] single-bound range",
        ),
        // Cheap property operators landed 2026-12-27;
        // their malformed forms refuse by name.
        (
            "assert property (@(posedge clk) nexttime [-1] req);",
            "negative nexttime",
        ),
        (
            "assert property (@(posedge clk) if (req ##1 grant) busy);",
            "temporal condition",
        ),
        (
            "assert property (@(posedge clk) case (count) endcase);",
            "no items and no default",
        ),
        (
            "assert property (@(posedge clk) case (count) default: req; default: grant; endcase);",
            "two default items",
        ),
        (
            "assert property (@(posedge clk) case (count) 1: req 2: grant; endcase);",
            "without a terminating",
        ),
        (
            "assert property (@(posedge clk) case (count / 2) 1: req; endcase);",
            "division/remainder in property case",
        ),
        (
            "assert property (@(posedge clk) req else grant);",
            "else outside a property if",
        ),
        (
            "assert property (@(posedge clk) accept_on (reset));",
            "expected predicate",
        ),
        (
            "assert property (@(posedge clk) eventually [1:2:3] req);",
            "trailing tokens in eventually",
        ),
        (
            "assert property (@(posedge clk) req |-> disable iff (reset) grant);",
            "nested disable iff",
        ),
        (
            "assert property (@(posedge clk) s_always [-1:2] req);",
            "bad s_always range bounds",
        ),
        (
            "assert property (@(posedge clk) local req);",
            "local variable",
        ),
        (
            "assert property (@(posedge clk) untyped req);",
            "local variable",
        ),
        // Sampled-value & system functions.
        (
            "assert property (@(posedge clk) $past(req, -1));",
            "depth outside 0..=128",
        ),
        (
            "assert property (@(posedge clk) $past(req, 2, busy, @(negedge clk)));",
            "clock argument is not @(posedge clk)",
        ),
        (
            "assert property (@(posedge clk) $rose(req, clk));",
            "clock argument is not @(posedge clk)",
        ),
        (
            "assert property (@(posedge clk) $stable(count, clk));",
            "clock argument is not @(posedge clk)",
        ),
        (
            "assert property (@(posedge clk) $onehot(count, clk));",
            "clock argument is not @(posedge clk)",
        ),
        (
            "assert property (@(posedge clk) $sampled(req, @(posedge clk)));",
            "$sampled(expr, ..) extra argument",
        ),
        (
            "assert property (@(posedge clk) $global_clock);",
            "$global_clock",
        ),
        (
            "assert property (@(posedge clk) $inferred_clock);",
            "$inferred_clock",
        ),
        (
            "assert property (@(posedge clk) $inferred_disable);",
            "$inferred_disable",
        ),
        ("$asserton;", "$asserton assertion control"),
        (
            "assert property (@(posedge clk) $assertkill);",
            "$assertkill assertion control",
        ),
        (
            "assert property (@(posedge clk) $error);",
            "$error action-block",
        ),
        // Boolean / arithmetic expression breadth:
        // bitwise/shift/ternary/select/sized-literal and
        // concat/replication/inside/case/wildcard forms
        // are supported (near-misses below); the remaining
        // expression constructs refuse by name.
        (
            "assert property (@(posedge clk) {1, req} == 1);",
            "unsized constant operand",
        ),
        (
            "assert property (@(posedge clk) (req ##1 grant) & busy);",
            "bitwise & here",
        ),
        (
            "assert property (@(posedge clk) req[*2] & grant);",
            "bitwise & here",
        ),
        (
            "assert property (@(posedge clk) foo(req));",
            "function call / undeclared property instance `foo(..)`",
        ),
        (
            "assert property (@(posedge clk) foo(req) + 1 == 2);",
            "function call `foo(..)` in a predicate",
        ),
        (
            "function int f(input int x); return f(x); endfunction \
             assert property (@(posedge clk) f(count) > 0);",
            "recursive function",
        ),
        (
            "function int f(output int x); return 1; endfunction",
            "output formal in pure helper",
        ),
        (
            "function int f(input int x); return x + count; endfunction",
            "global leaf read",
        ),
        ("task t(input int x); endtask", "task declaration"),
        ("assert property (@(posedge clk) \"hi\");", "string literal"),
        (
            "assert property (@(posedge clk) count == 4'bx101);",
            "x/z digits (4-state; pattern digits",
        ),
        (
            "assert property (@(posedge clk) count == 129'b1);",
            "sized based literal width outside",
        ),
        (
            "assert property (@(posedge clk) count == 0'b1);",
            "sized based literal width outside",
        ),
        (
            "assert property (@(posedge clk) count == 4'q1010);",
            "based literal or cast",
        ),
    ];
    let mut messages = BTreeSet::new();
    for (src, needle) in cases {
        let err = expand(&format!("{CENSUS}{src}")).expect_err(&format!("must refuse: {src}"));
        assert!(
            err.contains(needle),
            "{src}\n  error: {err}\n  needle: {needle}"
        );
        assert!(
            err.contains("outside the supported fragment") || err.contains("named refusal"),
            "{src}: refusal must be named, got: {err}"
        );
        messages.insert(err);
    }
    // Distinctness mutation control: constructs must not
    // collapse into one generic message. Spelling variants
    // of one construct (local/int/var, .ended forms)
    // share a message by design.
    assert!(
        messages.len() >= 80,
        "refusal messages collapsed: {} distinct for {} cases",
        messages.len(),
        cases.len()
    );
    println!(
        "sva named refusals: {} constructs, {} distinct messages",
        cases.len(),
        messages.len()
    );
}

#[test]
fn sva_supported_near_misses_still_parse() {
    // Differential positive controls: the supported
    // spelling beside each refused construct.
    let ok: &[&str] = &[
        "assert property (@(posedge clk) req && grant);",
        "assert property (@(posedge clk) req || grant);",
        "assert property (@(posedge clk) !req);",
        "assert property (@(posedge clk) req -> grant);",
        "assert property (@(posedge clk) req |-> grant);",
        "assert property (@(posedge clk) req |=> grant);",
        "assert property (@(posedge clk) req #-# grant);",
        "assert property (@(posedge clk) req #=# grant);",
        "assert property (@(posedge clk) req ##1 grant #-# busy);",
        "cover property (@(posedge clk) req |-> grant #-# busy |-> done);",
        "assert property (@(posedge clk) req ##1 grant);",
        // Const-expr / parameter bounds landed 2026-12-27.
        "assert property (@(posedge clk) req ##(1+1) grant);",
        "parameter int LAT = 2; assert property (@(posedge clk) req ##[1:LAT] grant);",
        "assert property (@(posedge clk) nexttime [1+1] req);",
        "assert property (@(posedge clk) req ##[1:4] grant);",
        "assert property (@(posedge clk) req[*2]);",
        "assert property (@(posedge clk) req[*2:4]);",
        "assert property (@(posedge clk) req[*0]);",
        "assert property (@(posedge clk) req[*0:2] ##1 grant);",
        "assert property (@(posedge clk) req[*1:$]);",
        "assert property (@(posedge clk) req[*]);",
        "assert property (@(posedge clk) req[+]);",
        "assert property (@(posedge clk) req ##[*] grant);",
        "assert property (@(posedge clk) req ##[+] grant);",
        "assert property (@(posedge clk) req ##[1:$] grant);",
        "assert property (@(posedge clk) req[=2]);",
        "assert property (@(posedge clk) req[=2:$]);",
        "assert property (@(posedge clk) req and grant);",
        "assert property (@(posedge clk) req or grant);",
        "assert property (@(posedge clk) (req ##1 grant) and busy[*2]);",
        "assert property (@(posedge clk) req ##1 grant ##1 done);",
        "assert property (@(posedge clk) req[->2]);",
        "assert property (@(posedge clk) req[->2:$]);",
        "assert property (@(posedge clk) $past(req) |-> grant);",
        "assert property (@(posedge clk) $past(req, 2) |-> grant);",
        "assert property (@(posedge clk) $past(req, 1, busy) |-> grant);",
        "assert property (@(posedge clk) $past(count, 2) == 3);",
        "assert property (@(posedge clk) $sampled(req) |-> grant);",
        "assert property (@(posedge clk) $sampled(count) == 3);",
        "assert property (@(posedge clk) $rose(req, @(posedge clk)));",
        "assert property (@(posedge clk) $rose(req) |-> grant);",
        "assert property (@(posedge clk) $stable(count));",
        "assert property (@(posedge clk) $onehot(count));",
        "assert property (@(posedge clk) $countones(count) <= 1);",
        "assert property (@(posedge clk) $onehot(count & grant, @(posedge clk)));",
        "assert property (@(posedge clk) $countones(count + count) == 3);",
        "assert property (@(posedge clk) $past(req, 1 + 1));",
        "assert property (@(posedge clk) count[3] == 1);",
        "assert property (@(posedge clk) count == 4);",
        "assert property (@(posedge clk) count + 1 == 2);",
        "assert property (@(posedge clk) x != 0 && count / x == 3);",
        "assert property (@(posedge clk) count != 1 && count <= 4);",
        "assert property (@(posedge clk) always s_eventually grant);",
        "assert property (@(posedge clk) busy s_until done);",
        "assert property (@(posedge clk) busy until done);",
        "assert property (@(posedge clk) busy throughout grant[*2]);",
        "assert property (@(posedge clk) req[*2] intersect grant[*2]);",
        "assert property (@(posedge clk) req within grant[*4]);",
        "cover property (@(posedge clk) first_match(req ##[0:2] grant));",
        "sequence handshake; req ##1 grant; endsequence \
         cover property (@(posedge clk) handshake.triggered);",
        "assert property (@(posedge clk) (req).triggered |-> grant);",
        "p1: assert property (@(posedge clk) req |-> grant);",
        "weak: assert property (@(posedge clk) busy until done);",
        "assume property (@(posedge clk) always !reset);",
        "spec room(x) = x > 0; \
         assert property (@(posedge clk) room(count));",
        "assert property (@(posedge clk) forall(k, 0..2, count > k));",
        "assert property (@(posedge clk) not req);",
        "assert property (@(posedge clk) req and grant);",
        "assert property (@(posedge clk) req or grant);",
        "assert property (@(posedge clk) req implies grant);",
        "assert property (@(posedge clk) req iff grant);",
        "assert property (@(posedge clk) if (req) grant else busy);",
        "assert property (@(posedge clk) case (count) 1: grant; default: busy; endcase);",
        "assert property (@(posedge clk) nexttime req);",
        "assert property (@(posedge clk) s_nexttime [2] req);",
        "assert property (@(posedge clk) busy until_with done);",
        "assert property (@(posedge clk) busy s_until_with done);",
        "assert property (@(posedge clk) accept_on (reset) req ##1 grant);",
        "assert property (@(posedge clk) reject_on (reset) req ##1 grant);",
        "assert property (@(posedge clk) sync_accept_on (reset) req);",
        "assert property (@(posedge clk) sync_reject_on (reset) req);",
        "assert property (@(posedge clk) strong(req ##1 grant));",
        "assert property (@(posedge clk) weak(req[->2]));",
        "assert property (@(posedge clk) always [1:3] req);",
        "assert property (@(posedge clk) s_always [1:3] req);",
        "assert property (@(posedge clk) always [1:$] req);",
        "assert property (@(posedge clk) eventually [1:3] req);",
        "assert property (@(posedge clk) s_eventually [1:3] req);",
        "assert property (@(posedge clk) s_eventually [1:$] req);",
        "restrict property (@(posedge clk) req |-> grant);",
        "cover sequence (@(posedge clk) req ##1 grant) $display(\"hit\");",
        "assert (req || grant) $info(\"ok\") else $error(\"bad\");",
        "assume (grant || reset);",
        "cover (grant) begin $display(\"cov\"); end",
        "assert #0 (req) else $warning(\"d0\");",
        "assert final (grant) $info(\"df\") else $fatal(1, \"dff\");",
        "assert property (@(posedge clk) req) else $error;",
        "expect (@(posedge clk) req ##[1:3] grant) $display(\"p\") else $error(\"f\");",
        "assert property (@(posedge clk) (count & 1) == 1);",
        "assert property (@(posedge clk) count & 2 == 2);",
        "assert property (@(posedge clk) (count | 1) == 1);",
        "assert property (@(posedge clk) (count ^ 1) == 1);",
        "assert property (@(posedge clk) (~count & 4'hf) == 4'hf);",
        "assert property (@(posedge clk) &count);",
        "assert property (@(posedge clk) |count);",
        "assert property (@(posedge clk) ^count);",
        "assert property (@(posedge clk) ~&count);",
        "assert property (@(posedge clk) (count << 1) == 2);",
        "assert property (@(posedge clk) (count >> 1) == 2);",
        "assert property (@(posedge clk) (count <<< 1) == 2);",
        "assert property (@(posedge clk) (req ? grant : busy));",
        "assert property (@(posedge clk) count == (req ? 1 : 2) + 1);",
        "assert property (@(posedge clk) count[7:0] == 1);",
        "assert property (@(posedge clk) count[i +: 4] == 1);",
        "assert property (@(posedge clk) count[i -: 4] == 1);",
        "assert property (@(posedge clk) count[i] == 1);",
        "assert property (@(posedge clk) count == 4'b1010);",
        "assert property (@(posedge clk) count == 'b1010);",
        "assert property (@(posedge clk) count == 4'sb1111);",
        "assert property (@(posedge clk) {count[3:2], req} == 3'b101);",
        "assert property (@(posedge clk) {2{req}} == 2'b11);",
        "assert property (@(posedge clk) {>>{count, req}} == 5'b10101);",
        "assert property (@(posedge clk) {<<{count}} == 4'b0101);",
        "assert property (@(posedge clk) {<<4{count, count}} == 8'hab);",
        "assert property (@(posedge clk) {<<byte{count, count}} == 8'hab);",
        "assert property (@(posedge clk) {<<(2+2){count, count}} == 8'hab);",
        "assert property (@(posedge clk) {<<{count}});",
        "assert property (@(posedge clk) case ({<<4{count, count}}) 8'hab: req; default: grant; endcase);",
        "assert property (@(posedge clk) count inside {1, [3:5], 9});",
        "assert property (@(posedge clk) count inside {4'b10xx});",
        "assert property (@(posedge clk) count === 1);",
        "assert property (@(posedge clk) count !== 1);",
        "assert property (@(posedge clk) count ==? 4'b10??);",
        "assert property (@(posedge clk) count !=? 4'b10xx);",
        "sequence hs(sequence a, sequence b = grant); a ##1 b; endsequence \
         assert property (@(posedge clk) hs(req));",
        "sequence hs(sequence a, sequence b); a ##1 b; endsequence : hs \
         assert property (@(posedge clk) hs(.b(grant), .a(req)));",
        "property p(property q, int bound = 3); req |-> ##[1:bound] q; endproperty \
         assert property (@(posedge clk) p(grant));",
        "sequence pipe; local int v; (req, v = count) ##2 (count == v); endsequence \
         assert property (@(posedge clk) pipe);",
        "function automatic int room(input int count, input int cap); \
         return cap - count; endfunction \
         assert property (@(posedge clk) room(count, count) >= 0);",
        "function bit full(input int x, input int cap); int t = x; \
         return t >= cap; endfunction : full \
         cover property (@(posedge clk) full(count, count));",
        "function int dec; input int x; dec = x - 1; endfunction \
         cover property (@(posedge clk) dec(count) == 2);",
        // Let / clocking / defaults landed 2026-12-27.
        "let ready = req && grant; assert property (@(posedge clk) ready |-> grant);",
        "let room(n = 4) = count < n; assert property (@(posedge clk) room |-> grant);",
        "let room(n = 4) = count < n; assert property (@(posedge clk) room(.n(2)) |-> grant);",
        "let total = count + 1; assert property (@(posedge clk) total == 3);",
        "default clocking @(posedge clk); endclocking assert property (req |-> grant);",
        "default clocking cb @(posedge clk); endclocking : cb assert property (@cb req);",
        "clocking cb @(posedge clk); endclocking assert property (@(cb) req);",
        "default disable iff (reset); assert property (@(posedge clk) req |-> grant);",
        "default disable iff reset; assert property (@(posedge clk) disable iff (!reset) req);",
        // Multi-clock/checker authoring (native-only).
        "assert property (@(negedge clk) req);",
        "assert property (@(posedge clk2) req |-> grant);",
        "assert property (@(posedge clk) req |-> @(posedge clk2) grant);",
        "assert property (@(posedge clk) req ##1 @(negedge clk2) grant);",
        "clocking cb @(posedge clk2); endclocking assert property (@cb req |-> @(posedge clk) grant);",
        "default clocking @(posedge clk2); endclocking assert property (req |-> grant);",
        "sequence hs; req ##1 grant; endsequence assert property (@(posedge clk2) hs.matched |-> grant);",
        "assert property (@(posedge clk2) (req ##1 grant).matched |-> grant);",
        "checker chk(input logic clk2, req, grant); assert property (@(posedge clk2) req |-> grant); endchecker",
        "checker chk; p1: assert property (@(posedge clk) req); cover property (@(posedge clk2) grant); endchecker : chk",
        "checker chk(a, b = grant); assert property (@(posedge clk) a |-> b); endchecker chk u1 (req);",
        "checker chk(a, b); assert property (@(posedge clk) a |-> b); endchecker chk u1 (.b(grant), .a(req)), u2 (busy, done);",
        "checker chk(a = req, b = grant); assert property (@(posedge clk) a |-> b); endchecker chk u1;",
        "checker inner(a, b); assert property (@(posedge clk) a |-> b); endchecker checker outer(x, y); inner u_in (x, y); endchecker outer u_out (req, grant);",
        "checker chk(fclk, a); assert property (@(posedge fclk) a); endchecker chk u1 (clk2, req);",
        "checker chk(a); assert property (@(posedge clk) a); endchecker chk: assert property (@(posedge clk) req);",
        "checker: assert property (@(posedge clk) req);",
        "let: assert property (@(posedge clk) req);",
        "default: assert property (@(posedge clk) req);",
        "clocking: assert property (@(posedge clk) req);",
        // Variable-length local capture/use landed
        // 2026-12-28.
        "sequence s; local int v; (req, v = count) ##[1:3] (count == v); endsequence assert property (@(posedge clk) s);",
        "property p; local int v; ((req, v = count) ##[1:3] grant) |-> (count == v); endproperty assert property (@(posedge clk) p);",
        "sequence s; local int v; (req ##[1:3] grant, v = count) ##1 (count == v); endsequence assert property (@(posedge clk) s);",
        "sequence s; local int v; (grant[->2], v = count) ##1 (count == v); endsequence assert property (@(posedge clk) s);",
    ];
    for src in ok {
        expand(&format!("{CENSUS}{src}"))
            .unwrap_or_else(|e| panic!("supported form refused: {src}: {e}"));
    }
    // A census leaf shadows the keyword table.
    expand(
        "census(eventually, and, req); \
         assert property (@(posedge clk) eventually |-> req); \
         assert property (@(posedge clk) and |-> req);",
    )
    .expect("census leaf named like a keyword still parses");
    println!("sva supported near-misses: {} parse", ok.len());
}
