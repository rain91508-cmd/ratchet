#!/usr/bin/env python3
"""Benchmark the Ratchet CL frontend emit path.

Runs the release frontend on the full stdlib tree and the canonical
pipeline model, measuring clean and warm (cache-hit) emit times.
"""
import argparse
import hashlib
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path


def run(cmd, cwd, env):
    t0 = time.perf_counter()
    proc = subprocess.run(cmd, cwd=cwd, env=env, text=True, capture_output=True)
    dt = time.perf_counter() - t0
    if proc.returncode != 0:
        sys.stderr.write(proc.stdout)
        sys.stderr.write(proc.stderr)
        raise SystemExit(f"command failed ({proc.returncode}): {' '.join(map(str, cmd))}")
    return dt, proc.stderr


def main():
    root = Path(__file__).resolve().parent.parent
    ap = argparse.ArgumentParser()
    ap.add_argument(
        "--binary",
        default=os.environ.get(
            "RATCHET_FRONTEND", str(root / "frontend/target/release/ratchet-frontend")
        ),
    )
    ap.add_argument("--check", action="store_true", help="fail if timings exceed thresholds")
    ap.add_argument(
        "--verify",
        action="store_true",
        help="regression gate: generated stubs must contain component "
        "definitions and pass cargo test (pipeline + stdlib tree)",
    )
    ap.add_argument("--max-stdlib-clean", type=float, default=5.0)
    ap.add_argument("--max-stdlib-warm", type=float, default=2.0)
    ap.add_argument("--max-pipeline-clean", type=float, default=1.0)
    ap.add_argument("--max-pipeline-warm", type=float, default=0.5)
    args = ap.parse_args()

    binary = Path(args.binary)
    if not binary.is_file():
        raise SystemExit(
            f"frontend binary not found: {binary}\n"
            "build it with: cd frontend && cargo build --release -p ratchet-frontend"
        )

    env = dict(os.environ)
    env["RATCHET_FRONTEND_TIMING"] = "1"
    results = {}

    # Workspace-local temp: /tmp is a small tmpfs on some hosts
    # and fills during stub linking.
    with tempfile.TemporaryDirectory(prefix=".ratchet-frontend-bench-", dir=root) as tmp:
        tmp = Path(tmp)
        stdlib_out = tmp / "stdlib"
        stdlib_cmd = [
            str(binary),
            "emit-tree",
            str(root / "crates/ratchet-stdlib/src/lib.rs"),
            str(stdlib_out),
        ]
        for label in ("clean", "warm"):
            if label == "clean":
                shutil.rmtree(stdlib_out, ignore_errors=True)
            dt, err = run(stdlib_cmd, root, env)
            results[f"stdlib {label}"] = dt
            print(f"stdlib {label}: {dt:.3f}s")
            for line in err.splitlines():
                if line.startswith("timing "):
                    print(f"  {line}")

        pipeline_out = tmp / "pipeline"
        pipeline_cmd = [
            str(binary),
            "emit",
            str(root / "crates/ratchet-stdlib/src/pipeline.rs"),
            str(pipeline_out),
            str(root / "frontend/ratchet-frontend/fixtures/m1_helpers.rs"),
        ]
        for label in ("clean", "warm"):
            if label == "clean":
                shutil.rmtree(pipeline_out, ignore_errors=True)
            dt, err = run(pipeline_cmd, root, env)
            results[f"pipeline {label}"] = dt
            print(f"pipeline {label}: {dt:.3f}s")
            for line in err.splitlines():
                if line.startswith("timing "):
                    print(f"  {line}")

        if args.verify:
            # Regression gate for generic/composite specialization:
            # definitions must be emitted (not just impls), foreign
            # queue components imported, specialized Self returns
            # fully generic-applied, and both stubs must test green.
            checks = {
                pipeline_out: [
                    "pub struct TopPipelineCL",
                    "use ratchet_stdlib::{BypassQueueCL, NormalQueueCL}",
                ],
                stdlib_out: [
                    "pub struct UpConverterCL",
                    "pub struct DownConverterCL",
                    # Batch 6: cl_new is frontend-compiled,
                    # so the stub no longer carries the
                    # `BypassQueueCL::<..>::cl_new` shim call;
                    # the generic definition itself is the
                    # specialization needle now.
                    "pub struct BypassQueueCL",
                ],
            }
            for out, needles in checks.items():
                # Monolithic or split workspace: search every
                # generated stub crate.
                stub = "\n".join(
                    p.read_text()
                    for p in [out / "src/lib.rs"]
                    + sorted(out.glob("crates/*/src/lib.rs"))
                )
                for needle in needles:
                    if needle not in stub:
                        raise SystemExit(f"verify FAIL: {needle!r} missing from {out} stub")
                if "*mut BypassQueueCL," in stub or "*mut NormalQueueCL," in stub:
                    raise SystemExit(f"verify FAIL: unapplied generic Self return in {out} stub")
                dt, _ = run(["cargo", "test", "-q"], out, env)
                print(f"verify {out.name}: stub definitions ok, cargo test ok ({dt:.3f}s)")

            # Lowercase const-pattern fixture: patterns naming
            # lowercase consts must match the const value, not
            # bind. Objects must exist (compiled, not rustc
            # fallback bodies, which would also pass the test).
            const_pat_out = tmp / "const-pat"
            const_pat_fixture = (
                root / "frontend/ratchet-frontend/fixtures/const_pat.rs"
            )
            run([str(binary), "check", str(const_pat_fixture)], root, env)
            run(
                [str(binary), "emit", str(const_pat_fixture), str(const_pat_out)],
                root,
                env,
            )
            for obj in (
                "model_ConstPatCL_up.o",
                "model_ConstPatCL_classify.o",
                "model_ConstPatCL_classify2.o",
                "model_ConstPatCL_classify3.o",
            ):
                if not (const_pat_out / obj).is_file():
                    raise SystemExit(
                        f"verify FAIL: const-pat object {obj} missing "
                        "(action fell back to rustc body)"
                    )
            dt, _ = run(["cargo", "test", "-q"], const_pat_out, env)
            print(f"verify const-pat: check+objects+cargo test ok ({dt:.3f}s)")

            # Nested-pattern fixture: testing subpatterns
            # inside enum-variant patterns must be guarded by
            # the outer variant test (field extraction is
            # null for a non-matching variant; Nova
            # snapshot_word segfaulted on non-vector
            # instructions). Objects must exist (compiled,
            # not rustc fallback bodies).
            nested_pat_out = tmp / "nested-pat"
            nested_pat_fixture = (
                root / "frontend/ratchet-frontend/fixtures/nested_pat.rs"
            )
            run([str(binary), "check", str(nested_pat_fixture)], root, env)
            run(
                [str(binary), "emit", str(nested_pat_fixture), str(nested_pat_out)],
                root,
                env,
            )
            for obj in (
                "model_NestedPatCL_up.o",
                "model_NestedPatCL_classify.o",
            ):
                if not (nested_pat_out / obj).is_file():
                    raise SystemExit(
                        f"verify FAIL: nested-pat object {obj} missing "
                        "(action fell back to rustc body)"
                    )
            dt, _ = run(["cargo", "test", "-q"], nested_pat_out, env)
            print(f"verify nested-pat: check+objects+cargo test ok ({dt:.3f}s)")

            # Deferred-let fixture: `let mut x = None;` /
            # `let mut c = Caller::unbound();` typed from
            # later-use evidence (Nova up_clear/bind_bank).
            # Objects must exist (compiled, not fallback).
            deferred_out = tmp / "deferred-let"
            deferred_fixture = (
                root / "frontend/ratchet-frontend/fixtures/deferred_let.rs"
            )
            run(
                [str(binary), "emit-tb", str(deferred_fixture), str(deferred_out)],
                root,
                env,
            )
            for obj in (
                "model_PairCL_up_clear.o",
                "model_method_PairCL_bind_bank.o",
                "model_method_PairCL_build.o",
            ):
                if not (deferred_out / obj).is_file():
                    raise SystemExit(
                        f"verify FAIL: deferred-let object {obj} missing "
                        "(deferred let fell back to rustc body)"
                    )
            dt, _ = run(["cargo", "test", "-q"], deferred_out, env)
            print(f"verify deferred-let: objects+cargo test ok ({dt:.3f}s)")

            # Generic plain-method fixture: build/bind_bank
            # with method const generics monomorphize per
            # call site (plaincall instances), inferred from
            # CompHandle<BankCL<SETS, WAYS>> argument types.
            generic_out = tmp / "generic-method"
            generic_fixture = (
                root / "frontend/ratchet-frontend/fixtures/generic_method.rs"
            )
            run(
                [str(binary), "emit-tb", str(generic_fixture), str(generic_out)],
                root,
                env,
            )
            for pat in (
                "model_plaincall_*PairCL_build__g4__2__1.o",
                "model_plaincall_*PairCL_build_inferred__g8__2.o",
                "model_plaincall_*PairCL_bind_bank__g4__2.o",
                "model_plaincall_*PairCL_bind_bank__g8__2.o",
            ):
                if not list(generic_out.glob(pat)):
                    raise SystemExit(
                        f"verify FAIL: generic-method object {pat} missing "
                        "(generic plain method fell back to rustc body)"
                    )
            dt, _ = run(["cargo", "test", "-q"], generic_out, env)
            print(f"verify generic-method: objects+cargo test ok ({dt:.3f}s)")

            # Alias-CompHandle fixture: generic-enum
            # inherent methods over CompHandle<Alias<C,G,H>>
            # (Nova L1CPredHandle::perf/counter_count) are
            # specialized per collected enum instantiation
            # (PredHandle<16, 8, 4> field), so the mangled
            # per-instantiation objects must exist.
            alias_out = tmp / "alias-handle"
            alias_fixture = (
                root / "frontend/ratchet-frontend/fixtures/alias_handle.rs"
            )
            run(
                [str(binary), "emit-tb", str(alias_fixture), str(alias_out)],
                root,
                env,
            )
            for obj in (
                "model_method_PredHandle__16__8__4_perf.o",
                "model_method_PredHandle__16__8__4_counter_count.o",
            ):
                if not (alias_out / obj).is_file():
                    raise SystemExit(
                        f"verify FAIL: alias-handle object {obj} missing "
                        "(alias CompHandle borrow fell back to rustc body)"
                    )
            dt, _ = run(["cargo", "test", "-q"], alias_out, env)
            print(f"verify alias-handle: objects+cargo test ok ({dt:.3f}s)")

            # Pure-duplicate fixture: a #[cl_pure] module
            # importing a duplicate-named struct (Nova
            # cl::types::TranslateReq) must resolve helper
            # signatures in the pure module's name map, not
            # to an opaque type. Helper objects must exist.
            pure_dup_out = tmp / "pure-dup"
            pure_dup_fixture = (
                root / "frontend/ratchet-frontend/fixtures/pure_dup.rs"
            )
            run(
                [str(binary), "emit-tb", str(pure_dup_fixture), str(pure_dup_out)],
                root,
                env,
            )
            for obj in (
                "model_helper___cl_helper_pure_eff_1.o",
                "model_helper___cl_helper_pure_build_2.o",
            ):
                if not (pure_dup_out / obj).is_file():
                    raise SystemExit(
                        f"verify FAIL: pure-dup object {obj} missing "
                        "(pure helper fell back on opaque duplicate type)"
                    )
            (pure_dup_out / "tests").mkdir(exist_ok=True)
            (pure_dup_out / "tests" / "pure_dup.rs").write_text(
                """
use retire_m0::ProbeCL;
#[test]
fn pure_dup_probe() {
    let mut c = ProbeCL::cl_new();
    // build(tag, 3) sets mprv/mpp=0, so eff == 0.
    assert_eq!(c.probe(7), 7);
    assert_eq!(c.probe(5), 12);
}
"""
            )
            dt, _ = run(["cargo", "test", "-q"], pure_dup_out, env)
            print(f"verify pure-dup: objects+cargo test ok ({dt:.3f}s)")

            # Env-latency fixture: std::env::var + ok +
            # and_then + parse::<usize> + unwrap_or + max
            # (Nova CacheHierConfig::env_latency) compiles
            # through the __cl_host_env_var host import.
            # The plain-method object must exist, and the
            # stub test drives set/unset/invalid env values
            # plus parse edge cases through compiled code.
            env_out = tmp / "env-latency"
            env_fixture = (
                root / "frontend/ratchet-frontend/fixtures/env_latency.rs"
            )
            run(
                [str(binary), "emit-tb", str(env_fixture), str(env_out)],
                root,
                env,
            )
            for obj in (
                "model_method_Config_env_latency.o",
                "model_method_Config_from_env.o",
                "model_method_Config_parse_i64.o",
            ):
                if not (env_out / obj).is_file():
                    raise SystemExit(
                        f"verify FAIL: env-latency object {obj} missing "
                        "(env/parse chain fell back to rustc body)"
                    )
            (env_out / "tests").mkdir(exist_ok=True)
            (env_out / "tests" / "env_latency.rs").write_text(
                """
use retire_m0::{Config, ProbeCL};
#[test]
fn env_latency_and_parse() {
    std::env::remove_var("RATCHET_FIXTURE_IC_LAT");
    std::env::remove_var("RATCHET_FIXTURE_PL2_LAT");
    let c = Config::from_env();
    assert_eq!((c.ic_mem_latency, c.pl2_mem_latency), (20, 30));
    std::env::set_var("RATCHET_FIXTURE_IC_LAT", "7");
    std::env::set_var("RATCHET_FIXTURE_PL2_LAT", "0");
    let c = Config::from_env();
    assert_eq!((c.ic_mem_latency, c.pl2_mem_latency), (7, 1));
    std::env::set_var("RATCHET_FIXTURE_IC_LAT", "bogus");
    std::env::set_var("RATCHET_FIXTURE_PL2_LAT", "-3");
    let c = Config::from_env();
    assert_eq!((c.ic_mem_latency, c.pl2_mem_latency), (20, 30));
    let mut p = ProbeCL::cl_new();
    assert_eq!(p.probe(), 1);
    std::env::remove_var("RATCHET_FIXTURE_IC_LAT");
    std::env::remove_var("RATCHET_FIXTURE_PL2_LAT");
    assert_eq!(Config::parse_i64("+42"), 42);
    assert_eq!(Config::parse_i64("-9223372036854775808"), i64::MIN);
    assert_eq!(Config::parse_i64("9223372036854775807"), i64::MAX);
    assert_eq!(Config::parse_i64("9223372036854775808"), -999);
    assert_eq!(Config::parse_i64("-9223372036854775809"), -999);
    assert_eq!(Config::parse_i64(""), -999);
    assert_eq!(Config::parse_i64("+"), -999);
    assert_eq!(Config::parse_i64("-"), -999);
    assert_eq!(Config::parse_i64("12x"), -999);
    assert_eq!(Config::parse_i64(" 12"), -999);
    assert_eq!(Config::parse_i64("0007"), 7);
    assert_eq!(Config::parse_u8("255"), 255);
    assert_eq!(Config::parse_u8("256"), 1000);
    assert_eq!(Config::parse_u8("-1"), 1000);
}
"""
            )
            dt, _ = run(["cargo", "test", "-q"], env_out, env)
            print(f"verify env-latency: objects+cargo test ok ({dt:.3f}s)")

            # Struct-update fixture: `Entry { head, ..BASE }`
            # unlisted fields must come from BASE (const and
            # variable), not temp-slot residue (Nova LSQ
            # CoreSqEntry { ..CORE_SQ_EMPTY } tail leak).
            struct_rest_out = tmp / "struct-rest"
            struct_rest_fixture = (
                root / "frontend/ratchet-frontend/fixtures/struct_rest.rs"
            )
            run(
                [str(binary), "emit-tb", str(struct_rest_fixture), str(struct_rest_out)],
                root,
                env,
            )
            if not (struct_rest_out / "model_method_Builder_build.o").is_file():
                raise SystemExit(
                    "verify FAIL: struct-rest object "
                    "model_method_Builder_build.o missing "
                    "(struct-update literal fell back to rustc body)"
                )
            (struct_rest_out / "tests").mkdir(exist_ok=True)
            (struct_rest_out / "tests" / "struct_rest.rs").write_text(
                """
use retire_m0::{Builder, Config};
#[test]
fn struct_update_rest_fields() {
    assert_eq!(Builder::build(7), 0x20ab60);
    let c = Config::from_env();
    assert_eq!(
        (c.ic_latency, c.pl2_latency, c.max_cycles, c.seed),
        (7, 20, 1000000, 42)
    );
}
"""
            )
            dt, _ = run(["cargo", "test", "-q"], struct_rest_out, env)
            print(f"verify struct-rest: objects+cargo test ok ({dt:.3f}s)")

            # Pure-UFCS fixture: `pure::Wire::step(w, ..)`,
            # `pure::Packer::<2>::put_step(p, ..)`,
            # `pure::Op::opcode(op)` through a #[cl_pure]
            # re-export module (Nova CHI flit/wire shape)
            # resolve with the receiver as first argument;
            # Result<Self> / (Self, u64) plaincall returns
            # substitute the exact instantiation.
            pure_ufcs_out = tmp / "pure-ufcs"
            pure_ufcs_fixture = (
                root / "frontend/ratchet-frontend/fixtures/pure_ufcs.rs"
            )
            run(
                [str(binary), "emit-tb", str(pure_ufcs_fixture), str(pure_ufcs_out)],
                root,
                env,
            )
            for obj in (
                "model_ProbeCL_up.o",
                "model_method_Builder_build.o",
                "model_method_Wire_configure_step.o",
                "model_method_Flit_encode.o",
                "model_method_Flit_decode.o",
                "model_plaincall___cl_plaincall_Packer__2_put_step.o",
                "model_plaincall___cl_plaincall_Unpacker__2_get_step.o",
                "model_const_BIG_STATE_EMPTY.o",
            ):
                if not (pure_ufcs_out / obj).is_file():
                    raise SystemExit(
                        f"verify FAIL: pure-ufcs object {obj} missing "
                        "(pure::Type::method UFCS call fell back)"
                    )
            (pure_ufcs_out / "tests").mkdir(exist_ok=True)
            (pure_ufcs_out / "tests" / "pure_ufcs.rs").write_text(
                """
use retire_m0::{Builder, ProbeCL};
#[test]
fn pure_ufcs_round_trip() {
    assert_eq!(Builder::build(0x1234), 0x0701_0000_0000_1235);
    let mut p = ProbeCL::cl_new();
    p.up();
    assert_eq!(p.total, 1);
    assert_eq!(p.wire.node, 3);
    assert_eq!(p.wire.live, 1);
}
"""
            )
            dt, _ = run(["cargo", "test", "-q"], pure_ufcs_out, env)
            print(f"verify pure-ufcs: objects+cargo test ok ({dt:.3f}s)")

            # copy_from_slice fixture: &Vec<T> (and every other
            # deref-coercion source form) must copy element
            # data, not the {cap, ptr, len} header (WHAT
            # ratchet-picorv32 firmware load); untyped array
            # literals take the destination element type;
            # length mismatch panics instead of over-reading.
            copy_slice_out = tmp / "copy-from-slice"
            copy_slice_fixture = (
                root
                / "frontend/ratchet-frontend/fixtures/copy_from_slice.rs"
            )
            run(
                [str(binary), "emit-tb", str(copy_slice_fixture), str(copy_slice_out)],
                root,
                env,
            )
            for obj in (
                "model_method_Builder_build.o",
                "model_method_Builder_mismatch.o",
            ):
                if not (copy_slice_out / obj).is_file():
                    raise SystemExit(
                        f"verify FAIL: copy-from-slice object {obj} missing "
                        "(copy_from_slice fell back to rustc body)"
                    )
            (copy_slice_out / "tests").mkdir(exist_ok=True)
            (copy_slice_out / "tests" / "copy_from_slice.rs").write_text(
                """
use retire_m0::{Builder, ProbeCL};
#[test]
fn copy_from_slice_variants() {
    assert_eq!(Builder::build(7), 0x99af_d920_faf3_fff0);
    let mut p = ProbeCL::cl_new();
    p.up();
    assert_eq!(p.total, 1);
}
#[test]
fn copy_from_slice_length_mismatch_faults() {
    // Plain-method stub wrappers ignore fault codes
    // (pre-existing; the NO_STUB host surfaces them), so
    // check the compiled symbol's fault return directly:
    // a length mismatch must fault, never over-read.
    extern "C" {
        fn __cl_method_Builder_mismatch(
            s: *mut u8,
            out: *mut u8,
            desc: *const u8,
        ) -> i32;
    }
    let mut out = 0u64;
    let code = unsafe {
        __cl_method_Builder_mismatch(
            std::ptr::null_mut(),
            &mut out as *mut u64 as *mut u8,
            &retire_m0::__CL_LAYOUTS as *const retire_m0::Layouts as *const u8,
        )
    };
    assert_ne!(code, 0, "length mismatch must fault");
}
"""
            )
            dt, _ = run(["cargo", "test", "-q"], copy_slice_out, env)
            print(f"verify copy-from-slice: objects+cargo test ok ({dt:.3f}s)")

            # Derived-rdy fixture (batch 5b): compiled
            # __cl_RdyCL___cl_rdy_* must agree with the
            # derive-generated typed __cl_rdy_* over
            # slot/batch/family/helper states. Objects must
            # exist (compiled, not rdy_fallbacks).
            rdy_out = tmp / "rdy"
            rdy_fixture = root / "frontend/ratchet-frontend/fixtures/rdy.rs"
            run([str(binary), "emit", str(rdy_fixture), str(rdy_out)], root, env)
            for obj in (
                "model_rdy_RdyCL_enq.o",
                "model_rdy_RdyCL_enq_batch.o",
                "model_rdy_RdyCL_enq_lane.o",
                "model_rdy_RdyCL_enq_aux.o",
            ):
                if not (rdy_out / obj).is_file():
                    raise SystemExit(
                        f"verify FAIL: rdy object {obj} missing "
                        "(derived rdy fell back)"
                    )
            (rdy_out / "tests").mkdir(exist_ok=True)
            (rdy_out / "tests" / "rdy_diff.rs").write_text(
                """
use retire_m0::RdyCL;
extern "C" {
    fn __cl_RdyCL___cl_rdy_enq(s: *const u8, out: *mut u8, desc: *const u8) -> i32;
    fn __cl_RdyCL___cl_rdy_enq_batch(s: *const u8, out: *mut u8, desc: *const u8) -> i32;
    fn __cl_RdyCL___cl_rdy_enq_lane(s: *const u8, idx: *const u8, out: *mut u8, desc: *const u8) -> i32;
    fn __cl_RdyCL___cl_rdy_enq_aux(s: *const u8, out: *mut u8, desc: *const u8) -> i32;
}
fn desc() -> *const u8 {
    &retire_m0::__CL_LAYOUTS as *const retire_m0::Layouts as *const u8
}
fn call(f: unsafe extern "C" fn(*const u8, *mut u8, *const u8) -> i32, c: &RdyCL) -> bool {
    let mut out = false;
    let code = unsafe { f(c as *const RdyCL as *const u8, &mut out as *mut bool as *mut u8, desc()) };
    assert_eq!(code, 0);
    out
}
#[test]
fn compiled_rdy_matches_typed() {
    let mut c = RdyCL::cl_new();
    for count in [0u32, 9, 10, 11] {
        c.count = count;
        assert_eq!(call(__cl_RdyCL___cl_rdy_enq, &c), c.__cl_rdy_enq(), "enq count={count}");
    }
    c.count = 0;
    c.req.set(1);
    assert_eq!(call(__cl_RdyCL___cl_rdy_enq, &c), c.__cl_rdy_enq());
    assert!(!c.__cl_rdy_enq());
    let _ = c.req.consume();
    assert_eq!(call(__cl_RdyCL___cl_rdy_enq, &c), c.__cl_rdy_enq());
    assert!(c.__cl_rdy_enq());
    for n in 0..=4u32 {
        assert_eq!(call(__cl_RdyCL___cl_rdy_enq_batch, &c), c.__cl_rdy_enq_batch(), "batch len={n}");
        if n < 4 { c.batch.push(n); }
    }
    assert!(!c.__cl_rdy_enq_batch());
    for idx in 0..3usize {
        let mut out = false;
        let code = unsafe {
            __cl_RdyCL___cl_rdy_enq_lane(
                &c as *const RdyCL as *const u8,
                &idx as *const usize as *const u8,
                &mut out as *mut bool as *mut u8,
                desc(),
            )
        };
        assert_eq!(code, 0);
        assert_eq!(out, c.__cl_rdy_enq_lane(idx), "lane {idx}");
    }
    c.lanes[1].set(7);
    let idx = 1usize;
    let mut out = true;
    let code = unsafe {
        __cl_RdyCL___cl_rdy_enq_lane(
            &c as *const RdyCL as *const u8,
            &idx as *const usize as *const u8,
            &mut out as *mut bool as *mut u8,
            desc(),
        )
    };
    assert_eq!(code, 0);
    assert_eq!(out, c.__cl_rdy_enq_lane(1));
    assert!(!out);
    assert_eq!(call(__cl_RdyCL___cl_rdy_enq_aux, &c), c.__cl_rdy_enq_aux());
    c.aux.set(3);
    assert_eq!(call(__cl_RdyCL___cl_rdy_enq_aux, &c), c.__cl_rdy_enq_aux());
    assert!(!c.__cl_rdy_enq_aux());
}
"""
            )
            dt, _ = run(["cargo", "test", "-q", "--test", "rdy_diff"], rdy_out, env)
            print(f"verify rdy: compiled vs typed rdy differential ok ({dt:.3f}s)")

            # Fault-code collision auto-salt fixture: forced
            # unsalted collisions must resolve by salting
            # only the colliding entries, fault table exact,
            # warm re-emit byte-identical, and toggling the
            # knob off in the same out dir must revert to
            # the normal unsalted objects.
            fault_out = tmp / "fault-collision"
            fault_fixture = (
                root / "frontend/ratchet-frontend/fixtures/fault_collision.rs"
            )
            fault_env = dict(env)
            fault_env["RATCHET_FRONTEND_FAULT_COLLISION_TEST"] = "1"

            def fault_snapshot(out):
                snap = {}
                for p in sorted(out.glob("model_*.o")):
                    snap[p.name] = hashlib.sha256(p.read_bytes()).hexdigest()
                snap["src/lib.rs"] = hashlib.sha256(
                    (out / "src/lib.rs").read_bytes()
                ).hexdigest()
                return snap

            run(
                [str(binary), "emit", str(fault_fixture), str(fault_out)],
                root,
                fault_env,
            )
            stub = (fault_out / "src/lib.rs").read_text()
            import re as _re

            arms = _re.findall(r'(\d+) => "fault (alpha|beta|gamma)"', stub)
            if sorted(m for _, m in arms) != ["alpha", "beta", "gamma"]:
                raise SystemExit(f"verify FAIL: fault arms {arms}")
            if len({c for c, _ in arms}) != 3:
                raise SystemExit(f"verify FAIL: fault codes not distinct {arms}")
            if dict((m, c) for c, m in arms)["alpha"] != "1000000":
                raise SystemExit(
                    f"verify FAIL: keeper alpha renumbered {arms}"
                )
            snap1 = fault_snapshot(fault_out)
            dt, _ = run(["cargo", "test", "-q"], fault_out, fault_env)
            run(
                [str(binary), "emit", str(fault_fixture), str(fault_out)],
                root,
                fault_env,
            )
            if fault_snapshot(fault_out) != snap1:
                raise SystemExit("verify FAIL: salted warm re-emit not identical")
            run(
                [str(binary), "emit", str(fault_fixture), str(fault_out)],
                root,
                env,
            )
            dt2, _ = run(["cargo", "test", "-q"], fault_out, env)
            print(
                "verify fault-collision: auto-salt exact, warm identical, "
                f"knob-off revert ok ({dt + dt2:.3f}s)"
            )

            # Resident memo eviction: serve session with
            # memo caps forced tiny (constant eviction) must
            # produce byte-identical output to one-shot
            # emits across toggle edits; instantiation
            # per-key cache files must prune to the cap.
            evict_model = tmp / "evict-model.rs"
            evict_src = const_pat_fixture.read_text()
            evict_model.write_text(evict_src)
            evict_out = tmp / "evict-serve"
            evict_env = dict(env)
            evict_env["RATCHET_FRONTEND_MEMO_MAX_ENTRIES"] = "2"
            evict_env["RATCHET_FRONTEND_MEMO_MAX_BYTES"] = "1024"
            proc = subprocess.Popen(
                [str(binary), "serve", "emit", str(evict_model), str(evict_out)],
                cwd=root,
                env=evict_env,
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                text=True,
            )
            try:
                ready = proc.stdout.readline()
                if not ready.startswith("ready ok"):
                    raise SystemExit(f"verify FAIL: evict serve {ready!r}")
                snap_a = fault_snapshot(evict_out)
                for edited in (
                    evict_src.replace("magic_op: u32 = 7", "magic_op: u32 = 8"),
                    evict_src,
                ):
                    evict_model.write_text(edited)
                    proc.stdin.write("emit\n")
                    proc.stdin.flush()
                    reply = proc.stdout.readline()
                    if not reply.startswith("ok"):
                        raise SystemExit(f"verify FAIL: evict emit {reply!r}")
                    ref_out = tmp / "evict-ref"
                    shutil.rmtree(ref_out, ignore_errors=True)
                    run(
                        [str(binary), "emit", str(evict_model), str(ref_out)],
                        root,
                        env,
                    )
                    if fault_snapshot(evict_out) != fault_snapshot(ref_out):
                        raise SystemExit(
                            "verify FAIL: eviction session output differs "
                            "from one-shot"
                        )
                if fault_snapshot(evict_out) != snap_a:
                    raise SystemExit("verify FAIL: toggle-back output differs")
            finally:
                try:
                    proc.stdin.write("quit\n")
                    proc.stdin.flush()
                    proc.wait(timeout=30)
                except Exception:
                    proc.kill()
            print("verify resident-eviction: tiny-cap serve byte-identical")

            inst_out = tmp / "inst-prune"
            inst_cache = inst_out / ".ratchet-cache"
            inst_cache.mkdir(parents=True)
            for i in range(20):
                fake = inst_cache / f"model_instantiations_{i:016x}.json"
                fake.write_text("[0,[]]")
                os.utime(fake, (1_000_000 + i, 1_000_000 + i))
            inst_env = dict(env)
            inst_env["RATCHET_FRONTEND_INST_CACHE_MAX_FILES"] = "4"
            run(
                [str(binary), "emit", str(const_pat_fixture), str(inst_out)],
                root,
                inst_env,
            )
            remaining = list(inst_cache.glob("model_instantiations_*.json"))
            if len(remaining) > 4:
                raise SystemExit(
                    f"verify FAIL: instantiation cache not pruned "
                    f"({len(remaining)} files)"
                )
            print(
                f"verify instantiation-prune: {len(remaining)} files <= cap 4"
            )

            # Response-file relink gate: a body-only model edit
            # must leave the stub byte-identical, change one
            # object, and relink the test binary without
            # recompiling the stub lib crate.
            def test_binary(out):
                # Cargo layout varies by version: deps/ or
                # build/<pkg>/<hash>/out/.
                cands = [
                    p
                    for pat in ("target/debug/deps/m0-*", "target/debug/build/*/*/out/m0-*")
                    for p in out.glob(pat)
                    if p.is_file() and p.suffix == ""
                ]
                return max(cands, key=lambda p: p.stat().st_mtime) if cands else None

            stub_files = [pipeline_out / "src/lib.rs"] + sorted(
                pipeline_out.glob("crates/*/src/lib.rs"))
            lib_hash = {
                p: hashlib.sha256(p.read_bytes()).hexdigest()
                for p in stub_files
            }
            lib_mtime = {p: p.stat().st_mtime_ns for p in stub_files}
            bin_before = test_binary(pipeline_out)
            if bin_before is None:
                raise SystemExit("verify FAIL: pipeline test binary not found")
            bin_mtime = bin_before.stat().st_mtime_ns
            rsp = (pipeline_out / "objects.rsp").read_text().splitlines()
            if not rsp or not all(Path(line.strip('\"')).is_absolute() for line in rsp):
                raise SystemExit("verify FAIL: objects.rsp missing or non-absolute")
            build_rs = (pipeline_out / "build.rs").read_text()
            if "rerun-if-changed={}" in build_rs or "objects.rsp" not in build_rs:
                raise SystemExit("verify FAIL: build.rs is not response-file based")

            model_copy = tmp / "pipeline_body_edit.rs"
            src = (root / "crates/ratchet-stdlib/src/pipeline.rs").read_text()
            edited = src.replace(
                "self.stall_cycles_next.set(self.stall_cycles + 1);",
                "self.stall_cycles_next.set(self.stall_cycles + 2);",
                1,
            )
            if edited == src:
                raise SystemExit("verify FAIL: body-edit anchor not found in pipeline.rs")
            model_copy.write_text(edited)
            run(
                [
                    str(binary),
                    "emit",
                    str(model_copy),
                    str(pipeline_out),
                    str(root / "frontend/ratchet-frontend/fixtures/m1_helpers.rs"),
                ],
                root,
                env,
            )
            for p in stub_files:
                if hashlib.sha256(p.read_bytes()).hexdigest() != lib_hash[p]:
                    raise SystemExit(
                        f"verify FAIL: body-only edit changed stub {p}")
                if p.stat().st_mtime_ns != lib_mtime[p]:
                    raise SystemExit(
                        f"verify FAIL: body-only edit touched stub {p}")
            dt, err = run(["cargo", "test", "--no-run", "-v"], pipeline_out, env)
            # Verbose rustc lines: the lib crate must not be
            # recompiled; only the test crate relinks.
            lib_rustc = [
                line
                for line in err.splitlines()
                if "rustc" in line and "src/lib.rs" in line and "--crate-type lib" in line
            ]
            if lib_rustc:
                raise SystemExit("verify FAIL: stub lib crate recompiled on body-only edit")
            bin_after = test_binary(pipeline_out)
            if bin_after is None or bin_after.stat().st_mtime_ns <= bin_mtime:
                raise SystemExit("verify FAIL: test binary not relinked on body-only edit")
            # The edited body changes stall semantics, so
            # revert and re-emit before the final test run
            # (a second object-change relink).
            model_copy.write_text(src)
            run(
                [
                    str(binary),
                    "emit",
                    str(model_copy),
                    str(pipeline_out),
                    str(root / "frontend/ratchet-frontend/fixtures/m1_helpers.rs"),
                ],
                root,
                env,
            )
            dt, _ = run(["cargo", "test", "-q"], pipeline_out, env)
            print(
                "verify relink: body-only edit relinked test binary "
                f"without stub recompile, cargo test ok ({dt:.3f}s)"
            )

    if args.check:
        limits = {
            "stdlib clean": args.max_stdlib_clean,
            "stdlib warm": args.max_stdlib_warm,
            "pipeline clean": args.max_pipeline_clean,
            "pipeline warm": args.max_pipeline_warm,
        }
        failed = False
        for key, limit in limits.items():
            if results[key] > limit:
                print(f"FAIL {key}: {results[key]:.3f}s > {limit:.3f}s", file=sys.stderr)
                failed = True
        if failed:
            raise SystemExit(1)


if __name__ == "__main__":
    main()
