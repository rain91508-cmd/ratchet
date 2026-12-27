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
                    "BypassQueueCL::<",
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
