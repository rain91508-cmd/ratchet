#!/usr/bin/env python3
"""Benchmark the Ratchet CL frontend emit path.

Runs the release frontend on the full stdlib tree and the canonical
pipeline model, measuring clean and warm (cache-hit) emit times.
"""
import argparse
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

    with tempfile.TemporaryDirectory(prefix="ratchet-frontend-bench-") as tmp:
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
                    "BypassQueueCL::<crate::pipeline::FetchPkt, 2>::construct()",
                ],
            }
            for out, needles in checks.items():
                stub = (out / "src/lib.rs").read_text()
                for needle in needles:
                    if needle not in stub:
                        raise SystemExit(f"verify FAIL: {needle!r} missing from {out} stub")
                if "*mut BypassQueueCL," in stub or "*mut NormalQueueCL," in stub:
                    raise SystemExit(f"verify FAIL: unapplied generic Self return in {out} stub")
                dt, _ = run(["cargo", "test", "-q"], out, env)
                print(f"verify {out.name}: stub definitions ok, cargo test ok ({dt:.3f}s)")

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
