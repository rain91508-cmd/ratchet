#!/usr/bin/env python3
"""Summary differential (batch 5b): frontend-derived action
summaries/guards vs ratchet-derive expansion registration
tokens, on the stdlib tree and (when present) Nova.

The frontend binary's `summary-differential-tree[-tb]`
command parses the model (summaries derived into
ActionDef), expands every cl_impl with ratchet-derive, and
compares summary/guard-summary/vis/family/guard-expr token
streams per registered action. Latency registrations are
counted but not token-compared (their summary is built in
a variable); see stub::summary_differential.
"""
import argparse
import os
import subprocess
import sys
from pathlib import Path


def run(binary, cmd, model):
    proc = subprocess.run(
        [str(binary), cmd, str(model)], text=True, capture_output=True
    )
    sys.stdout.write(proc.stdout)
    sys.stderr.write(proc.stderr)
    if proc.returncode != 0:
        raise SystemExit(f"{cmd} {model} failed ({proc.returncode})")


def main():
    root = Path(__file__).resolve().parent.parent
    ap = argparse.ArgumentParser()
    ap.add_argument(
        "--binary",
        default=os.environ.get(
            "RATCHET_FRONTEND", str(root / "frontend/target/release/ratchet-frontend")
        ),
    )
    ap.add_argument(
        "--nova",
        default=str(root.parent / "nova/src/lib.rs"),
        help="Nova lib.rs (skipped when absent)",
    )
    args = ap.parse_args()
    binary = Path(args.binary)
    if not binary.is_file():
        raise SystemExit(
            f"frontend binary not found: {binary}\n"
            "build it with: cd frontend && cargo build --release -p ratchet-frontend"
        )
    run(binary, "summary-differential-tree", root / "crates/ratchet-stdlib/src/lib.rs")
    nova = Path(args.nova)
    if nova.is_file():
        run(binary, "summary-differential-tree-tb", nova)
    else:
        print(f"nova not found at {nova}; stdlib only")


if __name__ == "__main__":
    main()
