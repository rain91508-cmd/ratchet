#!/usr/bin/env python3
"""Random-edits oracle for the frontend parse/object caches.

Borrowed from rattle's driver/tests/random_edits: incremental
output must byte-equal a clean one-shot build. Applies a
seeded random sequence of edits (body, const, comment,
fallback/shim body, whitespace) to a copy of the pipeline
model + helpers; after each edit, emits incrementally
(persistent out dir, parse cache on) and cleanly (fresh out
dir, RATCHET_FRONTEND_NO_PARSE_CACHE=1), and compares the
stub and every model object byte-for-byte.
"""
import argparse
import hashlib
import os
import random
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path


def digest_tree(out: Path):
    result = {}
    # Monolithic stub (src/lib.rs) or split workspace
    # (crates/*/src/lib.rs + Cargo.tomls): digest every
    # generated stub file so incremental vs clean must
    # agree on the whole layout, not just the main crate.
    for stub in sorted(out.glob("src/lib.rs")) + sorted(
        out.glob("crates/*/src/lib.rs")
    ) + sorted(out.glob("crates/*/Cargo.toml")) + [out / "Cargo.toml"]:
        if stub.is_file():
            result[str(stub.relative_to(out))] = hashlib.sha256(
                stub.read_bytes()).hexdigest()
    for obj in sorted(out.glob("model_*.o")):
        result[obj.name] = hashlib.sha256(obj.read_bytes()).hexdigest()
    return result


def emit(binary, model, helpers, out, env):
    proc = subprocess.run(
        [str(binary), "emit", str(model), str(out), str(helpers)],
        env=env, text=True, capture_output=True,
    )
    if proc.returncode != 0:
        sys.stderr.write(proc.stdout)
        sys.stderr.write(proc.stderr)
        raise SystemExit(f"emit failed ({proc.returncode}) for {out}")


# Each edit toggles between two states so random sequences
# stay valid. (file, a, b)
EDITS = [
    # Action body (compiled): stub must not change, object must.
    ("pipeline", "self.stall_cycles_next.set(self.stall_cycles + 1);",
     "self.stall_cycles_next.set(self.stall_cycles + 2);"),
    # Const header: stub + layouts may change.
    ("pipeline", "pub const DIV_LATENCY: u32 = 6;",
     "pub const DIV_LATENCY: u32 = 7;"),
    # Comment only: nothing may change.
    ("helpers", "// M1 test helpers", "// M1 test helpers (edited)"),
    # Helper/action body in second file.
    ("helpers", "self.got.consume();\n            self.count += 1;",
     "self.got.consume();\n            self.count += 2;"),
    # Plain construct body (shim/fallback surface).
    ("helpers", "impl SinkFetchCL {\n    pub fn construct() -> Self {\n        Self::cl_new()\n    }",
     "impl SinkFetchCL {\n    pub fn construct() -> Self {\n        let s = Self::cl_new();\n        s\n    }"),
    # Whitespace inside a body.
    ("pipeline", "            self.count += 1;",
     "            self.count  +=  1;"),
]


def apply_edit(files, idx):
    name, a, b = EDITS[idx]
    path = files[name]
    text = path.read_text()
    if a in text:
        path.write_text(text.replace(a, b, 1))
        return f"{name}: {a[:40]!r} -> {b[:40]!r}"
    if b in text:
        path.write_text(text.replace(b, a, 1))
        return f"{name}: {b[:40]!r} -> {a[:40]!r}"
    raise SystemExit(f"edit {idx} anchor not found in {path}")


def main():
    root = Path(__file__).resolve().parent.parent
    ap = argparse.ArgumentParser()
    ap.add_argument("--binary", default=os.environ.get(
        "RATCHET_FRONTEND", str(root / "frontend/target/release/ratchet-frontend")))
    ap.add_argument("--seed", type=int, default=20261226)
    ap.add_argument("--steps", type=int, default=12)
    args = ap.parse_args()
    binary = Path(args.binary)
    if not binary.is_file():
        raise SystemExit(f"frontend binary not found: {binary}")

    rng = random.Random(args.seed)
    with tempfile.TemporaryDirectory(prefix=".ratchet-frontend-oracle-", dir=root) as tmp:
        tmp = Path(tmp)
        files = {
            "pipeline": tmp / "pipeline.rs",
            "helpers": tmp / "m1_helpers.rs",
        }
        shutil.copy(root / "crates/ratchet-stdlib/src/pipeline.rs", files["pipeline"])
        shutil.copy(
            root / "frontend/ratchet-frontend/fixtures/m1_helpers.rs", files["helpers"])
        inc_out = tmp / "inc"
        env_inc = dict(os.environ)
        env_inc.pop("RATCHET_FRONTEND_NO_PARSE_CACHE", None)
        env_inc.pop("RATCHET_FRONTEND_NO_EXPAND_CACHE", None)
        env_inc.pop("RATCHET_FRONTEND_NO_MODEL_CACHE", None)
        env_inc.pop("RATCHET_FRONTEND_NO_PATCH_CACHE", None)
        env_clean = dict(os.environ)
        env_clean["RATCHET_FRONTEND_NO_PARSE_CACHE"] = "1"
        env_clean["RATCHET_FRONTEND_NO_EXPAND_CACHE"] = "1"
        env_clean["RATCHET_FRONTEND_NO_MODEL_CACHE"] = "1"
        env_clean["RATCHET_FRONTEND_NO_PATCH_CACHE"] = "1"

        for step in range(args.steps + 1):
            if step > 0:
                desc = apply_edit(files, rng.randrange(len(EDITS)))
            else:
                desc = "initial"
            emit(binary, files["pipeline"], files["helpers"], inc_out, env_inc)
            clean_out = tmp / f"clean{step}"
            emit(binary, files["pipeline"], files["helpers"], clean_out, env_clean)
            inc = digest_tree(inc_out)
            clean = digest_tree(clean_out)
            if inc != clean:
                keys = sorted(set(inc) | set(clean))
                diff = [k for k in keys if inc.get(k) != clean.get(k)]
                raise SystemExit(
                    f"oracle mismatch at step {step} ({desc}): {diff}")
            print(f"step {step}: ok ({desc}) stub={inc.get('src/lib.rs','')[:12]} "
                  f"objects={len(inc) - 1}")
    print(f"oracle: {args.steps + 1} states byte-identical (seed {args.seed})")


if __name__ == "__main__":
    main()
