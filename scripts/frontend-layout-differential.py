#!/usr/bin/env python3
"""Canonical-vs-rustc layout differential (batch 3).

Compares the frontend-computed canonical layout exported in
a wasm sidecar (runtime.layout_fields / runtime.types)
against the descriptor values the generated stub actually
produces (rustc size_of!/offset_of! for unmigrated types,
frontend literals for migrated types), extracted by building
a tiny example against the native emit's stub crate.

Hard failures:
  - a migrated / known-value descriptor field whose stub
    value differs from the frontend literal (the literal
    would silently change compiled-code behavior);
  - a covered type with a descriptor field that has no
    canonical value.

Everything else is reported, not failed: canonical layout
is expected to diverge from rustc layout for unmigrated
classes (tagged unions vs niche packing, declaration order
vs field reordering, Pending/Caller runtime shapes). The
counts by field kind and type kind are the migration
surface for later batches.

Usage (Nova):
  ratchet-frontend emit-tree-tb-wasm ~/workspace/nova/src/lib.rs /tmp/nova.wasm
  ratchet-frontend emit-tree-tb     ~/workspace/nova/src/lib.rs /tmp/nova-native
  scripts/frontend-layout-differential.py \\
      --sidecar /tmp/nova.wasm.json --stub-dir /tmp/nova-native

The stub dir is scratch: an examples/layouts.rs extractor
is written into it and cargo builds there.
"""
import argparse
import ast
import collections
import json
import os
import re
import subprocess
import sys
from pathlib import Path


def type_kind(ty):
    return ty if isinstance(ty, str) else next(iter(ty))


SUFFIXES = [
    ".elem_size", ".elem_align", ".payload_size", ".payload_align",
    ".arg_size", ".arg_align", ".ret_size", ".ret_align",
    ".size", ".align", ".len", ".width",
]
FIELD_RE = re.compile(r"\.(f\.[^.]+\.off|v\.[^.]+\.tag|f\d+\.(off|size|align))$")


def field_type_key(key):
    """ty.<type-key>.<field> -> <type-key>."""
    rest = key[3:] if key.startswith("ty.") else key
    m = FIELD_RE.search(rest)
    if m:
        return rest[: m.start()]
    for suf in SUFFIXES:
        if rest.endswith(suf):
            return rest[: -len(suf)]
    return rest


def extract_descriptor(stub_dir):
    examples = stub_dir / "examples"
    examples.mkdir(exist_ok=True)
    (examples / "layouts.rs").write_text(
        'fn main(){println!("{:?}", retire_m0::__CL_LAYOUTS.0);}'
    )
    env = dict(os.environ)
    env.setdefault("PATH", os.environ.get("PATH", ""))
    cargo = "cargo"
    home_cargo = Path.home() / ".cargo/bin/cargo"
    if home_cargo.is_file():
        cargo = str(home_cargo)
    r = subprocess.run(
        [cargo, "run", "-q", "--manifest-path", str(stub_dir / "Cargo.toml"),
         "--example", "layouts"],
        capture_output=True, text=True, env=env,
    )
    if r.returncode != 0:
        sys.stderr.write(r.stdout)
        sys.stderr.write(r.stderr[-4000:])
        raise SystemExit("descriptor extraction failed")
    return ast.literal_eval(r.stdout.strip())


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--sidecar", required=True)
    ap.add_argument("--stub-dir", required=True)
    ap.add_argument("--json", help="write the full report as JSON here")
    ap.add_argument("--examples", type=int, default=5,
                    help="divergence examples kept per field kind")
    args = ap.parse_args()

    sidecar = json.loads(Path(args.sidecar).read_text())
    runtime = sidecar["runtime"]
    fields = runtime["layout_fields"]
    types = {t["key"]: t for t in runtime["types"]}
    values = extract_descriptor(Path(args.stub_dir))
    if len(values) != len(fields):
        raise SystemExit(
            f"descriptor length {len(values)} != sidecar fields {len(fields)}")

    failures = []
    agree = collections.Counter()
    diverge = collections.Counter()
    agree_by_type_kind = collections.Counter()
    diverge_by_type_kind = collections.Counter()
    examples = collections.defaultdict(list)
    missing_canonical = []

    for f in fields:
        stub_value = values[f["index"]]
        if f["known_value"] is not None and stub_value != f["known_value"]:
            failures.append(
                f"known-value mismatch {f['key']}: stub {stub_value} "
                f"!= frontend literal {f['known_value']}")
        if f["migrated"] and f["canonical_value"] != stub_value:
            failures.append(
                f"migrated mismatch {f['key']}: stub {stub_value} "
                f"!= canonical {f['canonical_value']}")
        tkey = field_type_key(f["key"])
        ty = types.get(tkey)
        tkind = type_kind(ty["ty"]) if ty else "?"
        if f["canonical_value"] is None:
            if ty and ty["layout_source"] != "uncovered":
                missing_canonical.append(f["key"])
            continue
        if f["canonical_value"] == stub_value:
            agree[f["kind"]] += 1
            agree_by_type_kind[tkind] += 1
        else:
            diverge[f["kind"]] += 1
            diverge_by_type_kind[tkind] += 1
            if len(examples[f["kind"]]) < args.examples:
                examples[f["kind"]].append({
                    "key": f["key"], "canonical": f["canonical_value"],
                    "rustc": stub_value, "type_kind": tkind,
                })
    if missing_canonical:
        failures.append(
            f"{len(missing_canonical)} descriptor fields of covered types "
            f"have no canonical value, e.g. {missing_canonical[:5]}")

    # Per-type size/align agreement and state-size totals.
    size_agree = collections.Counter()
    size_diverge = collections.Counter()
    canon_total = rustc_total = 0
    comp_canon = comp_rustc = 0
    component_names = {s["name"] for s in runtime["structs"] if s["is_component"]}
    biggest_growth = []
    for t in runtime["types"]:
        if t["canonical"] is None or t["size_index"] is None:
            continue
        csize = t["canonical"]["size"]
        rsize = values[t["size_index"]]
        canon_total += csize
        rustc_total += rsize
        if t["key"].startswith("s_") and t["key"][2:] in component_names:
            comp_canon += csize
            comp_rustc += rsize
        if csize == rsize:
            size_agree[type_kind(t["ty"])] += 1
        else:
            size_diverge[type_kind(t["ty"])] += 1
            if rsize > 0:
                biggest_growth.append((csize / rsize, t["key"], csize, rsize))
    biggest_growth.sort(reverse=True)

    summary = runtime.get("layout_summary", {})
    report = {
        "layout_summary": summary,
        "descriptor_fields": len(fields),
        "agree_by_field_kind": dict(sorted(agree.items())),
        "diverge_by_field_kind": dict(sorted(diverge.items())),
        "agree_by_type_kind": dict(sorted(agree_by_type_kind.items())),
        "diverge_by_type_kind": dict(sorted(diverge_by_type_kind.items())),
        "size_agree_by_type_kind": dict(sorted(size_agree.items())),
        "size_diverge_by_type_kind": dict(sorted(size_diverge.items())),
        "canonical_size_total": canon_total,
        "rustc_size_total": rustc_total,
        "component_canonical_size_total": comp_canon,
        "component_rustc_size_total": comp_rustc,
        "biggest_canonical_growth": [
            {"ratio": round(r, 3), "key": k, "canonical": c, "rustc": v}
            for r, k, c, v in biggest_growth[:10]
        ],
        "uncovered": [
            {"key": t["key"], "reason": t["uncovered_reason"]}
            for t in runtime["types"] if t["layout_source"] == "uncovered"
        ],
        "divergence_examples": dict(examples),
        "failures": failures,
    }

    print(f"types {summary.get('types')} covered "
          f"{summary.get('canonical_covered')} uncovered "
          f"{summary.get('uncovered')} migrated "
          f"{summary.get('migrated_types')} rustc "
          f"{summary.get('rustc_types')}")
    print(f"descriptor fields {len(fields)} known values "
          f"{summary.get('known_values')} canonical values "
          f"{summary.get('canonical_values')}")
    print(f"canonical == rustc: {sum(agree.values())} fields; "
          f"diverge: {sum(diverge.values())} fields")
    print("diverge by field kind:", dict(sorted(diverge.items())))
    print("diverge by type kind:", dict(sorted(diverge_by_type_kind.items())))
    print(f"size totals over covered types: canonical {canon_total} "
          f"vs rustc {rustc_total}; components canonical {comp_canon} "
          f"vs rustc {comp_rustc}")
    for u in report["uncovered"]:
        print(f"uncovered {u['key']}: {u['reason']}")
    if args.json:
        Path(args.json).write_text(json.dumps(report, indent=1))
        print(f"report written to {args.json}")
    if failures:
        for f in failures[:20]:
            print(f"FAIL {f}", file=sys.stderr)
        raise SystemExit(1)
    print("layout differential: migrated/known values all match stub")


if __name__ == "__main__":
    main()
