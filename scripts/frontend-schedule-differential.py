#!/usr/bin/env python3
"""Schedule differential (batch 5b/5c): frontend schedule
elaboration (summaries + registration metadata + instance/
binding graph JSON, through ratchet-derive::elab) vs the
typed Sim::schedule_listing / elaboration error for the
same wiring, on fixture components and stdlib components.

Each case carries one graph; the frontend binary runs
`schedule[-tree] <model> <graph.json>` and a generated
harness crate constructs the same design with the typed
runtime (bind/bind_latency/bind_declared, declare_external,
order_before, set_sched_seed) and prints the listing or
error. Outputs must match exactly.
"""
import argparse
import json
import os
import subprocess
import sys
from pathlib import Path


def inst(name, comp, construct=None):
    d = {"name": name, "comp": comp}
    if construct:
        d["construct"] = construct
    return d


def bind(comp, field, tcomp, tmethod, elem=None, index=None, kind=None,
         declared=None, contract=None):
    return {"comp": comp, "field": field, "elem": elem,
            "target_comp": tcomp, "target_method": tmethod,
            "index": index, "kind": kind, "declared": declared,
            "contract": contract}


def ext(comp, method, caller_ty, index=None, declared=None):
    return {"comp": comp, "method": method, "index": index,
            "caller_ty": caller_ty, "declared": declared}


PIPELINE = {
    "instances": [inst("stage", "StageCL"), inst("sink", "SinkCL")],
    "bindings": [bind("stage", "send", "sink", "recv")],
    "externals": [ext("stage", "recv_req", "Caller<u64, ()>")],
}

CASES = [
    ("pipeline", "fixture", PIPELINE),
    ("pipeline-seed", "fixture", dict(PIPELINE, seed=42)),
    ("pipeline-witness", "fixture", dict(
        PIPELINE, witnesses=[["sink", "up", "stage", "up"]])),
    ("unbound", "fixture", {
        "instances": [inst("stage", "StageCL"), inst("sink", "SinkCL")],
        "bindings": [],
        "externals": [ext("stage", "recv_req", "Caller<u64, ()>")],
    }),
    ("unique-consumer", "fixture", {
        "instances": [inst("c", "TwoConsumerCL")],
        "bindings": [], "externals": [],
    }),
    ("ambiguous", "fixture", {
        "instances": [inst("c", "AmbiguousCL")],
        "bindings": [], "externals": [],
    }),
    ("batch", "fixture", {
        "instances": [inst("b", "BatchCL")],
        "bindings": [],
        "externals": [ext("b", "push", "Caller<u64, ()>")],
    }),
    ("family", "fixture", {
        "instances": [inst("src", "FamilySrcCL"), inst("sink", "FamilySinkCL")],
        "bindings": [
            bind("src", "send", "sink", "recv", elem=0, index=0),
            bind("src", "send", "sink", "recv", elem=1, index=1),
        ],
        "externals": [ext("src", "kick", "Caller<u64, ()>")],
    }),
    ("latency", "fixture", {
        "instances": [inst("exe", "ExeCL"), inst("fpu", "FpuCL")],
        "bindings": [bind("exe", "div", "fpu", "div", kind="latency")],
        "externals": [ext("exe", "issue_req", "Caller<(u64, u64), ()>")],
    }),
    ("contract", "fixture", {
        "instances": [inst("c", "BadPutCL")],
        "bindings": [], "externals": [],
    }),
    ("declared", "fixture", {
        "instances": [inst("stage", "StageCL"), inst("sink", "SinkCL")],
        "bindings": [bind("stage", "send", "sink", "recv", kind="declared",
                          declared={"set_writes": [],
                                    "consume_writes": [],
                                    "payload_writes": [],
                                    "reads": []})],
        "externals": [ext("stage", "recv_req", "Caller<u64, ()>")],
    }),
    ("stdlib-incr", "stdlib", {
        "instances": [
            inst("stage", "IncrStage", "IncrStage::construct()"),
            inst("sink", "SinkCL", "SinkCL::construct()"),
        ],
        "bindings": [bind("stage", "send", "sink", "recv")],
        "externals": [ext("stage", "recv_req", "Caller<u64, ()>")],
    }),
]


def declared_rs(d):
    if d is None:
        return None
    parts = []
    for key in ["set_writes", "consume_writes", "payload_writes", "reads"]:
        vals = ", ".join(f'"{v}"' for v in d.get(key, []))
        parts.append(f".{key}(&[{vals}])")
    return "DeclaredSummary::new()" + "".join(parts)


def harness_main(case, graph, fixture):
    lines = []
    if fixture:
        lines.append("mod model {")
        lines.append(f'    include!("{fixture}");')
        lines.append("}")
        lines.append("use model::*;")
    else:
        lines.append("use ratchet_stdlib::*;")
    lines.append(
        "use ratchet::{bind, bind_declared, bind_latency, Caller, "
        "DeclaredSummary, Sim};")
    lines.append("fn main() {")
    lines.append("    let mut sim = Sim::new();")
    if graph.get("seed") is not None:
        lines.append(f"    sim.set_sched_seed({graph['seed']});")
    for i in graph["instances"]:
        construct = i.get("construct") or f"{i['comp']}::cl_new()"
        lines.append(f"    let {i['name']} = sim.add({construct});")
    comp_of = {i["name"]: i["comp"] for i in graph["instances"]}
    for b in graph.get("bindings", []):
        field = b["field"] + (f"[{b['elem']}]" if b["elem"] is not None else "")
        tcomp = comp_of[b["target_comp"]]
        ref = f"{tcomp}::{b['target_method']}_ref("
        ref += f"{b['index']})" if b["index"] is not None else ")"
        if b.get("kind") == "latency":
            lines.append(
                f"    bind_latency(&mut {b['comp']}.borrow_mut().{field}, "
                f"&{b['target_comp']}, {ref});")
        elif b.get("kind") == "declared":
            lines.append(
                f"    bind_declared(&mut {b['comp']}.borrow_mut().{field}, "
                f"&{b['target_comp']}, {ref}, {declared_rs(b['declared'])});")
        else:
            lines.append(
                f"    bind(&mut {b['comp']}.borrow_mut().{field}, "
                f"&{b['target_comp']}, {ref});")
    for n, e in enumerate(graph.get("externals", [])):
        tcomp = comp_of[e["comp"]]
        ref = f"{tcomp}::{e['method']}_ref("
        ref += f"{e['index']})" if e["index"] is not None else ")"
        lines.append(f"    let mut ext{n}: {e['caller_ty']} = Caller::unbound();")
        if e.get("declared") is not None:
            lines.append(
                f"    bind_declared(&mut ext{n}, &{e['comp']}, {ref}, "
                f"{declared_rs(e['declared'])});")
        else:
            lines.append(f"    bind(&mut ext{n}, &{e['comp']}, {ref});")
        lines.append(f"    sim.declare_external(&ext{n});")
    index_of = {i["name"]: n for n, i in enumerate(graph["instances"])}
    for a, an, b, bn in graph.get("witnesses", []):
        lines.append(
            f'    sim.order_before({index_of[a]}, "{an}", {index_of[b]}, "{bn}");')
    lines.append("    match sim.elaborate() {")
    lines.append('        Ok(()) => println!("{}", sim.schedule_listing()),')
    lines.append('        Err(e) => println!("error: {}", e.0),')
    lines.append("    }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def run(cmd, cwd=None):
    proc = subprocess.run(cmd, cwd=cwd, text=True, capture_output=True)
    return proc.returncode, proc.stdout.strip(), proc.stderr


def main():
    root = Path(__file__).resolve().parent.parent
    ap = argparse.ArgumentParser()
    ap.add_argument(
        "--binary",
        default=os.environ.get(
            "RATCHET_FRONTEND", str(root / "frontend/target/release/ratchet-frontend")),
    )
    args = ap.parse_args()
    binary = Path(args.binary)
    if not binary.is_file():
        raise SystemExit(f"frontend binary not found: {binary}")
    fixture = root / "frontend/ratchet-frontend/fixtures/schedule.rs"
    work = root / "target" / "schedule-differential"
    (work / "src").mkdir(parents=True, exist_ok=True)
    (work / "Cargo.toml").write_text(
        '[package]\nname = "schedule-differential"\nversion = "0.1.0"\n'
        'edition = "2021"\n\n[dependencies]\n'
        f'ratchet = {{ path = "{root}/crates/ratchet" }}\n'
        f'ratchet-stdlib = {{ path = "{root}/crates/ratchet-stdlib" }}\n'
        "\n[workspace]\n")
    failures = 0
    for name, kind, graph in CASES:
        graph_path = work / f"{name}.json"
        graph_path.write_text(json.dumps(graph))
        if kind == "fixture":
            fe_cmd = [str(binary), "schedule", str(fixture), str(graph_path)]
        else:
            fe_cmd = [str(binary), "schedule-tree",
                      str(root / "crates/ratchet-stdlib/src/lib.rs"),
                      str(graph_path)]
        _, fe_out, fe_err = run(fe_cmd)
        (work / "src" / "main.rs").write_text(
            harness_main(name, graph, fixture if kind == "fixture" else None))
        rc, sim_out, sim_err = run(
            ["cargo", "run", "-q", "--manifest-path", str(work / "Cargo.toml")])
        if rc != 0:
            print(f"FAIL {name}: harness failed\n{sim_err[-2000:]}")
            failures += 1
            continue
        if fe_out == sim_out:
            first = fe_out.splitlines()[0] if fe_out else ""
            print(f"PASS {name}: {first}")
        else:
            print(f"FAIL {name}:\n  frontend: {fe_out}\n  sim:      {sim_out}")
            if fe_err:
                print(f"  frontend stderr: {fe_err[-500:]}")
            failures += 1
    print(f"schedule-differential: {len(CASES) - failures}/{len(CASES)} cases match")
    if failures:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
