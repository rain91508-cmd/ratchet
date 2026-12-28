#!/usr/bin/env python3
"""Stdlib execution differential: CLIF->wasm vs native objects.

For each case: emit-wasm + native emit, extract layout values
from the native stub, generate an identical stimulus (directed
+ seeded-random action calls, fault paths included), drive the
wasm module under node (generic.mjs) and a generated native
driver (generic_driver.rs template) linked against model_*.o,
with identical invented shim semantics on both sides. Compare
per-op fault codes + out bytes, caller log, and the full final
memory image.

Usage: scripts/wasm-differential/run.py [case ...] [--keep DIR]
Requires: frontend/target/release/ratchet-frontend, node, rustc.
"""
import ast
import json
import os
import random
import re
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
FRONTEND = ROOT / "frontend/target/release/ratchet-frontend"
HERE = Path(__file__).resolve().parent

BASE, END = 0x10000, 0x20000
DESC, OUT, LOG, COUNTER = 0x10000, 0x1D000, 0x1E000, 0x1BFF0
ARG_ADDRS = [0x1C000, 0x1C400, 0x1C800, 0x1CC00]
SCRATCH = 0x1B000

# ---------------------------------------------------------------- cases
# instances: (struct layout key, init patches [(field, bytes)],
#             vec fields [(field, count)])
# stimulus: function(case_ctx) -> ops, appended via ctx.call/commit.
CASES = {}


def case(name, model, helpers, instances, stimulus, overrides=None,
         log_zero=None):
    CASES[name] = dict(name=name, model=model, helpers=helpers,
                       instances=instances, stimulus=stimulus,
                       overrides=overrides or {},
                       log_zero=log_zero or [])


def u64(v):
    return struct.pack("<Q", v & 0xFFFFFFFFFFFFFFFF)


def bits(v):
    return u64(v) + bytes(56)


class Ctx:
    def __init__(self, layouts, rng):
        self.L = layouts
        self.rng = rng
        self.ops = []

    def off(self, struct_key, field):
        return self.L[f"ty.s_{struct_key}.f.{field}.off"]

    def struct_bytes(self, struct_key, fields):
        size = self.L[f"ty.s_{struct_key}.size"]
        buf = bytearray(size)
        for field, data in fields.items():
            o = self.off(struct_key, field)
            buf[o:o + len(data)] = data
        return bytes(buf)

    def call(self, inst, export, *args, **kw):
        op = {"inst": inst, "export": export,
              "args": [a.hex() for a in args]}
        if "self_addr" in kw:
            op["self"] = kw.pop("self_addr")
        if "out_addr" in kw:
            op["out"] = kw.pop("out_addr")
        op.update(kw)
        self.ops.append(op)

    def commit(self, inst):
        self.ops.append({"commit": inst})


def fifo_stim(ctx):
    r, E = ctx.rng, "__cl_CcFifoCL__u64__4_"
    v = 0
    for cycle in range(70):
        if cycle < 6 or r.random() < 0.75:
            v += 1
            ctx.call(0, E + "enq", u64(v * 2654435761))
            if r.random() < 0.15:  # second push same cycle: batch fault
                ctx.call(0, E + "enq", u64(0xDEAD))
        if r.random() < 0.6:
            ctx.call(0, E + "deq")
        ctx.call(0, E + "peek")
        ctx.call(0, E + "usage")
        ctx.call(0, E + "full")
        ctx.call(0, E + "empty")
        if cycle in (30, 55):
            ctx.call(0, E + ("flush" if cycle == 30 else "clr"))
        ctx.call(0, E + "up_state")
        ctx.call(0, E + "usage")
        ctx.call(0, E + "peek")
    for _ in range(8):  # drain past empty
        ctx.call(0, E + "deq")
        ctx.call(0, E + "up_state")
        ctx.call(0, E + "empty")


case("fifo", "crates/ratchet-stdlib/src/fifo_flagship.rs",
     "frontend/ratchet-frontend/fixtures/m2_fifo_helpers.rs",
     [("CcFifoCL__u64__4", [], [])], fifo_stim)


def bits_stim(ctx):
    r, E = ctx.rng, "__cl_PrimFifoSyncCL__8__4__0__0__0_"
    v = 0
    for cycle in range(70):
        if cycle < 6 or r.random() < 0.75:
            v += 1
            ctx.call(0, E + "enq", bits((v * 37) & 0xFF))
            if r.random() < 0.15:
                ctx.call(0, E + "enq", bits(0xEE))
        if r.random() < 0.6:
            ctx.call(0, E + "deq")
        for q in ("peek", "rdata", "rvalid", "wready", "full", "depth", "err"):
            ctx.call(0, E + q)
        if cycle == 40:
            ctx.call(0, E + "clr")
        ctx.call(0, E + "up_state")
        ctx.call(0, E + "depth")
        ctx.call(0, E + "rdata")
    for _ in range(8):
        ctx.call(0, E + "deq")
        ctx.call(0, E + "up_state")
        ctx.call(0, E + "rvalid")


case("bits-fifo", "crates/ratchet-stdlib/src/fifo_flagship.rs",
     "frontend/ratchet-frontend/fixtures/m2_bits_helpers.rs",
     [("PrimFifoSyncCL__8__4__0__0__0",
       [("under_rst", struct.pack("<I", 2)),
        ("count_inv", struct.pack("<I", 0xFFFFFFFF))], [])],
     bits_stim)


def lfsr_stim(ctx):
    r, E = ctx.rng, "__cl_PrimLfsrCL__8__0__8__8__0_"
    M = "__cl_method_PrimLfsrCL__8__0__8__8__0_"
    ctx.call(0, M + "construct", self_addr=SCRATCH, out_addr=inst_addr(0))
    ctx.call(1, M + "construct_with", bits(0x5A), bits(0xB8),
             self_addr=SCRATCH, out_addr=inst_addr(1))
    for inst in (0, 1):
        for cycle in range(60):
            inp = ctx.struct_bytes("LfsrInputs__8__8", {
                "seed_en": bytes([1 if cycle in (20, 45) else 0]),
                "seed": bits(0xA5 if cycle == 20 else 0x3C),
                "en": bytes([0 if cycle % 7 == 3 else 1]),
                "entropy": bits(r.randrange(256) if cycle % 5 == 0 else 0),
            })
            ctx.call(inst, E + "step", inp)
            if r.random() < 0.1:  # double step: pending fault
                ctx.call(inst, E + "step", inp)
            ctx.call(inst, E + "state_out")
            ctx.call(inst, E + "full_state")
            ctx.call(inst, E + "up_state")
            ctx.call(inst, E + "state_out")


case("lfsr", "crates/ratchet-stdlib/src/lfsr.rs",
     "frontend/ratchet-frontend/fixtures/m2_lfsr_helpers.rs",
     [("PrimLfsrCL__8__0__8__8__0", [], []),
      ("PrimLfsrCL__8__0__8__8__0", [], [])],
     lfsr_stim,
     overrides={
         "__cl_helper_table_coeffs__8":
             {"kind": "bits_const", "width": 8, "value": 0xB8},
         "__cl_method_PrimLfsrCL__8__0__8__8__0_check_params":
             {"kind": "noop_count"},
     })


def param_stim(ctx):
    r = ctx.rng
    for inst, width in ((0, 8), (1, 13)):
        E = f"__cl_ParamRegFileCL__{width}__4_"
        for cycle in range(50):
            addr = r.choice([0, 1, 2, 3, 3, 4, 5])
            val = r.getrandbits(64)
            # tuple (u64, Bits<W>) arg splits into two buffers
            ctx.call(inst, E + "write", u64(addr), bits(val))
            if r.random() < 0.15:
                ctx.call(inst, E + "write", u64(0), bits(0xBAD))
            ctx.call(inst, E + "read", u64(r.choice([0, 1, 2, 3, 4])))
            ctx.call(inst, E + "up")
            ctx.call(inst, E + "read", u64(addr))


case("param", "crates/ratchet-stdlib/src/param_regfile.rs",
     "frontend/ratchet-frontend/fixtures/m2_param_helpers.rs",
     [("ParamRegFileCL__8__4", [], []),
      ("ParamRegFileCL__13__4", [], [])],
     param_stim)


def arbiter_stim(ctx):
    r = ctx.rng
    prefixes = ["__cl_CcStreamArbiterCL__u64__4_",
                "__cl_CcStreamArbiterCL__u64__4_",
                "__cl_PrimArbiterFixedCL__u64__4_"]
    for inst, E in enumerate(prefixes):
        for cycle in range(60):
            for idx in range(4):
                if r.random() < 0.55:
                    ctx.call(inst, E + "recv", u64(idx),
                             u64((cycle << 8) | (idx * 17 + inst)))
                    if r.random() < 0.08:  # same slot twice: fault
                        ctx.call(inst, E + "recv", u64(idx), u64(0xBAD))
            if cycle == 25:  # out-of-range family index
                ctx.call(inst, E + "recv", u64(4), u64(0xF00D))
            ctx.call(inst, E + "chosen")
            ctx.call(inst, E + "out_valid")
            ctx.call(inst, E + "out_data")
            ctx.call(inst, E + "arbitrate")
            ctx.call(inst, E + "chosen")
            ctx.call(inst, E + "out_valid")
            ctx.commit(inst)


case("arbiter", "crates/ratchet-stdlib/src/arbiters.rs",
     "scripts/wasm-differential/helpers/arbiter_helpers.rs",
     [("CcStreamArbiterCL__u64__4", [("send", b"\x01")], [("req", 4)]),
      ("CcStreamArbiterCL__u64__4",
       [("send", b"\x01"), ("mode", b"\x01")], [("req", 4)]),
      ("PrimArbiterFixedCL__u64__4", [("send", b"\x01")], [("req", 4)])],
     arbiter_stim,
     # ArbOut<u64> { data: u64, idx: u32 } padding bytes 12..16
     # in the caller log: native stack padding is stale, wasm
     # frames are zeroed; not semantic.
     log_zero=[[12, 16]])


def elastic_stim(ctx):
    r = ctx.rng
    comps = ["FallThroughRegisterCL__u64", "StreamRegisterCL__u64",
             "SpillRegisterCL__u64"]
    for inst, comp in enumerate(comps):
        E = f"__cl_{comp}_"
        v = 0
        for cycle in range(60):
            if r.random() < 0.7:
                v += 1
                ctx.call(inst, E + "enq", u64(v * 111 + inst))
                if r.random() < 0.15:
                    ctx.call(inst, E + "enq", u64(0xBAD))
            ctx.call(inst, E + "peek")
            if r.random() < 0.6:
                ctx.call(inst, E + "deq")
                if r.random() < 0.15:
                    ctx.call(inst, E + "deq")
            ctx.call(inst, E + "peek")
            if comp.startswith("Spill"):
                ctx.call(inst, E + "up_state")
                ctx.call(inst, E + "peek")
        for _ in range(4):
            ctx.call(inst, E + "deq")
            if comp.startswith("Spill"):
                ctx.call(inst, E + "up_state")
            ctx.call(inst, E + "peek")


case("elastic", "crates/ratchet-stdlib/src/elastic.rs",
     "scripts/wasm-differential/helpers/elastic_helpers.rs",
     [("FallThroughRegisterCL__u64", [], []),
      ("StreamRegisterCL__u64", [], []),
      ("SpillRegisterCL__u64", [], [])],
     elastic_stim)


def crc_stim(ctx):
    r = ctx.rng
    comps = ["CrcProcessorCL__32__79764919__4294967295__1__1__4294967295__3736805603",
             "CrcProcessorCL__16__4129__0__0__0__0__0"]
    for inst, comp in enumerate(comps):
        E = f"__cl_{comp}_"
        data = list(b"123456789") + [r.randrange(256) for _ in range(50)]
        for cycle, byte in enumerate(data):
            inp = ctx.struct_bytes("CrcInputs", {
                "start": bytes([1 if cycle in (0, 30) else 0]),
                "valid": bytes([0 if cycle % 9 == 4 else 1]),
                "data": bytes([byte]),
            })
            ctx.call(inst, E + "step", inp)
            if r.random() < 0.1:
                ctx.call(inst, E + "step", inp)
            ctx.call(inst, E + "crc")
            ctx.call(inst, E + "match_detected")
            ctx.call(inst, E + "up_state")
            ctx.call(inst, E + "crc")


case("crc", "crates/ratchet-stdlib/src/crc_ecc.rs",
     "scripts/wasm-differential/helpers/crc_helpers.rs",
     [( "CrcProcessorCL__32__79764919__4294967295__1__1__4294967295__3736805603",
        [("reg", struct.pack("<I", 0xFFFFFFFF))], []),
      ("CrcProcessorCL__16__4129__0__0__0__0__0", [], [])],
     crc_stim)



def m_unit_stim(ctx):
    r = ctx.rng
    edge = [0, 1, 2, 3, 0xFFFFFFFFFFFFFFFF, 0x8000000000000000,
            0x7FFFFFFFFFFFFFFF, 0xFFFFFFFF, 0x100000000, 0xDEADBEEF]
    def val():
        return r.choice(edge) if r.random() < 0.5 else r.getrandbits(64)
    E = "__cl_MultiplierCL__64__4_"
    for cycle in range(80):
        if r.random() < 0.85:
            req = ctx.struct_bytes("MulReq__64__4", {
                "op": bytes([cycle % 8]),
                "a": bits(val()), "b": bits(val()),
                "id": bits(cycle & 0xF),
            })
            ctx.call(0, E + "issue", req)
            if r.random() < 0.1:
                ctx.call(0, E + "issue", req)
        ctx.call(0, E + "valid")
        ctx.call(0, E + "result")
        ctx.call(0, E + "trans_id")
        ctx.call(0, E + "up_pipe")
        ctx.call(0, E + "valid")
        ctx.call(0, E + "result")
    E = "__cl_SerDivCL__64__4_"
    for cycle in range(40):
        req = ctx.struct_bytes("DivReq__64__4", {
            "op": bytes([cycle % 8]),
            "a": bits(val()),
            "b": bits(r.choice([0, 1, 0xFFFFFFFFFFFFFFFF, 3, 7,
                                0x8000000000000000]) if cycle % 3
                      else r.getrandbits(32)),
            "id": bits(cycle & 0xF),
        })
        if cycle % 11 == 5:
            ctx.call(1, E + "flush")
        ctx.call(1, E + "issue", req)
        for step in range(70):
            ctx.call(1, E + "out_valid")
            ctx.call(1, E + "result")
            ctx.call(1, E + "id_out")
            ctx.call(1, E + "in_ready")
            if step == 68:
                ctx.call(1, E + "take_result")
            ctx.call(1, E + "up_fsm")


case("m-unit", "crates/ratchet-stdlib/src/m_unit.rs",
     "scripts/wasm-differential/helpers/m_unit_helpers.rs",
     [("MultiplierCL__64__4", [], []),
      ("SerDivCL__64__4", [], [])],
     m_unit_stim)



def arith_stim(ctx):
    r = ctx.rng
    edge = [0, 1, -1, 2, -3, 7, -7, 2**63 - 1, -2**63, 2**32,
            -2**32, 0x123456789ABCDEF, -987654321]
    E = "__cl_ArithProbeCL_"
    for cycle in range(120):
        a = r.choice(edge) if r.random() < 0.6 else r.getrandbits(64) - 2**63
        b = r.choice([0, 1, 3, 61, 97, 2**64 - 1, 2**63]) \
            if r.random() < 0.5 else r.getrandbits(64)
        ctx.call(0, E + "issue", struct.pack("<q", a), u64(b))
        if r.random() < 0.1:
            ctx.call(0, E + "issue", u64(1), u64(2))
        ctx.call(0, E + "acc_out")
        ctx.call(0, E + "up")
        ctx.call(0, E + "acc_out")
        ctx.call(0, E + "uacc_out")
        ctx.call(0, E + "f_out")


case("arith", "scripts/wasm-differential/helpers/arith_model.rs",
     None,
     [("ArithProbeCL", [], [])],
     arith_stim)


def inst_addr(i):
    return 0x12000 + i * 0x2000


def vec_buf(i):
    return 0x1A000 + i * 0x800


# ---------------------------------------------------------------- shims
def payload_off(L, key):
    return max(1, min(L[f"ty.{key}.align"], 8))


def match_key(L, name, family, ops):
    for op in ops:
        pre, suf = f"__cl_{family}_", f"_{op}"
        if name.startswith(pre) and name.endswith(suf):
            key = name[len(pre):-len(suf)]
            if f"ty.{key}.size" in L:
                return key, op
    return None


def rust_sig(name, params, returns):
    ps = ", ".join(f"a{i}: {t}" for i, t in enumerate(params))
    ret = f" -> {returns[0]}" if returns else ""
    return ps, ret


def gen_shims(sidecar, L, overrides):
    """Rust shim definitions mirroring generic.mjs makeShim."""
    out = []
    for imp in sidecar["imports"]:
        name, params, returns = imp["name"], imp["params"], imp["returns"]
        ps, ret = rust_sig(name, params, returns)
        head = f'#[no_mangle]\npub extern "C" fn {name}({ps}){ret}'
        a = [f"a{i}" for i in range(len(params))]
        body = None
        ov = overrides.get(name)
        if ov and ov["kind"] == "bits_const":
            body = (f"unsafe {{ let mut v = [0u64; 8]; v[0] = {ov['value']}; "
                    f"bits_write(a0 as usize as *mut u8, {ov['width']}, v); }} 0")
        elif ov and ov["kind"] == "noop_count":
            body = ("unsafe { wr64(at(COUNTER), rd64(at(COUNTER)) + 1); } "
                    + ("0" if returns else ""))
        elif name == "__cl_copy":
            body = ("unsafe { std::ptr::copy_nonoverlapping("
                    "a1 as usize as *const u8, a0 as usize as *mut u8, a2 as usize); }")
        elif name.startswith("__cl_cl_new_"):
            comp = name[len("__cl_cl_new_"):]
            size = L.get(f"ty.s_{comp}.size", 0)
            body = f"unsafe {{ std::ptr::write_bytes(a0 as usize as *mut u8, 0, {size}); }}"
        elif name.startswith("__cl_helper_"):
            pure = "__cl_pure_" + name[len("__cl_helper_"):]
            pure_params = params + ["i64"]
            pps, pret = rust_sig(pure, pure_params, returns)
            out.append(f'extern "C" {{ fn {pure}({pps}){pret}; }}')
            call = ", ".join(a + ["at(DESC) as i64"])
            body = f"unsafe {{ {pure}({call}) }}"
        elif (m := match_key(L, name, "pending",
                             ["set", "valid", "consume", "peek",
                              "consumed", "try_consume"])):
            key, op = m
            payload = key[2:]
            opn = ["set", "valid", "consume", "peek", "consumed",
                   "try_consume"].index(op)
            arg = "a1 as usize as *mut u8" if len(a) > 1 else "std::ptr::null_mut()"
            body = (f"unsafe {{ pending_op(a0 as usize as *mut u8, {arg}, "
                    f"{L[f'ty.{payload}.size']}, {payload_off(L, payload)}, {opn}) }}")
        elif (m := match_key(L, name, "next", ["set", "valid", "peek", "take"])):
            key, op = m
            payload = key[2:]
            opn = ["set", "valid", "peek", "take"].index(op)
            arg = "a1 as usize as *mut u8" if len(a) > 1 else "std::ptr::null_mut()"
            body = (f"unsafe {{ next_op(a0 as usize as *mut u8, {arg}, "
                    f"{L[f'ty.{payload}.size']}, {payload_off(L, payload)}, {opn}) }}")
        elif (m := match_key(L, name, "poison",
                             ["set", "get", "is_init", "uninit"])):
            key, op = m
            payload = key[2:]
            opn = ["set", "get", "is_init", "uninit"].index(op)
            arg = "a1 as usize as *mut u8" if len(a) > 1 else "std::ptr::null_mut()"
            body = (f"unsafe {{ poison_op(a0 as usize as *mut u8, {arg}, "
                    f"{L[f'ty.{payload}.size']}, {payload_off(L, payload)}, "
                    f"{L[f'ty.{key}.size']}, {opn}) }}")
            if not returns:
                body = body + ";"
        elif (m := match_key(L, name, "batch",
                             ["new", "push", "len", "entry", "clear", "drain"])):
            key, op = m
            opn = ["new", "push", "len", "entry", "clear", "drain"].index(op)
            arg = "a1 as usize as *mut u8" if len(a) > 1 else "std::ptr::null_mut()"
            call = (f"batch_op(a0 as usize as *mut u8, {arg}, "
                    f"{L[f'ty.{key}.len']}, {L[f'ty.{key}.elem_size']}, "
                    f"{L[f'ty.{key}.size']}, {opn})")
            body = f"unsafe {{ {call} }}" if returns else f"unsafe {{ {call}; }}"
            if returns == ["i32"]:
                body = f"unsafe {{ {call} as i32 }}"
        elif (m := re.match(r"^__cl_opt_(some|none|is_some|payload|or|and|eq|unwrap_or)_(o_.+)$", name)) \
                and f"ty.{m.group(2)}.size" in L:
            op, key = m.group(1), m.group(2)
            payload = key[2:]
            size, psize = L[f"ty.{key}.size"], L[f"ty.{payload}.size"]
            small = size <= 1
            opn = ["some", "none", "is_some", "payload", "or", "and",
                   "eq", "unwrap_or"].index(op)
            ptr = lambda x: f"{x} as usize as *mut u8"
            null = "std::ptr::null_mut()"
            args = {
                "some": (ptr("a0"), null, ptr("a1")),
                "none": (null, null, ptr("a0")),
                "is_some": (ptr("a0"), null, null),
                "payload": (ptr("a1"), ptr("a0"), null),
                "or": (ptr("a0"), ptr("a1"), ptr("a2")),
                "and": (ptr("a0"), ptr("a1"), ptr("a2")),
                "eq": (ptr("a0"), ptr("a1"), null),
                "unwrap_or": (ptr("a0"), ptr("a1"), ptr("a2")),
            }[op]
            body = (f"unsafe {{ opt_op({args[0]}, {args[1]}, {args[2]}, "
                    f"{size}, {psize}, {str(small).lower()}, "
                    f"{str(payload == 'bool').lower()}, {opn}) }}")
            if not returns:
                body += ";"
        elif (m := match_key(L, name, "caller", ["try_call", "call", "rdy"])):
            key, op = m
            opn = ["try_call", "call", "rdy"].index(op)
            arg = "a1 as usize as *const u8" if len(a) > 1 else "std::ptr::null()"
            outp = "a2 as usize as *mut u8" if len(a) > 2 else "std::ptr::null_mut()"
            body = (f"unsafe {{ caller_op(a0 as usize as *const u8, {arg}, {outp}, "
                    f"{L[f'ty.{key}.arg_size']}, {L[f'ty.{key}.ret_size']}, {opn}) }}")
        elif (m := match_key(L, name, "vec", ["len", "data", "clear"])):
            op = m[1]
            if op == "len":
                body = "unsafe { rd64((a0 as usize as *const u8).add(16)) as i64 }"
            elif op == "data":
                body = "unsafe { rd64(a0 as usize as *const u8) as i64 }"
            else:
                body = "unsafe { wr64((a0 as usize as *mut u8).add(16), 0); }"
        elif (m := re.match(r"^__cl_enum_(e_.+?)_(from_tag|tag|disc)$", name)):
            if m.group(2) == "from_tag":
                body = "unsafe { *(a1 as usize as *mut u8) = a0 as u8; } 0"
            else:
                body = "unsafe { *(a0 as usize as *const u8) as i64 }"
        elif name.startswith("__cl_bits_"):
            body = gen_bits_shim(name)
        elif name in ("__cl_i128_div", "__cl_i128_rem",
                      "__cl_u128_div", "__cl_u128_rem"):
            ty = "i128" if "i128" in name else "u128"
            oper = "/" if name.endswith("div") else "%"
            body = (f"unsafe {{ let a = (((a1 as u64 as u128) << 64) | "
                    f"(a0 as u64 as u128)) as {ty}; "
                    f"let b = (((a3 as u64 as u128) << 64) | "
                    f"(a2 as u64 as u128)) as {ty}; "
                    f"let r = (a {oper} b) as u128; "
                    f"wr64(a4 as usize as *mut u8, r as u64); "
                    f"wr64((a4 as usize as *mut u8).add(8), (r >> 64) as u64); }}")
        if body is None:
            raise SystemExit(f"no shim generator for import {name}")
        out.append(f"{head} {{ {body} }}")
    return "\n".join(out)


def gen_bits_shim(name):
    m = re.match(r"^__cl_bits_(\d+)_(slice|sext|zext)_(\d+)$", name)
    if m:
        w, op, d = int(m.group(1)), m.group(2), int(m.group(3))
        if op == "slice":
            return (f"if a1 < 0 || a1 + {d} > {w} {{ return 1; }} "
                    f"unsafe {{ let v = bits_read(a0 as usize as *const u8, {w}); "
                    f"bits_write(a2 as usize as *mut u8, {d}, "
                    f"bits_shift(v, a1 as usize, false)); }} 0")
        sext = ""
        if op == "sext":
            sext = (f"if {w} > 0 && (v[{(w - 1) // 64}] >> {(w - 1) % 64}) & 1 == 1 "
                    f"{{ for i in 0..8 {{ v[i] |= if i * 64 + 64 <= {w} {{ 0 }} "
                    f"else if i * 64 >= {w} {{ u64::MAX }} "
                    f"else {{ u64::MAX << ({w} % 64) }}; }} }} ")
        return (f"unsafe {{ let mut v = bits_read(a0 as usize as *const u8, {w}); "
                f"{sext}bits_write(a1 as usize as *mut u8, {d}, v); }}")
    m = re.match(r"^__cl_bits_(\d+)_concat_(\d+)_(\d+)$", name)
    if m:
        w, mm, d = int(m.group(1)), int(m.group(2)), int(m.group(3))
        return (f"unsafe {{ let a = bits_read(a0 as usize as *const u8, {w}); "
                f"let b = bits_read(a1 as usize as *const u8, {mm}); "
                f"bits_write(a2 as usize as *mut u8, {d}, "
                f"bits_bin(bits_shift(a, {mm}, true), b, 4)); }}")
    m = re.match(r"^__cl_bits_(\d+)_(\w+)$", name)
    if not m:
        return None
    w, op = int(m.group(1)), m.group(2)
    rd = lambda x: f"bits_read({x} as usize as *const u8, {w})"
    wr = lambda x, v: f"bits_write({x} as usize as *mut u8, {w}, {v})"
    binops = {"add": 0, "sub": 1, "mul": 2, "and": 3, "or": 4, "xor": 5}
    if op == "zero":
        return f"unsafe {{ {wr('a0', '[0; 8]')}; }}"
    if op == "ones":
        return f"unsafe {{ {wr('a0', '[u64::MAX; 8]')}; }}"
    if op == "from_u64":
        return f"unsafe {{ let mut v = [0u64; 8]; v[0] = a0 as u64; {wr('a1', 'v')}; }}"
    if op == "from_u128":
        return (f"unsafe {{ let mut v = [0u64; 8]; v[0] = a0 as u64; "
                f"v[1] = a1 as u64; {wr('a2', 'v')}; }}")
    if op == "from_bool":
        return f"unsafe {{ let mut v = [0u64; 8]; v[0] = (a0 != 0) as u64; {wr('a1', 'v')}; }}"
    if op == "to_u64":
        return f"unsafe {{ {rd('a0')}[0] as i64 }}"
    if op == "is_zero":
        return f"unsafe {{ if {rd('a0')}.iter().all(|&x| x == 0) {{ 1 }} else {{ 0 }} }}"
    if op == "to_bool":
        return f"unsafe {{ if {rd('a0')}.iter().any(|&x| x != 0) {{ 1 }} else {{ 0 }} }}"
    if op == "get":
        return (f"if a1 < 0 || a1 >= {w} {{ return -1; }} "
                f"unsafe {{ (({rd('a0')}[(a1 / 64) as usize] >> (a1 % 64)) & 1) as i32 }}")
    if op == "set":
        return (f"if a1 < 0 || a1 >= {w} {{ return 1; }} "
                f"unsafe {{ let mut v = {rd('a0')}; "
                f"if a2 != 0 {{ v[(a1 / 64) as usize] |= 1u64 << (a1 % 64); }} "
                f"else {{ v[(a1 / 64) as usize] &= !(1u64 << (a1 % 64)); }} "
                f"{wr('a0', 'v')}; }} 0")
    if op in binops:
        return (f"unsafe {{ let a = {rd('a0')}; let b = {rd('a1')}; "
                f"{wr('a2', f'bits_bin(a, b, {binops[op]})')}; }}")
    if op == "neg":
        return (f"unsafe {{ let a = {rd('a0')}; "
                f"{wr('a1', 'bits_bin([0; 8], a, 1)')}; }}")
    if op == "not":
        return (f"unsafe {{ let mut a = {rd('a0')}; "
                f"for x in a.iter_mut() {{ *x = !*x; }} {wr('a1', 'a')}; }}")
    if op in ("shl", "shr"):
        left = "true" if op == "shl" else "false"
        return (f"unsafe {{ let a = {rd('a0')}; "
                f"{wr('a2', f'bits_shift(a, a1 as usize, {left})')}; }}")
    if op == "cmp":
        return (f"unsafe {{ let a = {rd('a0')}; let b = {rd('a1')}; "
                f"for i in (0..8).rev() {{ "
                f"if a[i] != b[i] {{ return if a[i] < b[i] {{ -1 }} else {{ 1 }}; }} }} 0 }}")
    return None


# ---------------------------------------------------------------- driver
def gen_exports(sidecar, used):
    decls, arms, names = [], [], []
    sigs = {s["name"]: s for s in sidecar["export_sigs"]}
    for i, name in enumerate(used):
        sig = sigs[name]
        params = ", ".join("_: i64" for _ in sig["params"])
        decls.append(f'extern "C" {{ fn {name}({params}) -> i32; }}')
        nargs = len(sig["params"]) - 3
        args = ", ".join(["self_ptr as i64"] +
                         [f"args[{j}] as i64" for j in range(nargs)] +
                         ["out_ptr as i64", "desc as i64"])
        arms.append(f"        {i} => unsafe {{ {name}({args}) }},")
        names.append(name)
    body = "\n".join(decls)
    body += ("\nfn call_export(idx: usize, self_ptr: *mut u8, "
             "args: &[*mut u8; 4], out_ptr: *mut u8, desc: *mut u8) -> i32 {\n"
             "    match idx {\n" + "\n".join(arms) +
             '\n        _ => unreachable!(),\n    }\n}')
    return body, names


def rust_bytes(b):
    return "&[" + ",".join(str(x) for x in b) + "]"


def run_case(c, work):
    t0 = time.time()
    wasm_path = work / f"{c['name']}.wasm"
    extra = [c["helpers"]] if c["helpers"] else []
    r = subprocess.run([str(FRONTEND), "emit-wasm", c["model"],
                        str(wasm_path)] + extra,
                       cwd=ROOT, capture_output=True, text=True)
    emit_wasm_t = time.time() - t0
    if r.returncode != 0:
        return c["name"], f"emit-wasm failed: {r.stderr}"
    sidecar = json.loads((work / f"{c['name']}.wasm.json").read_text())

    t0 = time.time()
    native_dir = work / f"{c['name']}-native"
    r = subprocess.run([str(FRONTEND), "emit", c["model"],
                        str(native_dir)] + extra,
                       cwd=ROOT, capture_output=True, text=True)
    emit_native_t = time.time() - t0
    if r.returncode != 0:
        return c["name"], f"emit failed: {r.stderr}"

    # Layout values from the native stub.
    (native_dir / "examples").mkdir(exist_ok=True)
    (native_dir / "examples/layouts.rs").write_text(
        'fn main(){println!("{:?}", retire_m0::__CL_LAYOUTS.0);}')
    # Per-case target dir: stub crates all share the name
    # retire_m0, so a shared target dir serves stale rlibs.
    env = dict(os.environ,
               CARGO_TARGET_DIR=str(work / f"cargo-target-{c['name']}"))
    r = subprocess.run(["cargo", "run", "-q", "--manifest-path",
                        str(native_dir / "Cargo.toml"),
                        "--example", "layouts"],
                       capture_output=True, text=True, env=env)
    if r.returncode != 0:
        return c["name"], f"layouts extract failed: {r.stderr[-2000:]}"
    layout_values = ast.literal_eval(r.stdout.strip())
    assert len(layout_values) == len(sidecar["layouts"]), \
        (len(layout_values), len(sidecar["layouts"]))
    L = dict(zip(sidecar["layouts"], layout_values))

    # Instances + commits (auto-discovered *_next pairs).
    instances = []
    for i, (skey, patches, vecs) in enumerate(c["instances"]):
        size = L[f"ty.s_{skey}.size"]
        assert size < 0x2000, (skey, size)
        fields = {}
        for k, v in L.items():
            m = re.match(rf"ty\.s_{re.escape(skey)}\.f\.(\w+)\.off$", k)
            if m:
                fields[m.group(1)] = v
        ordered = sorted(fields.items(), key=lambda kv: kv[1])
        fsize = {}
        for j, (fname, foff) in enumerate(ordered):
            nxt = ordered[j + 1][1] if j + 1 < len(ordered) else size
            fsize[fname] = nxt - foff
        commits = []
        for fname, foff in fields.items():
            if fname.endswith("_next") and fname[:-5] in fields:
                base = fname[:-5]
                ssize = fsize[base]
                # payload offset from a matching next shim, else rule
                po = 1 if ssize <= 1 else 8
                for imp in sidecar["imports"]:
                    mm = match_key(L, imp["name"], "next", ["set"])
                    if mm and L[f"ty.{mm[0][2:]}.size"] == ssize:
                        po = payload_off(L, mm[0][2:])
                        break
                copy = min(ssize, fsize[fname] - po)
                commits.append([foff, po, copy, fields[base]])
        instances.append({
            "addr": inst_addr(i), "size": size,
            "init": [[fields[f], data.hex()] for f, data in patches],
            "vecs": [{"off": fields[f], "buf": vec_buf(i), "count": n}
                     for f, n in vecs],
            "commits": commits,
        })

    ctx = Ctx(L, random.Random(0xC0FFEE))
    c["stimulus"](ctx)
    used = []
    for op in ctx.ops:
        if "export" in op and op["export"] not in used:
            used.append(op["export"])

    spec = {
        "wasm": str(wasm_path), "sidecar": str(work / f"{c['name']}.wasm.json"),
        "layout_values": layout_values, "instances": instances,
        "ops": ctx.ops, "image": [BASE, END], "desc": DESC, "out": OUT,
        "out_size": 0x800, "out_log": 128, "log": LOG, "counter": COUNTER,
        "arg_addrs": ARG_ADDRS,
        "caller": {"accept_mod": 3, "reject_residue": 2,
                   "log_zero": c["log_zero"]},
        "shim_overrides": c["overrides"],
        "image_out": str(work / f"{c['name']}-wasm.bin"),
    }
    spec_path = work / f"{c['name']}-spec.json"
    spec_path.write_text(json.dumps(spec))

    # Native driver generation.
    tmpl = (HERE / "generic_driver.rs").read_text()
    exports_rs, export_names = gen_exports(sidecar, used)
    inst_rs = "&[" + ",".join(
        "Instance { addr: %d, init: &[%s], vecs: &[%s], commits: &[%s] }" % (
            inst["addr"],
            ",".join(f"({off}, {rust_bytes(bytes.fromhex(h))})"
                     for off, h in inst["init"]),
            ",".join(f"({v['off']}, {v['buf']}, {v['count']})"
                     for v in inst["vecs"]),
            ",".join(f"({a},{b},{cc},{d})" for a, b, cc, d in inst["commits"]),
        ) for inst in instances) + "]"
    ops_rs = []
    for op in ctx.ops:
        if "commit" in op:
            ops_rs.append(f"Op::Commit({op['commit']})")
        else:
            args = "&[" + ",".join(
                rust_bytes(bytes.fromhex(h)) for h in op["args"]) + "]"
            self_addr = f"Some({op['self']})" if "self" in op else "None"
            out_addr = f"Some({op['out']})" if "out" in op else "None"
            ops_rs.append(
                f"Op::Call {{ export: {used.index(op['export'])}, "
                f"inst: {op['inst']}, self_addr: {self_addr}, "
                f"out_addr: {out_addr}, args: {args} }}")
    driver = (tmpl
              .replace("__BASE__", str(BASE)).replace("__END__", str(END))
              .replace("__DESC__", str(DESC)).replace("__OUT__", str(OUT))
              .replace("__OUT_SIZE__", "0x800").replace("__OUT_LOG__", "128")
              .replace("__LOG__", str(LOG)).replace("__COUNTER__", str(COUNTER))
              .replace("__ARG_ADDRS__", str(ARG_ADDRS).replace("'", ""))
              .replace("__LAYOUTS__", "&[" + ",".join(map(str, layout_values)) + "]")
              .replace("__LOG_ZERO__", "&[" + ",".join(
                       f"({a},{b})" for a, b in c["log_zero"]) + "]")
              .replace("__ACCEPT_MOD__", "3").replace("__REJECT_RESIDUE__", "2")
              .replace("__SHIMS__", gen_shims(sidecar, L, c["overrides"]))
              .replace("__EXPORTS__", exports_rs)
              .replace("__INSTANCES__", inst_rs)
              .replace("__OPS__", "&[" + ",".join(ops_rs) + "]")
              .replace("__EXPORT_NAMES__",
                       "&[" + ",".join(json.dumps(n) for n in export_names) + "]"))
    driver_path = work / f"{c['name']}-driver.rs"
    driver_path.write_text(driver)
    objects = sorted(str(p) for p in native_dir.glob("model_*.o"))
    native_bin = work / f"{c['name']}-driver"
    r = subprocess.run(["rustc", "-O", str(driver_path)] +
                       [x for o in objects for x in ("-C", f"link-arg={o}")] +
                       ["-o", str(native_bin)],
                       capture_output=True, text=True)
    if r.returncode != 0:
        return c["name"], f"native driver build failed:\n{r.stderr[-3000:]}"

    r_wasm = subprocess.run(["node", str(HERE / "generic.mjs"), str(spec_path)],
                            capture_output=True, text=True)
    if r_wasm.returncode != 0:
        return c["name"], f"wasm run failed:\n{r_wasm.stderr[-3000:]}\n{r_wasm.stdout[-1000:]}"
    r_nat = subprocess.run([str(native_bin), str(work / f"{c['name']}-native.bin")],
                           capture_output=True, text=True)
    if r_nat.returncode != 0:
        return c["name"], f"native run failed rc={r_nat.returncode}:\n{r_nat.stderr[-2000:]}\n{r_nat.stdout[-1000:]}"

    def clean(out):
        return [ln for ln in out.splitlines()
                if not ln.startswith(("validate", "sp "))]
    wasm_lines, nat_lines = clean(r_wasm.stdout), clean(r_nat.stdout)
    problems = []
    if "validate true" not in r_wasm.stdout:
        problems.append("wasm validate != true")
    if wasm_lines != nat_lines:
        for i, (a, b) in enumerate(zip(wasm_lines, nat_lines)):
            if a != b:
                problems.append(f"stdout line {i}:\n  wasm:   {a}\n  native: {b}")
                break
        if len(wasm_lines) != len(nat_lines):
            problems.append(f"stdout lines {len(wasm_lines)} vs {len(nat_lines)}")
    img_w = (work / f"{c['name']}-wasm.bin").read_bytes()
    img_n = (work / f"{c['name']}-native.bin").read_bytes()
    diffs = [i for i in range(len(img_w)) if img_w[i] != img_n[i]]
    if diffs:
        problems.append(
            f"image diff {len(diffs)} bytes at "
            + ", ".join(f"{BASE + i:#x}({img_w[i]:02x}!={img_n[i]:02x})"
                        for i in diffs[:20]))
    faults = [ln.split("fault=")[1].split()[0] for ln in nat_lines
              if " fault=" in ln]
    nonzero = sum(1 for f in faults if f != "0")
    info = (f"{wasm_path.stat().st_size}B defined={len(sidecar['defined'])} "
            f"imports={len(sidecar['imports'])} "
            f"fallbacks={len(sidecar['fallbacks'])} "
            f"ops={len(ctx.ops)} fault_ops={nonzero} "
            f"emit_wasm={emit_wasm_t:.2f}s emit_native={emit_native_t:.2f}s "
            f"image_diff={len(diffs)}B")
    if sidecar["fallbacks"]:
        info += " fb=[" + "; ".join(
            f"{f['name']}: {f['error']}" for f in sidecar["fallbacks"]) + "]"
    return c["name"], (info, problems)


def main():
    keep = None
    argv = sys.argv[1:]
    if "--keep" in argv:
        i = argv.index("--keep")
        keep = Path(argv[i + 1])
        argv = argv[:i] + argv[i + 2:]
    names = argv or list(CASES)
    # /tmp may be a small tmpfs; cargo needs real disk.
    (ROOT / "target").mkdir(exist_ok=True)
    work = keep or Path(tempfile.mkdtemp(
        prefix="wasm-diff-", dir=ROOT / "target"))
    work.mkdir(parents=True, exist_ok=True)
    print(f"work dir: {work}")
    failed = 0
    for name in names:
        result_name, result = run_case(CASES[name], work)
        if isinstance(result, str):
            print(f"FAIL {result_name}: {result}")
            failed += 1
        else:
            info, problems = result
            print(f"{'FAIL' if problems else 'PASS'} {result_name}: {info}")
            for p in problems:
                print(f"  {p}")
            failed += bool(problems)
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
