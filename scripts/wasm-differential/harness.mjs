// Differential harness: drives pipeline actions in wasm
// with JS shims. Native twin: driver.rs (same semantics,
// linked against the native model_*.o objects).
//
// Usage:
//   ratchet-frontend emit-wasm crates/ratchet-stdlib/src/pipeline.rs \
//     /tmp/pipeline.wasm frontend/ratchet-frontend/fixtures/m1_helpers.rs
//   ratchet-frontend emit crates/ratchet-stdlib/src/pipeline.rs \
//     /tmp/native frontend/ratchet-frontend/fixtures/m1_helpers.rs
//   # layout values: add a test to /tmp/native printing
//   # __CL_LAYOUTS.0 as a JSON array to /tmp/layouts.json
//   node scripts/wasm-differential/harness.mjs /tmp/pipeline.wasm \
//     /tmp/pipeline.wasm.json /tmp/layouts.json /tmp/wasm-image.bin
//   rustc -O scripts/wasm-differential/driver.rs \
//     $(for o in /tmp/native/model_*.o; do echo -C link-arg=$o; done) -o /tmp/driver
//   /tmp/driver /tmp/layouts.json /tmp/native-image.bin
// Outputs must match (except validate/sp/memhash lines);
// images differ only in struct padding bytes.
import fs from 'node:fs';
const [wasmPath, sidecarPath, layoutsPath, imagePath] = process.argv.slice(2);
const sidecar = JSON.parse(fs.readFileSync(sidecarPath, 'utf8'));
const layoutVals = JSON.parse(fs.readFileSync(layoutsPath, 'utf8'));
const memory = new WebAssembly.Memory({ initial: 32 });
const mem = () => new Uint8Array(memory.buffer);
const dv = () => new DataView(memory.buffer);
const BASE = 0x10000, DESC = BASE, FETCH = 0x12000, DECODE = 0x13000,
  EXEC = 0x14000, SINK = 0x15000, ARG = 0x16000, OUT = 0x16100, LOG = 0x17000;
let logN = 0;
const fdQ = [], deQ = []; // {bytes, readyCycle}
let cycle = 0;
const faults = [];
let ex; // exports, set after instantiation (shims reenter)

const payloadSize = (key) => ({
  s_DecPkt: 32, s_FetchPkt: 24, s_RetirePkt: 16, u32: 4, u64: 8,
  bool: 1, a_i64_8: 64, unit: 0,
})[key];
function logCall(id, result, argPtr, argSize) {
  const o = LOG + logN * 40; logN++;
  dv().setUint32(o, id, true); dv().setInt32(o + 4, result, true);
  mem().fill(0, o + 8, o + 40);
  if (argSize) mem().copyWithin(o + 8, argPtr, argPtr + Math.min(argSize, 32));
}
function callerTryCall(ptr, arg, out, kind) {
  ptr = Number(ptr); arg = Number(arg); out = Number(out);
  if (mem()[ptr] === 0) return -1;
  let result = 0, id = 0, argSize = 0;
  if (ptr === FETCH + 304) { // fetch.send -> fd queue cap2
    id = 1; argSize = 24;
    if (fdQ.length < 2) { fdQ.push(mem().slice(arg, arg + 24)); result = 1; }
  } else if (ptr === DECODE + 88) { // decode.deq_in <- fd
    id = 2;
    if (fdQ.length) { mem().set(fdQ.shift(), out); result = 1; }
  } else if (ptr === DECODE + 96) { // decode.send -> de queue cap2 (normal)
    id = 3; argSize = 32;
    if (deQ.length < 2) { deQ.push({ b: mem().slice(arg, arg + 32), ready: cycle + 1 }); result = 1; }
  } else if (ptr === EXEC + 168) { // exec.deq_in <- de
    id = 4;
    if (deQ.length && deQ[0].ready <= cycle) { mem().set(deQ.shift().b, out); result = 1; }
  } else if (ptr === EXEC + 176) { // exec.retire -> sink.recv
    id = 5; argSize = 16;
    const f = ex.__cl_RetireSinkCL_recv(SINK, arg, OUT, DESC);
    faults.push(f); result = f === 0 ? 1 : 0;
  } else if (ptr === EXEC + 184) { // exec.redirect -> fetch.redirect
    id = 6; argSize = 4;
    const f = ex.__cl_FetchCL_redirect(FETCH, arg, OUT, DESC);
    faults.push(f); result = f === 0 ? 1 : 0;
  } else { throw new Error('unknown caller ptr ' + ptr.toString(16)); }
  logCall(id, result, arg, argSize);
  return result;
}
function makeShim(name) {
  let m;
  if (name === '__cl_copy') return (dst, src, len) => {
    dst = Number(dst); src = Number(src); len = Number(len);
    mem().copyWithin(dst, src, src + len);
  };
  if ((m = name.match(/^__cl_caller_(.+)_try_call$/))) return (p, a, o) => callerTryCall(p, a, o);
  if ((m = name.match(/^__cl_cl_new_(.+)$/))) {
    const size = layoutVals[sidecar.layouts.indexOf(`ty.s_${m[1]}.size`)] || 0;
    return (out) => { mem().fill(0, Number(out), Number(out) + size); };
  }
  if ((m = name.match(/^__cl_pending_p_(.+)_(set|valid|consume|peek)$/))) {
    const size = payloadSize(m[1]), op = m[2];
    return (ptr, arg) => {
      ptr = Number(ptr); arg = Number(arg);
      const state = mem()[ptr];
      if (op === 'valid') return state === 1 ? 1 : 0;
      if (op === 'set') {
        if (state === 1) return 1;
        mem().copyWithin(ptr + 8, arg, arg + size); mem()[ptr] = 1; return 0;
      }
      if (op === 'consume') {
        if (state === 0) return 2;
        if (state === 2) return 3;
        mem().copyWithin(arg, ptr + 8, ptr + 8 + size); mem()[ptr] = 2; return 0;
      }
      if (state !== 1) return 7;
      mem().copyWithin(arg, ptr + 8, ptr + 8 + size); return 0;
    };
  }
  if ((m = name.match(/^__cl_next_n_(.+)_set$/))) {
    const size = payloadSize(m[1]), po = m[1] === 'bool' ? 1 : 8;
    return (ptr, arg) => {
      ptr = Number(ptr); arg = Number(arg);
      mem().copyWithin(ptr + po, arg, arg + size); mem()[ptr] = 1; return 0;
    };
  }
  if ((m = name.match(/^__cl_poison_z_(.+)_(set|get|is_init)$/))) {
    const size = payloadSize(m[1]), op = m[2];
    return (ptr, arg) => {
      ptr = Number(ptr); arg = Number(arg);
      if (op === 'is_init') return mem()[ptr] ? 1 : 0;
      if (op === 'set') { mem().copyWithin(ptr + 8, arg, arg + size); mem()[ptr] = 1; return 0; }
      if (!mem()[ptr]) return 6;
      mem().copyWithin(arg, ptr + 8, ptr + 8 + size); return 0;
    };
  }
  if ((m = name.match(/^__cl_opt_(some|none|is_some|payload)_o_(.+)$/))) {
    const size = payloadSize(m[2]) || 1, op = m[1];
    return (a, b) => {
      a = Number(a); b = Number(b);
      if (op === 'some') { mem().copyWithin(b, a, a + size); mem()[b + size - 1] = 1; }
      else if (op === 'none') { mem()[a + size - 1] = 0; }
      else if (op === 'is_some') return mem()[a + size - 1] ? 1 : 0;
      else mem().copyWithin(b, a, a + size);
    };
  }
  if (name === '__cl_enum_e_Op_tag') return (ptr) => BigInt(mem()[Number(ptr)]);
  if (name === '__cl_enum_e_Op_from_tag') return (tag, out) => {
    tag = Number(tag); out = Number(out);
    if (tag > 6) return 1;
    mem()[out] = tag; return 0;
  };
  throw new Error('no shim for ' + name);
}
const env = { memory };
for (const imp of sidecar.imports) env[imp.name] = makeShim(imp.name);
const bytes = fs.readFileSync(wasmPath);
console.log('validate', WebAssembly.validate(bytes));
const inst = await WebAssembly.instantiate(bytes, { env });
ex = inst.instance.exports;

// Init image
mem().fill(0, BASE, 0x20000);
layoutVals.forEach((v, i) => dv().setBigUint64(DESC + i * 8, BigInt(v), true));
const prog = [ // op,rd,rs1,rs2,imm,target
  [0,1,0,0,6,0],[0,2,0,0,3,0],[1,3,1,2,0,0],[3,4,3,2,0,0],[0,5,4,0,4,0],
  [1,6,5,5,0,0],[4,0,6,1,0,8],[0,7,6,0,1,0],[2,7,7,2,0,0],[5,0,7,0,0,12],
  [0,1,0,0,999,0],[0,2,0,0,999,0],[0,1,7,0,8,0],[1,2,1,4,0,0],[2,3,2,6,0,0],
  [6,0,3,0,0,0]];
prog.forEach(([op, rd, rs1, rs2, imm, target], i) => {
  const o = FETCH + 48 + i * 16;
  dv().setBigInt64(o, BigInt(imm), true);
  dv().setUint32(o + 8, target, true);
  mem()[o + 12] = rd; mem()[o + 13] = rs1; mem()[o + 14] = rs2; mem()[o + 15] = op;
});
for (const p of [FETCH + 304, DECODE + 88, DECODE + 96, EXEC + 168, EXEC + 176, EXEC + 184])
  mem()[p] = 1;

const nextMap = [ // [comp, nextOff, payloadOff, size, stateOff]
  [FETCH, 328, 8, 4, 352], [FETCH, 356, 1, 1, 360], [FETCH, 358, 1, 1, 361],
  [FETCH, 0, 8, 8, 312], [FETCH, 24, 8, 8, 320],
  [DECODE, 0, 8, 8, 104], [DECODE, 24, 8, 8, 112],
  [EXEC, 0, 8, 64, 192], [EXEC, 80, 8, 8, 256], [EXEC, 104, 8, 8, 264],
  [EXEC, 272, 8, 4, 284], [EXEC, 288, 1, 1, 290],
];
function commit() {
  for (const [comp, noff, po, size, soff] of nextMap) {
    if (mem()[comp + noff]) {
      mem().copyWithin(comp + soff, comp + noff + po, comp + noff + po + size);
      mem()[comp + noff] = 0;
    }
  }
}
for (cycle = 0; cycle < 40; cycle++) {
  faults.push(ex.__cl_ExecuteCL_up_exec(EXEC, OUT, DESC));
  faults.push(ex.__cl_FetchCL_up_fetch(FETCH, OUT, DESC));
  faults.push(ex.__cl_DecodeCL_up_decode(DECODE, OUT, DESC));
  faults.push(ex.__cl_RetireSinkCL_up_log(SINK, OUT, DESC));
  commit();
  if (mem()[SINK + 800] && cycle > 30) break;
}
const count = Number(dv().getBigUint64(SINK + 768, true));
const log = [];
for (let i = 0; i < count; i++)
  log.push([dv().getUint32(SINK + 512 + i * 4, true), Number(dv().getBigInt64(SINK + i * 8, true))]);
const regs = [...Array(8)].map((_, i) => Number(dv().getBigInt64(EXEC + 192 + i * 8, true)));
console.log('faults', faults.join(','));
console.log('retired', count, JSON.stringify(log));
console.log('regs', regs.join(','));
console.log('fetch pc/issued/stall/halted', dv().getUint32(FETCH + 352, true),
  Number(dv().getBigUint64(FETCH + 320, true)), Number(dv().getBigUint64(FETCH + 312, true)), mem()[FETCH + 360]);
console.log('decode fwd/stall', Number(dv().getBigUint64(DECODE + 104, true)),
  Number(dv().getBigUint64(DECODE + 112, true)));
console.log('exec dropped/completed', Number(dv().getBigUint64(EXEC + 256, true)),
  Number(dv().getBigUint64(EXEC + 264, true)));
// Fault-path cases: double redirect / double recv.
dv().setUint32(ARG, 7, true);
const extra = [];
extra.push(ex.__cl_FetchCL_redirect(FETCH, ARG, OUT, DESC));
extra.push(ex.__cl_FetchCL_redirect(FETCH, ARG, OUT, DESC));
extra.push(ex.__cl_FetchCL_up_fetch(FETCH, OUT, DESC));
commit();
dv().setUint32(ARG, 9, true);
extra.push(ex.__cl_FetchCL_redirect(FETCH, ARG, OUT, DESC));
extra.push(ex.__cl_FetchCL_up_fetch(FETCH, OUT, DESC));
commit();
mem().fill(0, ARG, ARG + 16);
dv().setBigInt64(ARG, 42n, true); dv().setUint32(ARG + 8, 99, true);
extra.push(ex.__cl_RetireSinkCL_recv(SINK, ARG, OUT, DESC));
extra.push(ex.__cl_RetireSinkCL_recv(SINK, ARG, OUT, DESC));
extra.push(ex.__cl_RetireSinkCL_up_log(SINK, OUT, DESC));
extra.push(ex.__cl_RetireSinkCL_recv(SINK, ARG, OUT, DESC));
extra.push(ex.__cl_RetireSinkCL_up_log(SINK, OUT, DESC));
extra.push(ex.__cl_RetireSinkCL_retired_count(SINK, OUT, DESC));
console.log('extra faults', extra.join(','), 'count_out', Number(dv().getBigUint64(OUT, true)),
  'fetch pc', dv().getUint32(FETCH + 352, true));
let h = 0xcbf29ce484222325n;
for (let i = BASE; i < 0x20000; i++) { h ^= BigInt(mem()[i]); h = (h * 0x100000001b3n) & 0xffffffffffffffffn; }
console.log('memhash', h.toString(16));
console.log('sp', ex.__cl_sp.value);
if (imagePath) fs.writeFileSync(imagePath, mem().slice(BASE, 0x20000));
