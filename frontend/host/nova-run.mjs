// Nova O3CoreBareMetalTb driver over the JS host
// (batch 12b): runs a RISC-V ELF through the
// frontend-emitted wasm with no rustc in the loop.
// Mirrors nova_run's standalone mode output.
//
// Usage:
//   ratchet-frontend emit-tree-tb-wasm nova/src/lib.rs /tmp/nova.wasm
//   node frontend/host/nova-run.mjs /tmp/nova.wasm --elf <elf>
//     [--max-cycles N] [--exit-addr A] [--mem-latency N]
//     [--tlb-latency N] [--ic-rand] [--ic-rand-seed N]
//     [--fst path] [--regs] [--kdb path] [--project name]
//
// KDB/FST env contract (used by `ratchet-frontend
// build`): RATCHET_KDB=<path> writes the design
// database after construction/elaboration (project
// from RATCHET_KDB_PROJECT, default "nova");
// RATCHET_KDB_ONLY=1 exits right after writing it
// (--elf then optional); RATCHET_FST=<path> starts the
// FST trace. Explicit options win over env.

import fs from 'node:fs';
import { RatchetHost } from './ratchet-host.mjs';

function findElfSymbol(data, symName) {
  if (data.length < 64 || data[0] !== 0x7f || data[4] !== 2 || data[5] !== 1) {
    return null;
  }
  const dv = new DataView(data.buffer, data.byteOffset, data.byteLength);
  const rd16 = (o) => dv.getUint16(o, true);
  const rd32 = (o) => dv.getUint32(o, true);
  const rd64 = (o) => Number(dv.getBigUint64(o, true));
  const eShoff = rd64(40);
  const eShentsize = rd16(58);
  const eShnum = rd16(60);
  if (!eShoff || eShentsize < 64) return null;
  for (let s = 0; s < eShnum; s++) {
    const sh = eShoff + s * eShentsize;
    if (rd32(sh + 4) !== 2) continue; // SHT_SYMTAB
    const shOffset = rd64(sh + 24);
    const shSize = rd64(sh + 32);
    const shLink = rd32(sh + 40);
    const shEntsize = rd64(sh + 56);
    if (shEntsize < 24 || shLink >= eShnum) continue;
    const strSh = eShoff + shLink * eShentsize;
    const strOff = rd64(strSh + 24);
    const strSz = rd64(strSh + 32);
    const strtab = data.subarray(strOff, strOff + strSz);
    const nsyms = Math.floor(shSize / shEntsize);
    for (let k = 0; k < nsyms; k++) {
      const sym = shOffset + k * shEntsize;
      const stName = rd32(sym);
      const stValue = rd64(sym + 8);
      if (stName < strtab.length) {
        let end = strtab.indexOf(0, stName);
        if (end < 0) end = strtab.length;
        const name = new TextDecoder().decode(strtab.subarray(stName, end));
        if (name === symName) return stValue;
      }
    }
  }
  return null;
}

export async function runNova(wasmPath, opts = {}) {
  const kdbPath = opts.kdb ?? process.env.RATCHET_KDB ?? null;
  const project = opts.project ??
    process.env.RATCHET_KDB_PROJECT ?? 'nova';
  const kdbOnly = opts.kdbOnly ??
    (!!process.env.RATCHET_KDB_ONLY &&
     process.env.RATCHET_KDB_ONLY !== '0');
  const fstPath = opts.fst ?? process.env.RATCHET_FST ?? null;
  const sidecar = JSON.parse(fs.readFileSync(`${wasmPath}.json`, 'utf8'));
  const host = new RatchetHost(sidecar);
  const bytes = fs.readFileSync(wasmPath);
  const t0 = performance.now();
  await host.instantiate(bytes);
  const tInst = performance.now();

  // Plain-method symbols come from the sidecar table:
  // TB entry methods of a generic-with-defaults TB are
  // seeded plaincall instances, not __cl_method_*.
  const plainSymbol = (comp, name) => {
    const row = (sidecar.runtime?.plain_methods ?? [])
      .find((m) => m.comp === comp && m.name === name);
    if (!row) throw new Error(`plain method ${comp}.${name} missing`);
    return row.symbol;
  };
  const tbMethod = (name) => plainSymbol('O3CoreBareMetalTb', name);

  const cfgLayout = host.typeLayout('s_BareMetalConfig');
  const cfg = host.callMethod(
    plainSymbol('BareMetalConfig', 'default'), 0, [], cfgLayout.size);
  const setCfg = (field, value) => {
    host.writeU64(cfg + cfgLayout.field_offsets.get(field), value);
  };
  const elf = opts.elf ? fs.readFileSync(opts.elf) : null;
  if (opts.exitAddr !== undefined) setCfg('exit_addr', opts.exitAddr);
  else if (elf) {
    const tohost = findElfSymbol(elf, 'tohost');
    if (tohost !== null) setCfg('exit_addr', tohost);
  }
  if (opts.maxCycles !== undefined) setCfg('max_cycles', opts.maxCycles);
  if (opts.memLatency !== undefined) setCfg('mem_latency', opts.memLatency);
  if (opts.tlbLatency !== undefined) setCfg('tlb_latency', opts.tlbLatency);
  if (opts.icRand) {
    host.u8()[cfg + cfgLayout.field_offsets.get('ic_rand_en')] = 1;
  }
  if (opts.icRandSeed !== undefined) setCfg('ic_rand_seed', opts.icRandSeed);

  const tbLayout = host.typeLayout('s_O3CoreBareMetalTb');
  const tb = host.callMethod(
    tbMethod('new'), 0, [cfg], tbLayout.size);
  const tBuild = performance.now();

  // load_elf_bytes(&[u8]) -> Result<u64, String>
  if (elf) {
  const elfPtr = host.alloc(elf.length, 1);
  host.writeBytes(elfPtr, elf);
  const slice = host.alloc(16, 8);
  host.writeU64(slice, elfPtr);
  host.writeU64(slice + 8, elf.length);
  const resLayout = host.typeLayout('res_u64_string');
  const loadRes = host.callMethod(
    tbMethod('load_elf_bytes'), tb, [slice], resLayout.size);
  if (host.dv().getUint32(loadRes, true) !== 0) {
    throw new Error(`failed to load ELF: ${host.readString(loadRes + 8)}`);
  }
  }

  const simAddr = tb + tbLayout.field_offsets.get('sim');
  const sim = host.simAt(simAddr);
  let kdbBytes = null;
  if (kdbPath) {
    const kdb = host.emitKdb(sim, project);
    fs.writeFileSync(kdbPath, kdb);
    kdbBytes = kdb.length;
    console.log(`kdb: ${kdbPath} (${kdbBytes} bytes, project ${project})`);
  }
  if (kdbOnly) {
    return {
      ok: true, exitCode: 0, error: null, cycles: 0, insts: 0, pc: 0,
      regs: [], schedule: sim.nodeNames, traceSignals: null, kdbBytes,
      timingMs: { instantiate: tInst - t0, build: tBuild - tInst, run: 0 },
      allocStats: host.allocStats,
      memoryBytes: host.memory.buffer.byteLength,
    };
  }
  let traceLayout = null;
  if (fstPath) {
    traceLayout = host.startTrace(sim, fstPath);
  }
  const runRes = host.callMethod(
    tbMethod('run_until_halt'), tb, [], resLayout.size);
  const tRun = performance.now();
  if (fstPath) {
    host.callMethod(tbMethod('trace_finish'), tb, [],
      host.typeLayout('res_unit_string').size);
  }
  const cycles = host.readU64(tb + tbLayout.field_offsets.get('cycles'));
  const instsOut = host.callMethod(
    tbMethod('committed_inst_count'), tb, [], 8);
  const insts = host.readU64(instsOut);
  const pcOut = host.callMethod(
    tbMethod('commit_pc'), tb, [], 8);
  const pc = host.readU64(pcOut);
  const regs = [];
  if (opts.regs) {
    for (let r = 1; r < 32; r++) {
      const arg = host.alloc(8, 8);
      host.writeU64(arg, r);
      const out = host.callMethod(
        tbMethod('read_xreg'), tb, [arg], 8);
      regs.push(host.readU64(out));
    }
  }
  const tag = host.dv().getUint32(runRes, true);
  const result = {
    ok: tag === 0,
    exitCode: tag === 0 ? host.readU64(runRes + 8) : null,
    error: tag === 0 ? null : host.readString(runRes + 8),
    cycles, insts, pc, regs,
    schedule: sim.nodeNames,
    traceSignals: traceLayout ? traceLayout.defs.length : null,
    kdbBytes,
    timingMs: {
      instantiate: tInst - t0,
      build: tBuild - tInst,
      run: tRun - tBuild,
    },
    allocStats: host.allocStats,
    memoryBytes: host.memory.buffer.byteLength,
  };
  return result;
}

if (import.meta.url === `file://${process.argv[1]}`) {
  const args = process.argv.slice(2);
  const wasmPath = args[0];
  const opts = {};
  for (let i = 1; i < args.length; i++) {
    const a = args[i];
    const next = () => args[++i];
    if (a === '--elf') opts.elf = next();
    else if (a === '--max-cycles') opts.maxCycles = Number(next());
    else if (a === '--exit-addr') opts.exitAddr = Number(next());
    else if (a === '--mem-latency') opts.memLatency = Number(next());
    else if (a === '--tlb-latency') opts.tlbLatency = Number(next());
    else if (a === '--ic-rand') opts.icRand = true;
    else if (a === '--ic-rand-seed') opts.icRandSeed = Number(next());
    else if (a === '--fst') opts.fst = next();
    else if (a === '--kdb') opts.kdb = next();
    else if (a === '--project') opts.project = next();
    else if (a === '--kdb-only') opts.kdbOnly = true;
    else if (a === '--regs') opts.regs = true;
    else throw new Error(`unknown argument: ${a}`);
  }
  const r = await runNova(wasmPath, opts);
  if (r.ok) {
    const status = r.exitCode === 0 || r.exitCode === 1 ? 'PASS' : 'FAIL';
    console.log(
      `RESULT ${opts.elf}: ${status} exit_code=0x${r.exitCode.toString(16)} ` +
      `cycles=${r.cycles} insts=${r.insts}`);
  } else {
    console.log(
      `ERROR: ${r.error} (cycles=${r.cycles} insts=${r.insts} pc=0x${r.pc.toString(16)})`);
  }
  if (opts.regs) {
    console.log(`pc=0x${r.pc.toString(16)} regs=${r.regs.map((x) => `0x${x.toString(16)}`).join(',')}`);
  }
  console.error(
    `timing instantiate=${r.timingMs.instantiate.toFixed(1)}ms ` +
    `build=${r.timingMs.build.toFixed(1)}ms run=${r.timingMs.run.toFixed(1)}ms ` +
    `memory=${r.memoryBytes} allocs=${r.allocStats.allocs}`);
  process.exit(r.ok && (r.exitCode === 0 || r.exitCode === 1) ? 0 : 1);
}
