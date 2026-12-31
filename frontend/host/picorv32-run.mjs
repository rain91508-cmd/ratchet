// WHAT ratchet-picorv32 demo driver over the JS host:
// wasm twin of picorv32-run.c. Runs the demo SoC
// (SocCL::construct(sim, Vec<u32> firmware)) through
// the frontend-emitted wasm with no rustc in the loop.
//
// Usage:
//   ratchet-frontend emit-tb-wasm model.rs model.wasm
//   node frontend/host/picorv32-run.mjs model.wasm \
//     firmware.hex [dump.fst] [--fst path] [--kdb path]
//     [--project name] [--max-cycles N]
//
// KDB/FST env contract (used by `ratchet-frontend
// build`): RATCHET_KDB=<path> writes the design
// database after elaboration (project from
// RATCHET_KDB_PROJECT, default "soc_tb");
// RATCHET_KDB_ONLY=1 exits right after writing it
// (firmware argument then optional); RATCHET_FST=<path>
// starts the FST trace. Explicit options win over env.

import fs from 'node:fs';
import { RatchetHost } from './ratchet-host.mjs';

export async function runPicorv32(wasmPath, opts = {}) {
  const kdbPath = opts.kdb ?? process.env.RATCHET_KDB ?? null;
  const project = opts.project ??
    process.env.RATCHET_KDB_PROJECT ?? 'soc_tb';
  const kdbOnly = opts.kdbOnly ??
    (!!process.env.RATCHET_KDB_ONLY &&
     process.env.RATCHET_KDB_ONLY !== '0');
  const fstPath = opts.fst ?? process.env.RATCHET_FST ?? null;
  const maxCycles = opts.maxCycles ?? 200000;

  const sidecar = JSON.parse(fs.readFileSync(`${wasmPath}.json`, 'utf8'));
  const host = new RatchetHost(sidecar);
  await host.instantiate(fs.readFileSync(wasmPath));

  let words = [];
  if (opts.firmware) {
    const hex = fs.readFileSync(opts.firmware, 'utf8');
    words = hex.split('\n').map((s) => s.trim())
      .filter((s) => s && !s.startsWith('//'))
      .map((s) => parseInt(s, 16) >>> 0);
    while (words.length && words[words.length - 1] === 0) words.pop();
    console.log(`firmware: ${words.length} words`);
  } else if (!kdbOnly) {
    throw new Error('picorv32-run: firmware.hex argument required');
  }

  const { sim, simRef } = host.makeSimRef();
  const row = host.plainMethod('SocCL', 'construct');
  const top = host.callMethod(
    row.symbol, 0, [simRef, host.makeVecU32(words)], 16);
  const simObj = host.simAt(sim);
  host.elaborateSim(simObj);

  let kdbBytes = null;
  if (kdbPath) {
    const kdb = host.emitKdb(simObj, project);
    fs.writeFileSync(kdbPath, kdb);
    kdbBytes = kdb.length;
    console.log(`kdb: ${kdbPath} (${kdbBytes} bytes, project ${project})`);
  }
  if (kdbOnly) return { kdbBytes, cycles: 0, result: 'kdb-only' };

  const inst = (h) => host.readU64(host.readU64(h) + 16);
  const off = (ty, f) => host.typeLayout(ty).field_offsets.get(f);
  const soc = inst(top);
  const cpu = inst(soc + off('s_SocCL', 'cpu'));
  const tb = inst(soc + off('s_SocCL', 'tb'));

  let traceSignals = null;
  if (fstPath) {
    traceSignals = host.startTrace(simObj, fstPath).defs.length;
  }
  let cycles = 0;
  let printed = 0;
  let result = 'timeout';
  for (;;) {
    host.tickSim(simObj, null);
    cycles++;
    const ulen = host.dv().getUint32(tb + off('s_SocTbCL', 'uart_len'), true);
    if (ulen > printed) {
      process.stdout.write(new TextDecoder().decode(host.readBytes(
        tb + off('s_SocTbCL', 'uart') + printed, ulen - printed)));
      printed = ulen;
    }
    if (host.u8()[tb + off('s_SocTbCL', 'done')]) {
      result = 'done';
      break;
    }
    if (host.u8()[tb + off('s_SocTbCL', 'resetn')] &&
        host.u8()[cpu + off('s_Picorv32CL', 'trap')]) {
      result = 'trap';
      break;
    }
    if (cycles >= maxCycles) break;
  }
  if (fstPath) host.finishTrace(simObj);
  const pc = host.dv().getUint32(cpu + off('s_Picorv32CL', 'reg_pc'), true);
  const countInstr = host.readU64(cpu + off('s_Picorv32CL', 'count_instr'));
  const countCycle = host.readU64(cpu + off('s_Picorv32CL', 'count_cycle'));
  console.log(
    `\n${result === 'done' ? 'DONE: program signalled completion' :
      result === 'trap' ? 'CPU TRAP' : 'TIMEOUT'}`);
  console.log(
    `picorv32: ${cycles} cycles, pc=0x${pc.toString(16).padStart(8, '0')} ` +
    `count_instr=${countInstr} count_cycle=${countCycle}`);
  return { kdbBytes, cycles, result, pc, countInstr, countCycle, traceSignals };
}

if (import.meta.url === `file://${process.argv[1]}`) {
  const args = process.argv.slice(2);
  const wasmPath = args[0];
  const opts = {};
  for (let i = 1; i < args.length; i++) {
    const a = args[i];
    const next = () => args[++i];
    if (a === '--fst') opts.fst = next();
    else if (a === '--kdb') opts.kdb = next();
    else if (a === '--project') opts.project = next();
    else if (a === '--kdb-only') opts.kdbOnly = true;
    else if (a === '--max-cycles') opts.maxCycles = Number(next());
    else if (!a.startsWith('-') && !opts.firmware) opts.firmware = a;
    else if (!a.startsWith('-') && !opts.fst) opts.fst = a;
    else throw new Error(`unknown argument: ${a}`);
  }
  const r = await runPicorv32(wasmPath, opts);
  process.exit(r.result === 'done' || r.result === 'kdb-only' ? 0 : 1);
}
