// FST trace support for the JS host (batch 12b/12c).
//
// leafValue interprets one descriptor trace leaf
// (batch 10c) over arena memory, mirroring
// ratchet::trace::raw_leaf_sample: values are ASCII
// bits, MSB first, exactly `width` chars of 0/1/x.
// FstWriter writes the FST file (header scopes/vars in
// scope-sorted order, value-change sections), mirroring
// Sim::trace_fst_filtered_inner + fst-writer 0.3.2.

import fs from 'node:fs';
import zlib from 'node:zlib';

function rawBytes(host, base, offset, len) {
  if (!base || !len) return new Uint8Array(len);
  return host.readBytes(base + offset, len);
}

function condHolds(host, base, conds) {
  return conds.every(([off, val, kind]) => {
    if (kind === 0) return rawBytes(host, base, off, 1)[0] === val;
    if (kind === 1) return rawBytes(host, base, off, 1)[0] !== val;
    if (kind === 2) {
      const b = rawBytes(host, base, off, 4);
      return new DataView(b.buffer, b.byteOffset).getUint32(0, true) === val;
    }
    // Batch entry presence: written word > index.
    const b = rawBytes(host, base, off, 8);
    return new DataView(b.buffer, b.byteOffset).getBigUint64(0, true) >
      BigInt(val);
  });
}

export function leafX(width) {
  return 'x'.repeat(width);
}
export function leafBool(v) {
  return v ? '1' : '0';
}

/// Sample one leaf at value base `base`. `section` +
/// `indices` are accepted for section-relative
/// presence checks the caller already applied.
export function leafValue(host, leaf, base) {
  if (leaf.conds?.length && !condHolds(host, base, leaf.conds)) {
    return leafX(leaf.width);
  }
  switch (leaf.mode) {
    case 5:
      return leafX(leaf.width);
    case 3:
      return leafBool(rawBytes(host, base, leaf.offset, 1)[0] === 1);
    case 4:
      return leafBool(rawBytes(host, base, leaf.offset, 1)[0] !== 0);
    case 2: {
      const b = rawBytes(host, base, leaf.offset, 4);
      const tag = new DataView(b.buffer, b.byteOffset).getInt32(0, true);
      let idx = leaf.tag_map.indexOf(tag);
      if (idx < 0) idx = 0;
      return idx.toString(2).padStart(leaf.width, '0').slice(-leaf.width);
    }
    case 1:
    case 7: {
      // Opaque image: MSB byte first, each byte MSB
      // bit first; width == byte_len * 8.
      const bytes = rawBytes(host, base, leaf.offset, leaf.byte_len);
      let out = '';
      for (let i = bytes.length - 1; i >= 0; i--) {
        out += bytes[i].toString(2).padStart(8, '0');
      }
      out = out.slice(0, leaf.width);
      return out.padEnd(leaf.width, '0');
    }
    default: {
      // Little-endian integer: low `width` bits.
      const bytes = rawBytes(host, base, leaf.offset, leaf.byte_len);
      let out = '';
      for (let bit = leaf.width - 1; bit >= 0; bit--) {
        const byte = bytes[Math.floor(bit / 8)] ?? 0;
        out += (byte >> (bit % 8)) & 1 ? '1' : '0';
      }
      return out;
    }
  }
}

// FST writer: port of fst-writer 0.3.2 semantics for
// the subset Sim uses (Verilog file type, bit-vector
// signals, enum/bit/logic/longint var types, implicit
// direction, no aliasing, zlib-compressed value-change
// sections). Byte-identical to the typed writer modulo
// the header date string, given identical defs/samples
// and flush points (flush at >=1024 samples or >8 MiB
// buffered, right before the next sample).
export class FstWriter {
  constructor(path, defs, opts = {}) {
    this.path = path;
    this.defs = defs;
    this.startTime = opts.startTime ?? 0;
    this.version = opts.version ?? 'ratchet 0.1.0';
    this.date = opts.date ??
      `${Math.floor(Date.now() / 1000)}s since epoch`;
    this.scopeComponent = opts.scopeComponent ?? new Map();
    this.exclude = opts.exclude ?? [];
    this.twoStateNonEnum = opts.twoStateNonEnum ?? true;
    this.fd = fs.openSync(path, 'w');
    this.selected = [];
    this.ids = new Array(defs.length).fill(null);
    this.writeHeader();
    // Value-change state.
    this.time = null;
    this.lastValues = new Map(); // id -> string
    this.section = []; // [time, [[id, value], ...]]
    this.sectionBytes = 0;
    this.samplesSinceFlush = 0;
    this.finished = false;
  }

  writeHeader() {
    const selected = this.defs
      .map((def, i) => i)
      .filter((i) => !traceExcluded(this.exclude, this.defs[i].path.join('.')));
    selected.sort((a, b) => comparePath(this.defs[a].path, this.defs[b].path));
    this.selected = selected;
    // Build hierarchy entries in scope-sorted order.
    const entries = []; // {type:'scope'|'var'|'up', ...}
    const scopeStack = [];
    let nextId = 1;
    for (const i of selected) {
      const def = this.defs[i];
      const varName = def.path[def.path.length - 1];
      const scopePath = def.path.slice(0, -1);
      let common = 0;
      while (common < scopeStack.length && common < scopePath.length &&
             scopeStack[common] === scopePath[common]) common++;
      while (scopeStack.length > common) {
        entries.push({ type: 'up' });
        scopeStack.pop();
      }
      while (scopeStack.length < scopePath.length) {
        const seg = scopePath[scopeStack.length];
        scopeStack.push(seg);
        const component =
          this.scopeComponent.get(scopeStack.join('\0')) ?? '';
        entries.push({
          type: 'scope', name: seg, component,
          scopeType: component ? FST_SCOPE_MODULE : FST_SCOPE_STRUCT,
        });
      }
      const fstName = def.width > 1 ? `${varName}[${def.width - 1}:0]` : varName;
      entries.push({
        type: 'var', name: fstName, width: def.width,
        varType: varTypeOf(def.kind, this.twoStateNonEnum),
        id: nextId,
      });
      this.ids[i] = nextId;
      nextId += 1;
    }
    while (scopeStack.length) {
      entries.push({ type: 'up' });
      scopeStack.pop();
    }
    this.signalCount = nextId - 1;
    const chunks = [];
    chunks.push(headerBlock(this));
    chunks.push(hierarchyBlock(entries));
    // Geometry / enum blocks are emitted by fst-writer
    // only when needed; see writer.rs finish().
    for (const c of chunks) fs.writeSync(this.fd, c);
  }

  sample(cycle, values) {
    if (values.length !== this.defs.length) {
      throw new Error(
        `trace: sampled ${values.length} leaves for ${this.defs.length} signals (a frozen vec field changed length?)`);
    }
    if (this.samplesSinceFlush >= 1024 || this.sectionBytes > 8 * 1024 * 1024) {
      this.flushSection();
      this.samplesSinceFlush = 0;
    }
    const changes = [];
    values.forEach((value, i) => {
      const id = this.ids[i];
      if (id === null) return;
      if (this.lastValues.get(id) !== value) {
        changes.push([id, value]);
        this.lastValues.set(id, value);
        this.sectionBytes += value.length + 8;
      }
    });
    this.section.push([cycle, changes]);
    this.time = cycle;
    this.samplesSinceFlush += 1;
  }

  flushSection() {
    if (!this.section.length) return;
    const buf = valueChangeBlock(this.section, this.signalCount);
    fs.writeSync(this.fd, buf);
    this.section = [];
    this.sectionBytes = 0;
  }

  finish() {
    if (this.finished) return;
    this.finished = true;
    this.flushSection();
    fs.closeSync(this.fd);
  }
}

export function traceExcluded(patterns, dotted) {
  return patterns.some((pat) => {
    if (pat.includes('*')) {
      const re = new RegExp(
        '^' + pat.split('*').map(escapeRe).join('.*') + '$');
      return re.test(dotted);
    }
    return dotted === pat || dotted.startsWith(`${pat}.`) ||
      dotted.startsWith(`${pat}[`);
  });
}
function escapeRe(s) {
  return s.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
}
function comparePath(a, b) {
  const n = Math.min(a.length, b.length);
  for (let i = 0; i < n; i++) {
    if (a[i] < b[i]) return -1;
    if (a[i] > b[i]) return 1;
  }
  return a.length - b.length;
}

// FST constants (fst-writer types.rs).
const FST_SCOPE_MODULE = 0;
const FST_SCOPE_STRUCT = 16;
function varTypeOf(kind, twoStateNonEnum) {
  // kind: 0 Logic, 1 Bit, 2 Signed, 3 Enum.
  if (kind === 3) return FST_VAR_ENUM;
  if (kind === 1) return FST_VAR_BIT;
  if (kind === 2) return twoStateNonEnum ? FST_VAR_BIT : FST_VAR_LONGINT;
  return twoStateNonEnum ? FST_VAR_BIT : FST_VAR_LOGIC;
}
const FST_VAR_LOGIC = 16;
const FST_VAR_BIT = 17;
const FST_VAR_LONGINT = 22;
const FST_VAR_ENUM = 33;

function headerBlock(writer) {
  throw new Error('FstWriter header not yet implemented (batch 12c)');
}
function hierarchyBlock(entries) {
  void entries;
  throw new Error('FstWriter hierarchy not yet implemented (batch 12c)');
}
function valueChangeBlock(section, signalCount) {
  void section;
  void signalCount;
  void zlib;
  throw new Error('FstWriter value-change not yet implemented (batch 12c)');
}
