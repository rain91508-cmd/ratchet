//! `ratchet-frontend build`: one-invoke generate +
//! compile executable.
//!
//! A single invocation emits the model (native NO_STUB
//! objects and/or wasm + sidecar), writes the host
//! runtime sources next to the outputs, compiles/links
//! a native executable with `cc` (or a ready-to-run
//! wasm + node runner), and generates the KDB design
//! database — no separate manual steps.
//!
//! KDB generation is necessarily a *run* of the built
//! model, not a compile-time emit: the instance
//! hierarchy, bindings, and frozen vec lengths are
//! created by construct/build code at run time. So
//! `build` runs the executable (or wasm runner) once
//! in KDB-only mode via the driver env contract
//! (`RATCHET_KDB`, `RATCHET_KDB_PROJECT`,
//! `RATCHET_KDB_ONLY=1`, `RATCHET_FST`); with `--run`
//! the same single run produces the KDB and executes.
//! Builtin (`picorv32`, `nova`) and generated
//! (`generic`) drivers implement the contract; a
//! custom `--driver <path.c>` must too, and `build`
//! errors honestly if no KDB file appears.
//!
//! This is a native-host command: it spawns `cc` /
//! `node`. The wasm-hosted frontend (browser/WASI)
//! cannot subprocess and reports that instead.

use std::path::{Path, PathBuf};
use std::process::Command;

#[cfg(not(target_arch = "wasm32"))]
mod host_sources {
    pub const FILES: &[(&str, &str)] = &[
        ("ratchet-host.c", include_str!("../../host/ratchet-host.c")),
        ("ratchet-host.h", include_str!("../../host/ratchet-host.h")),
        ("elab.c", include_str!("../../host/elab.c")),
        ("elab.h", include_str!("../../host/elab.h")),
        ("fst.c", include_str!("../../host/fst.c")),
        ("fst.h", include_str!("../../host/fst.h")),
        ("nova-run.c", include_str!("../../host/nova-run.c")),
        ("picorv32-run.c", include_str!("../../host/picorv32-run.c")),
        ("ratchet-host.mjs", include_str!("../../host/ratchet-host.mjs")),
        ("elab.mjs", include_str!("../../host/elab.mjs")),
        ("fst.mjs", include_str!("../../host/fst.mjs")),
        ("kdb.mjs", include_str!("../../host/kdb.mjs")),
        ("nova-run.mjs", include_str!("../../host/nova-run.mjs")),
        ("picorv32-run.mjs", include_str!("../../host/picorv32-run.mjs")),
    ];
}

struct Opts {
    model: PathBuf,
    out_dir: PathBuf,
    extra: Vec<PathBuf>,
    tree: bool,
    tb: bool,
    native: bool,
    wasm: bool,
    name: Option<String>,
    driver: String,
    entry: Option<(String, String)>,
    project: Option<String>,
    kdb: Option<PathBuf>,
    no_kdb: bool,
    fst: Option<PathBuf>,
    cc: String,
    node: String,
    cycles: u64,
    run: bool,
    run_args: Vec<String>,
}

fn parse(args: &[String]) -> Result<Opts, String> {
    let mut positional: Vec<String> = Vec::new();
    let mut o = Opts {
        model: PathBuf::new(),
        out_dir: PathBuf::new(),
        extra: Vec::new(),
        tree: false,
        tb: true,
        native: false,
        wasm: false,
        name: None,
        driver: "generic".to_string(),
        entry: None,
        project: None,
        kdb: None,
        no_kdb: false,
        fst: None,
        cc: std::env::var("CC").unwrap_or_else(|_| "cc".to_string()),
        node: "node".to_string(),
        cycles: 0,
        run: false,
        run_args: Vec::new(),
    };
    let mut i = 0;
    while i < args.len() {
        let a = &args[i];
        let mut next = |what: &str| -> Result<String, String> {
            i += 1;
            args.get(i)
                .cloned()
                .ok_or_else(|| format!("build: {what} needs a value"))
        };
        match a.as_str() {
            "--" => {
                o.run = true;
                o.run_args = args[i + 1..].to_vec();
                break;
            }
            "--tree" => o.tree = true,
            "--tb" => o.tb = true,
            "--no-tb" => o.tb = false,
            "--native" => o.native = true,
            "--wasm" => o.wasm = true,
            "--both" => {
                o.native = true;
                o.wasm = true;
            }
            "--run" => o.run = true,
            "--no-kdb" => o.no_kdb = true,
            "--name" => o.name = Some(next("--name")?),
            "--driver" => o.driver = next("--driver")?,
            "--project" => o.project = Some(next("--project")?),
            "--kdb" => o.kdb = Some(PathBuf::from(next("--kdb")?)),
            "--fst" => o.fst = Some(PathBuf::from(next("--fst")?)),
            "--cc" => o.cc = next("--cc")?,
            "--node" => o.node = next("--node")?,
            "--extra" => o.extra.push(PathBuf::from(next("--extra")?)),
            "--cycles" => {
                o.cycles = next("--cycles")?
                    .parse()
                    .map_err(|_| "build: --cycles needs a number".to_string())?
            }
            "--entry" => {
                let v = next("--entry")?;
                let (comp, method) = v
                    .rsplit_once("::")
                    .ok_or_else(|| format!("build: --entry wants Comp::method, got `{v}`"))?;
                o.entry = Some((comp.to_string(), method.to_string()));
            }
            s if s.starts_with('-') => {
                return Err(format!("build: unknown option `{s}` (see usage)"));
            }
            s => positional.push(s.to_string()),
        }
        i += 1;
    }
    if positional.len() < 2 {
        return Err(
            "build: wants <model.rs|lib.rs> <out_dir> [options] [-- run-args...]"
                .to_string(),
        );
    }
    o.model = PathBuf::from(&positional[0]);
    o.out_dir = PathBuf::from(&positional[1]);
    for extra in &positional[2..] {
        o.extra.push(PathBuf::from(extra));
    }
    if !o.native && !o.wasm {
        o.native = true;
    }
    Ok(o)
}

fn default_name(model: &Path) -> String {
    let stem = model
        .file_stem()
        .map(|s| s.to_string_lossy().to_string())
        .unwrap_or_else(|| "model".to_string());
    if stem == "lib" || stem == "main" || stem == "mod" {
        if let Some(parent) = model.parent().and_then(|p| p.parent()) {
            if let Some(n) = parent.file_name() {
                return n.to_string_lossy().to_string();
            }
        }
    }
    stem
}

fn write_if_changed(path: &Path, text: &str) -> Result<(), String> {
    if std::fs::read_to_string(path).ok().as_deref() == Some(text) {
        return Ok(());
    }
    if let Some(parent) = path.parent() {
        std::fs::create_dir_all(parent)
            .map_err(|e| format!("mkdir {}: {e}", parent.display()))?;
    }
    std::fs::write(path, text).map_err(|e| format!("write {}: {e}", path.display()))
}

fn run_cmd(mut cmd: Command, what: &str) -> Result<(), String> {
    let status = cmd
        .status()
        .map_err(|e| format!("build: spawn {what}: {e}"))?;
    if status.success() {
        Ok(())
    } else {
        Err(format!(
            "build: {what} failed ({})",
            status.code().map(|c| c.to_string()).unwrap_or_else(|| "signal".into())
        ))
    }
}

fn abs(path: &Path) -> PathBuf {
    if path.is_absolute() {
        path.to_path_buf()
    } else {
        std::env::current_dir()
            .unwrap_or_else(|_| PathBuf::from("."))
            .join(path)
    }
}

/// Generic native driver: construct via a plain method
/// taking `&mut Sim` (plus an optional `Vec<u32>`
/// firmware argument, empty unless `--firmware hex`),
/// elaborate, KDB/FST per env contract, tick `--cycles`.
fn generic_driver_c(entry: &Option<(String, String)>) -> String {
    let (comp, method) = match entry {
        Some((c, m)) => (format!("\"{c}\""), format!("\"{m}\"")),
        None => ("NULL".to_string(), "NULL".to_string()),
    };
    format!(
        r#"/* Generated by `ratchet-frontend build --driver generic`.
 * Entry: {entry_desc}. Env contract: RATCHET_KDB /
 * RATCHET_KDB_PROJECT / RATCHET_KDB_ONLY / RATCHET_FST.
 * Args: [--cycles N] [--firmware hex] [--fst path]
 *       [--kdb path] [--project name] */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "ratchet-host.h"

__attribute__((weak)) uint64_t __cl_tap_pre(uint64_t c, uint64_t e, uint64_t a) {{
  (void)c; (void)e; (void)a; return 0;
}}
__attribute__((weak)) void __cl_tap_post(uint64_t c, uint64_t e, uint64_t s, uint64_t o) {{
  (void)c; (void)e; (void)s; (void)o;
}}
void ratchet_sim_new_into(void *out);
void __cl_host_elaborate(void *sim_addr, uint8_t *out);
void __cl_host_tick(void *sim_addr);
void __cl_host_trace_finish(void *sim_addr, uint8_t *out);

static void wr64(void *p, uint64_t v) {{ memcpy(p, &v, 8); }}
static uint32_t rd32(const void *p) {{ uint32_t v; memcpy(&v, p, 4); return v; }}
static int env_flag(const char *n) {{
  const char *v = getenv(n);
  return v && v[0] && strcmp(v, "0") != 0;
}}
static int is_sim_arg(const char *k) {{
  return strstr(k, "Sim") != NULL;
}}

int main(int argc, char **argv) {{
  const char *entry_comp = {comp};
  const char *entry_method = {method};
  const char *fst_path = getenv("RATCHET_FST");
  const char *kdb_path = getenv("RATCHET_KDB");
  const char *project = getenv("RATCHET_KDB_PROJECT");
  const char *firmware = NULL;
  int kdb_only = env_flag("RATCHET_KDB_ONLY");
  uint64_t cycles = {cycles};
  for (int i = 1; i < argc; i++) {{
    const char *a = argv[i];
    if (strcmp(a, "--cycles") == 0 && i + 1 < argc) cycles = strtoull(argv[++i], NULL, 0);
    else if (strcmp(a, "--firmware") == 0 && i + 1 < argc) firmware = argv[++i];
    else if (strcmp(a, "--fst") == 0 && i + 1 < argc) fst_path = argv[++i];
    else if (strcmp(a, "--kdb") == 0 && i + 1 < argc) kdb_path = argv[++i];
    else if (strcmp(a, "--project") == 0 && i + 1 < argc) project = argv[++i];
    else if (strcmp(a, "--kdb-only") == 0) kdb_only = 1;
    else {{ fprintf(stderr, "unknown argument: %s\n", a); return 2; }}
  }}
  if (!project || !project[0]) project = "design";

  const ClPlainMethod *m = NULL;
  if (entry_comp) {{
    m = cl_find_plain_method(entry_comp, entry_method);
    if (!m) cl_host_fatal("entry %s::%s not in plain-method table",
                          entry_comp, entry_method);
  }} else {{
    /* Auto entry: unique construct(&mut Sim[, Vec<u32>]),
     * preferring a SocCL when several qualify. */
    const ClPlainMethod *found = NULL;
    int n_found = 0;
    for (uint32_t i = 0; i < cl_n_plain_methods; i++) {{
      const ClPlainMethod *c = &cl_plain_methods[i];
      if (strcmp(c->name, "construct") != 0) continue;
      if (c->n_args < 1 || c->n_args > 2) continue;
      if (!is_sim_arg(c->arg_ty_keys[0])) continue;
      if (c->n_args == 2 && strcmp(c->arg_ty_keys[1], "v_u32") != 0) continue;
      if (strcmp(c->comp, "SocCL") == 0) {{ found = c; n_found = 1; break; }}
      found = c;
      n_found++;
    }}
    if (n_found != 1) {{
      fprintf(stderr, "generic driver: %d construct(&mut Sim[, Vec<u32>]) "
                      "candidates; pass --entry Comp::method\n", n_found);
      for (uint32_t i = 0; i < cl_n_plain_methods; i++) {{
        const ClPlainMethod *c = &cl_plain_methods[i];
        if (strcmp(c->name, "construct") == 0 && c->n_args >= 1 &&
            is_sim_arg(c->arg_ty_keys[0]))
          fprintf(stderr, "  %s::%s (%u args)\n", c->comp, c->name, c->n_args);
      }}
      return 2;
    }}
    m = found;
  }}
  if (m->n_args < 1 || !is_sim_arg(m->arg_ty_keys[0]))
    cl_host_fatal("entry %s::%s does not take &mut Sim first; "
                  "generic driver cannot elaborate/tick it",
                  m->comp, m->name);
  if (m->n_args > 2 ||
      (m->n_args == 2 && strcmp(m->arg_ty_keys[1], "v_u32") != 0))
    cl_host_fatal("entry %s::%s: generic driver supports only "
                  "(&mut Sim) or (&mut Sim, Vec<u32>); write a "
                  "--driver <path.c> for other signatures",
                  m->comp, m->name);

  uint32_t *words = NULL;
  uint32_t n = 0, cap = 0;
  if (firmware) {{
    FILE *fp = fopen(firmware, "r");
    if (!fp) {{ perror(firmware); return 2; }}
    char line[256];
    while (fgets(line, sizeof line, fp)) {{
      char *p = line;
      while (*p == ' ' || *p == '\t') p++;
      if (!*p || *p == '\n' || (p[0] == '/' && p[1] == '/')) continue;
      if (n == cap) {{
        cap = cap ? cap * 2 : 128;
        words = realloc(words, cap * sizeof(uint32_t));
        if (!words) return 2;
      }}
      words[n++] = (uint32_t)strtoul(p, NULL, 16);
    }}
    fclose(fp);
    while (n && words[n - 1] == 0) n--;
  }}

  uint8_t *sim = cl_host_alloc(64, 8);
  ratchet_sim_new_into(sim);
  uint8_t *sim_ref = cl_host_alloc(8, 8);
  wr64(sim_ref, (uint64_t)(uintptr_t)sim);
  uint32_t *buf = cl_host_alloc(n ? n * 4 : 4, 4);
  if (n) memcpy(buf, words, n * 4);
  uint8_t *vec = cl_host_alloc(24, 8);
  wr64(vec, n);
  wr64(vec + 8, (uint64_t)(uintptr_t)buf);
  wr64(vec + 16, n);
  void *args[] = {{sim_ref, vec}};
  const ClTypeLayout *ret = cl_find_type_layout(m->ret_key);
  /* CompHandle returns (h_*) may have no type-layout
   * row; the handle is 16 bytes. Unknown ret keys get
   * a generous buffer rather than NULL (the callee
   * writes through the out pointer). */
  uint8_t *out = cl_host_alloc(ret && ret->size ? ret->size : 64, 8);
  int32_t fault = cl_call_plain(m, NULL, args, out);
  if (fault) {{
    fprintf(stderr, "%s::%s fault %d %s\n", m->comp, m->name, fault,
            cl_fault_message(fault));
    return 1;
  }}
  uint8_t *elab = cl_host_alloc(32, 8);
  __cl_host_elaborate(sim, elab);
  if (rd32(elab) != 0) {{
    uint64_t ptr, len;
    memcpy(&ptr, elab + 16, 8);
    memcpy(&len, elab + 24, 8);
    fprintf(stderr, "elaborate error: %.*s\n", (int)len,
            (char *)(uintptr_t)ptr);
    return 1;
  }}
  ClSim *csim = cl_sim_at(sim);
  if (kdb_path) {{
    char err[1024];
    if (cl_sim_write_kdb(csim, project, kdb_path, err, sizeof err) != 0) {{
      fprintf(stderr, "kdb: %s\n", err);
      return 1;
    }}
    printf("kdb: %s (project %s)\n", kdb_path, project);
  }}
  if (kdb_only) return 0;
  int tracing = 0;
  if (fst_path) {{
    char err[1024];
    if (cl_sim_start_trace(csim, fst_path, err, sizeof err) != 0) {{
      fprintf(stderr, "trace: %s\n", err);
      return 1;
    }}
    tracing = 1;
  }}
  for (uint64_t i = 0; i < cycles; i++) __cl_host_tick(sim);
  printf("%s::%s: %llu cycles\n", m->comp, m->name,
         (unsigned long long)cycles);
  if (tracing) {{
    uint8_t *tout = cl_host_alloc(32, 8);
    __cl_host_trace_finish(sim, tout);
    if (rd32(tout) != 0) return 1;
  }}
  return 0;
}}
"#,
        entry_desc = match entry {
            Some((c, m)) => format!("{c}::{m}"),
            None => "auto construct(&mut Sim[, Vec<u32>])".to_string(),
        },
        cycles = 0,
    )
}

/// Generic wasm runner (written next to the .wasm).
fn generic_runner_mjs(name: &str, entry: &Option<(String, String)>, cycles: u64) -> String {
    let (comp, method) = match entry {
        Some((c, m)) => (format!("'{c}'"), format!("'{m}'")),
        None => ("null".to_string(), "null".to_string()),
    };
    format!(
        r#"// Generated by `ratchet-frontend build --driver generic`.
// Ready-to-run wasm runner: node {name}-run.mjs
//   [--cycles N] [--firmware hex] [--fst path]
//   [--kdb path] [--project name]
// Env contract: RATCHET_KDB / RATCHET_KDB_PROJECT /
// RATCHET_KDB_ONLY / RATCHET_FST.
import fs from 'node:fs';
import {{ RatchetHost }} from './host/ratchet-host.mjs';

const wasmPath = new URL('./{name}.wasm', import.meta.url).pathname;
const sidecar = JSON.parse(fs.readFileSync(`${{wasmPath}}.json`, 'utf8'));
const host = new RatchetHost(sidecar);
await host.instantiate(fs.readFileSync(wasmPath));

const opts = {{ cycles: {cycles} }};
const args = process.argv.slice(2);
for (let i = 0; i < args.length; i++) {{
  const a = args[i];
  const next = () => args[++i];
  if (a === '--cycles') opts.cycles = Number(next());
  else if (a === '--firmware') opts.firmware = next();
  else if (a === '--fst') opts.fst = next();
  else if (a === '--kdb') opts.kdb = next();
  else if (a === '--project') opts.project = next();
  else if (a === '--kdb-only') opts.kdbOnly = true;
  else throw new Error(`unknown argument: ${{a}}`);
}}
const kdbPath = opts.kdb ?? process.env.RATCHET_KDB ?? null;
const project = opts.project ?? process.env.RATCHET_KDB_PROJECT ?? 'design';
const kdbOnly = opts.kdbOnly ??
  (!!process.env.RATCHET_KDB_ONLY && process.env.RATCHET_KDB_ONLY !== '0');
const fstPath = opts.fst ?? process.env.RATCHET_FST ?? null;

const rows = sidecar.runtime.plain_methods ?? [];
let row;
const entryComp = {comp};
const entryMethod = {method};
if (entryComp) {{
  row = host.plainMethod(entryComp, entryMethod);
}} else {{
  const cands = rows.filter((m) => m.name === 'construct' &&
    m.args.length >= 1 && m.args.length <= 2 &&
    m.args[0].ty_key.includes('Sim') &&
    (m.args.length === 1 || m.args[1].ty_key === 'v_u32'));
  row = cands.find((m) => m.comp === 'SocCL') ??
    (cands.length === 1 ? cands[0] : null);
  if (!row) {{
    throw new Error('generic runner: ' + cands.length +
      ' construct(&mut Sim[, Vec<u32>]) candidates (' +
      cands.map((m) => m.comp + '::' + m.name).join(', ') +
      '); rebuild with --entry Comp::method');
  }}
}}
if (!row.args.length || !row.args[0].ty_key.includes('Sim') ||
    row.args.length > 2 ||
    (row.args.length === 2 && row.args[1].ty_key !== 'v_u32')) {{
  throw new Error('entry ' + row.comp + '::' + row.name +
    ': generic runner supports only (&mut Sim) or ' +
    '(&mut Sim, Vec<u32>)');
}}
let words = [];
if (opts.firmware) {{
  words = fs.readFileSync(opts.firmware, 'utf8').split('\n')
    .map((s) => s.trim()).filter((s) => s && !s.startsWith('//'))
    .map((s) => parseInt(s, 16) >>> 0);
  while (words.length && words[words.length - 1] === 0) words.pop();
}}
const {{ sim, simRef }} = host.makeSimRef();
const retLayout = host.typeLayout(row.ret_key);
host.callMethod(row.symbol, 0,
  [simRef, host.makeVecU32(words)].slice(0, row.args.length),
  retLayout && retLayout.size ? retLayout.size : 16);
const simObj = host.simAt(sim);
host.elaborateSim(simObj);
if (kdbPath) {{
  const kdb = host.emitKdb(simObj, project);
  fs.writeFileSync(kdbPath, kdb);
  console.log(`kdb: ${{kdbPath}} (${{kdb.length}} bytes, project ${{project}})`);
}}
if (!kdbOnly) {{
  let traceSignals = null;
  if (fstPath) traceSignals = host.startTrace(simObj, fstPath).defs.length;
  for (let i = 0; i < opts.cycles; i++) host.tickSim(simObj, null);
  if (fstPath) host.finishTrace(simObj);
  console.log(`${{row.comp}}::${{row.name}}: ${{opts.cycles}} cycles` +
    (traceSignals !== null ? `, ${{traceSignals}} trace signals` : ''));
}}
"#
    )
}

fn builtin_runner_mjs(name: &str, driver: &str) -> String {
    match driver {
        "picorv32" => format!(
            r#"// Generated by `ratchet-frontend build --driver picorv32`.
// node {name}-run.mjs firmware.hex [dump.fst] [options]
import {{ runPicorv32 }} from './host/picorv32-run.mjs';
const wasmPath = new URL('./{name}.wasm', import.meta.url).pathname;
const opts = {{}};
const args = process.argv.slice(2);
for (let i = 0; i < args.length; i++) {{
  const a = args[i];
  const next = () => args[++i];
  if (a === '--fst') opts.fst = next();
  else if (a === '--kdb') opts.kdb = next();
  else if (a === '--project') opts.project = next();
  else if (a === '--kdb-only') opts.kdbOnly = true;
  else if (a === '--max-cycles') opts.maxCycles = Number(next());
  else if (!a.startsWith('-') && !opts.firmware) opts.firmware = a;
  else if (!a.startsWith('-') && !opts.fst) opts.fst = a;
  else throw new Error(`unknown argument: ${{a}}`);
}}
const r = await runPicorv32(wasmPath, opts);
process.exit(r.result === 'done' || r.result === 'kdb-only' ? 0 : 1);
"#
        ),
        _ => format!(
            r#"// Generated by `ratchet-frontend build --driver nova`.
// node {name}-run.mjs --elf <elf> [options]
import {{ runNova }} from './host/nova-run.mjs';
const wasmPath = new URL('./{name}.wasm', import.meta.url).pathname;
const opts = {{}};
const args = process.argv.slice(2);
for (let i = 0; i < args.length; i++) {{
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
  else throw new Error(`unknown argument: ${{a}}`);
}}
const r = await runNova(wasmPath, opts);
if (r.ok) {{
  const status = r.exitCode === 0 || r.exitCode === 1 ? 'PASS' : 'FAIL';
  console.log(`RESULT ${{opts.elf}}: ${{status}} ` +
    `exit_code=0x${{r.exitCode.toString(16)}} cycles=${{r.cycles}} insts=${{r.insts}}`);
}} else {{
  console.log(`ERROR: ${{r.error}} (cycles=${{r.cycles}} insts=${{r.insts}} pc=0x${{r.pc.toString(16)}})`);
}}
process.exit(r.ok && (r.exitCode === 0 || r.exitCode === 1) ? 0 : 1);
"#
        ),
    }
}

pub fn build(args: &[String]) -> Result<(), String> {
    #[cfg(target_arch = "wasm32")]
    {
        let _ = args;
        return Err(
            "build: needs a native host (spawns cc/node); the wasm-hosted \
             frontend can emit-wasm but cannot compile/link"
                .to_string(),
        );
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        let o = parse(args)?;
        let name = o.name.clone().unwrap_or_else(|| default_name(&o.model));
        let project = o.project.clone().unwrap_or_else(|| name.clone());
        let out = abs(&o.out_dir);
        std::fs::create_dir_all(&out)
            .map_err(|e| format!("mkdir {}: {e}", out.display()))?;
        let host_dir = out.join("host");
        for (file, text) in host_sources::FILES {
            write_if_changed(&host_dir.join(file), text)?;
        }
        let mut paths: Vec<&Path> = vec![o.model.as_path()];
        for e in &o.extra {
            paths.push(e.as_path());
        }
        if !o.tb {
            crate::check::check_paths(&paths)?;
        }

        let exe = out.join(&name);
        let wasm_path = out.join(format!("{name}.wasm"));
        let runner = out.join(format!("{name}-run.mjs"));

        if o.wasm {
            crate::stub::emit_wasm(&paths, &wasm_path, o.tree, o.tb)?;
            // Honest failure on fallbacks: the module
            // would import shim symbols the JS host does
            // not provide for model code.
            let sidecar = wasm_path.with_extension("wasm.json");
            if let Ok(text) = std::fs::read_to_string(&sidecar) {
                if let Ok(v) = serde_json::from_str::<serde_json::Value>(&text) {
                    if let Some(fb) = v.get("fallbacks").and_then(|f| f.as_array()) {
                        if !fb.is_empty() {
                            let names: Vec<String> = fb
                                .iter()
                                .filter_map(|f| {
                                    f.get("name").and_then(|n| n.as_str()).map(|s| s.to_string())
                                })
                                .collect();
                            return Err(format!(
                                "build: wasm emit has {} fallback(s) ({}); \
                                 executable would not run standalone",
                                fb.len(),
                                names.join(", ")
                            ));
                        }
                    }
                }
            }
            let runner_text = match o.driver.as_str() {
                "picorv32" | "nova" => builtin_runner_mjs(&name, &o.driver),
                _ => generic_runner_mjs(&name, &o.entry, o.cycles),
            };
            write_if_changed(&runner, &runner_text)?;
            println!("wasm: {} (+ sidecar, runner {})", wasm_path.display(), runner.display());
        }

        if o.native {
            let native_dir = out.join("native");
            std::fs::create_dir_all(&native_dir)
                .map_err(|e| format!("mkdir {}: {e}", native_dir.display()))?;
            std::env::set_var("RATCHET_FRONTEND_NO_STUB", "1");
            let emit = match (o.tree, o.tb) {
                (false, false) => crate::stub::emit_crate(&paths, &native_dir),
                (true, false) => crate::stub::emit_crate_tree(&paths, &native_dir),
                (false, true) => crate::stub::emit_crate_tb(&paths, &native_dir),
                (true, true) => crate::stub::emit_crate_tree_tb(&paths, &native_dir),
            };
            std::env::remove_var("RATCHET_FRONTEND_NO_STUB");
            emit?;

            let driver_c: PathBuf = match o.driver.as_str() {
                "picorv32" => host_dir.join("picorv32-run.c"),
                "nova" => host_dir.join("nova-run.c"),
                "generic" => {
                    let p = out.join(format!("{name}-driver.c"));
                    // Bake the default cycle count by
                    // patching the generated default.
                    let text = generic_driver_c(&o.entry).replace(
                        "uint64_t cycles = 0;",
                        &format!("uint64_t cycles = {};", o.cycles),
                    );
                    write_if_changed(&p, &text)?;
                    p
                }
                custom => {
                    let p = abs(Path::new(custom));
                    if !p.exists() {
                        return Err(format!(
                            "build: --driver `{custom}` is not picorv32|nova|generic \
                             and no such file"
                        ));
                    }
                    p
                }
            };
            // descriptors.c is pure data; -O0 keeps
            // Nova-scale tables from stalling cc1.
            let desc_o = native_dir.join("descriptors.o");
            run_cmd(
                {
                    let mut c = Command::new(&o.cc);
                    c.arg("-O0")
                        .arg("-I")
                        .arg(&host_dir)
                        .arg("-c")
                        .arg(native_dir.join("descriptors.c"))
                        .arg("-o")
                        .arg(&desc_o);
                    c
                },
                "cc descriptors.c",
            )?;
            run_cmd(
                {
                    let mut c = Command::new(&o.cc);
                    c.arg("-O2")
                        .arg("-I")
                        .arg(&host_dir)
                        .arg(format!("@{}", native_dir.join("objects.rsp").display()))
                        .arg(&desc_o)
                        .arg(host_dir.join("ratchet-host.c"))
                        .arg(host_dir.join("elab.c"))
                        .arg(host_dir.join("fst.c"))
                        .arg(&driver_c)
                        .arg("-lz")
                        .arg("-lm")
                        .arg("-o")
                        .arg(&exe);
                    c
                },
                "cc link",
            )?;
            println!("native: {}", exe.display());
        }

        // KDB + optional run: one execution of the built
        // model (native preferred when both are built).
        let kdb_path = if o.no_kdb {
            None
        } else {
            Some(abs(o.kdb.as_deref().unwrap_or(&out.join("design.kdb"))))
        };
        if let Some(k) = &kdb_path {
            let _ = std::fs::remove_file(k);
            if let Some(parent) = k.parent() {
                std::fs::create_dir_all(parent)
                    .map_err(|e| format!("mkdir {}: {e}", parent.display()))?;
            }
        }
        if o.run || kdb_path.is_some() {
            let mut cmd = if o.native {
                let mut c = Command::new(&exe);
                if o.run {
                    c.args(&o.run_args);
                }
                c
            } else {
                let mut c = Command::new(&o.node);
                c.arg(&runner);
                if o.run {
                    c.args(&o.run_args);
                }
                c
            };
            if let Some(k) = &kdb_path {
                cmd.env("RATCHET_KDB", k)
                    .env("RATCHET_KDB_PROJECT", &project);
                if !o.run {
                    cmd.env("RATCHET_KDB_ONLY", "1");
                }
            }
            if o.run {
                if let Some(f) = &o.fst {
                    cmd.env("RATCHET_FST", abs(f));
                }
            }
            run_cmd(cmd, if o.run { "run" } else { "kdb generation run" })?;
            if let Some(k) = &kdb_path {
                match std::fs::metadata(k) {
                    Ok(md) => println!("kdb: {} ({} bytes, project {})", k.display(), md.len(), project),
                    Err(_) => {
                        return Err(format!(
                            "build: driver did not write {} — custom drivers must \
                             implement the RATCHET_KDB env contract (see \
                             frontend/host/picorv32-run.c), or pass --no-kdb",
                            k.display()
                        ));
                    }
                }
            }
        }
        Ok(())
    }
}
