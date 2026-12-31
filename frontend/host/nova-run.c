/* Nova O3CoreBareMetalTb driver over the C host
 * (batch 13b): native twin of nova-run.mjs. Runs a
 * RISC-V ELF through frontend-emitted native objects
 * linked with descriptors.c + the C host, no rustc.
 *
 * Usage:
 *   RATCHET_FRONTEND_C_HOST=1 ratchet-frontend \
 *     emit-tree-tb nova/src/lib.rs /tmp/nova-native
 *   cc -O2 -I frontend/host /tmp/nova-native/model_*.o \
 *     /tmp/nova-native/descriptors.c \
 *     frontend/host/ratchet-host.c frontend/host/elab.c \
 *     frontend/host/fst.c frontend/host/nova-run.c \
 *     -lz -lm -o /tmp/nova-run
 *   /tmp/nova-run --elf <elf> [--max-cycles N]
 *     [--exit-addr A] [--mem-latency N] [--tlb-latency N]
 *     [--ic-rand] [--ic-rand-seed N] [--fst path] [--regs]
 *     [--kdb path] [--project name]
 *
 * KDB/FST env contract (used by `ratchet-frontend
 * build`): RATCHET_KDB=<path> writes the design
 * database after construction/elaboration (project
 * from RATCHET_KDB_PROJECT, default "nova");
 * RATCHET_KDB_ONLY=1 exits right after writing it
 * (--elf then optional); RATCHET_FST=<path> starts the
 * FST trace. Explicit flags win over env. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "ratchet-host.h"

/* Weak tap stubs: the C host references the tap hooks
 * unconditionally; the frontend only emits them when
 * the model uses Sim::tap. */
__attribute__((weak)) uint64_t __cl_tap_pre(uint64_t ctx, uint64_t entry,
                                            uint64_t args) {
  (void)ctx;
  (void)entry;
  (void)args;
  return 0;
}
__attribute__((weak)) void __cl_tap_post(uint64_t ctx, uint64_t entry,
                                         uint64_t state, uint64_t out) {
  (void)ctx;
  (void)entry;
  (void)state;
  (void)out;
}
static int env_flag(const char *name) {
  const char *v = getenv(name);
  return v && v[0] && strcmp(v, "0") != 0;
}

static uint64_t rd64(const void *p) {
  uint64_t v;
  memcpy(&v, p, 8);
  return v;
}
static void wr64(void *p, uint64_t v) { memcpy(p, &v, 8); }

static double now_ms(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return ts.tv_sec * 1000.0 + ts.tv_nsec / 1e6;
}

static int find_elf_symbol(const uint8_t *data, size_t len,
                           const char *sym_name, uint64_t *out) {
  if (len < 64 || data[0] != 0x7f || data[4] != 2 || data[5] != 1)
    return 0;
  uint16_t (*rd16)(const uint8_t *) = NULL;
  (void)rd16;
#define RD16(o)                                                        \
  ((uint16_t)(data[o] | (data[o + 1] << 8)))
#define RD32(o)                                                        \
  ((uint32_t)data[o] | ((uint32_t)data[o + 1] << 8) |                  \
   ((uint32_t)data[o + 2] << 16) | ((uint32_t)data[o + 3] << 24))
#define RD64(o) rd64(data + (o))
  uint64_t e_shoff = RD64(40);
  uint16_t e_shentsize = RD16(58);
  uint16_t e_shnum = RD16(60);
  if (!e_shoff || e_shentsize < 64) return 0;
  for (uint32_t s = 0; s < e_shnum; s++) {
    uint64_t sh = e_shoff + (uint64_t)s * e_shentsize;
    if (RD32(sh + 4) != 2) continue;
    uint64_t sh_offset = RD64(sh + 24);
    uint64_t sh_size = RD64(sh + 32);
    uint32_t sh_link = RD32(sh + 40);
    uint64_t sh_entsize = RD64(sh + 56);
    if (sh_entsize < 24 || sh_link >= e_shnum) continue;
    uint64_t str_sh = e_shoff + (uint64_t)sh_link * e_shentsize;
    uint64_t str_off = RD64(str_sh + 24);
    uint64_t str_sz = RD64(str_sh + 32);
    uint64_t nsyms = sh_size / sh_entsize;
    for (uint64_t k = 0; k < nsyms; k++) {
      uint64_t sym = sh_offset + k * sh_entsize;
      uint32_t st_name = RD32(sym);
      uint64_t st_value = RD64(sym + 8);
      if (st_name < str_sz) {
        const char *name = (const char *)data + str_off + st_name;
        if (strcmp(name, sym_name) == 0) {
          *out = st_value;
          return 1;
        }
      }
    }
  }
  return 0;
#undef RD16
#undef RD32
#undef RD64
}

static const ClTypeLayout *layout_or_die(const char *key) {
  const ClTypeLayout *lay = cl_find_type_layout(key);
  if (!lay) cl_host_fatal("type layout %s missing", key);
  return lay;
}

static void *call_method(const char *comp, const char *name, void *self,
                         void **args, uint64_t out_size) {
  const ClPlainMethod *m = cl_find_plain_method(comp, name);
  if (!m) cl_host_fatal("plain method %s.%s missing", comp, name);
  void *out = out_size ? cl_host_alloc(out_size, 8) : NULL;
  int32_t fault = cl_call_plain(m, self, args, out);
  if (fault != 0) {
    const char *msg = cl_fault_message(fault);
    cl_host_fatal("%s.%s: %s (fault %d)", comp, name,
                  msg ? msg : "CL fault", fault);
  }
  return out;
}
static char *read_string(const uint8_t *addr) {
  uint64_t ptr = rd64(addr + 8);
  uint64_t len = rd64(addr + 16);
  char *s = malloc(len + 1);
  memcpy(s, (void *)(uintptr_t)ptr, len);
  s[len] = 0;
  return s;
}

int main(int argc, char **argv) {
  const char *elf_path = NULL;
  const char *fst_path = getenv("RATCHET_FST");
  const char *kdb_path = getenv("RATCHET_KDB");
  const char *project = getenv("RATCHET_KDB_PROJECT");
  int kdb_only = env_flag("RATCHET_KDB_ONLY");
  int has_exit_addr = 0, has_max_cycles = 0, has_mem_latency = 0,
      has_tlb_latency = 0, ic_rand = 0, has_ic_seed = 0, regs = 0;
  uint64_t exit_addr = 0, max_cycles = 0, mem_latency = 0,
           tlb_latency = 0, ic_seed = 0;
  for (int i = 1; i < argc; i++) {
    const char *a = argv[i];
    if (strcmp(a, "--elf") == 0) elf_path = argv[++i];
    else if (strcmp(a, "--fst") == 0) fst_path = argv[++i];
    else if (strcmp(a, "--kdb") == 0) kdb_path = argv[++i];
    else if (strcmp(a, "--project") == 0) project = argv[++i];
    else if (strcmp(a, "--kdb-only") == 0) kdb_only = 1;
    else if (strcmp(a, "--exit-addr") == 0) {
      exit_addr = strtoull(argv[++i], NULL, 0);
      has_exit_addr = 1;
    } else if (strcmp(a, "--max-cycles") == 0) {
      max_cycles = strtoull(argv[++i], NULL, 0);
      has_max_cycles = 1;
    } else if (strcmp(a, "--mem-latency") == 0) {
      mem_latency = strtoull(argv[++i], NULL, 0);
      has_mem_latency = 1;
    } else if (strcmp(a, "--tlb-latency") == 0) {
      tlb_latency = strtoull(argv[++i], NULL, 0);
      has_tlb_latency = 1;
    } else if (strcmp(a, "--ic-rand") == 0) ic_rand = 1;
    else if (strcmp(a, "--ic-rand-seed") == 0) {
      ic_seed = strtoull(argv[++i], NULL, 0);
      has_ic_seed = 1;
    } else if (strcmp(a, "--regs") == 0) regs = 1;
    else {
      fprintf(stderr, "unknown argument: %s\n", a);
      return 2;
    }
  }
  if (!project || !project[0]) project = "nova";
  if (!elf_path && !kdb_only) {
    fprintf(stderr, "usage: nova-run --elf <elf> [--fst path] [--regs]\n");
    return 2;
  }
  double t0 = now_ms();
  const ClTypeLayout *cfg_layout = layout_or_die("s_BareMetalConfig");
  uint8_t *cfg = call_method("BareMetalConfig", "default", NULL, NULL,
                             cfg_layout->size);
  uint8_t *elf = NULL;
  long elf_len = 0;
  if (elf_path) {
    FILE *fp = fopen(elf_path, "rb");
    if (!fp) {
      fprintf(stderr, "cannot open %s\n", elf_path);
      return 2;
    }
    fseek(fp, 0, SEEK_END);
    elf_len = ftell(fp);
    fseek(fp, 0, SEEK_SET);
    elf = malloc(elf_len ? elf_len : 1);
    if (elf_len && fread(elf, 1, elf_len, fp) != (size_t)elf_len) return 2;
    fclose(fp);
  }
#define SET_CFG(field, value)                                          \
  wr64(cfg + cl_type_field_offset(cfg_layout, field), (value))
  if (has_exit_addr)
    SET_CFG("exit_addr", exit_addr);
  else if (elf) {
    uint64_t tohost;
    if (find_elf_symbol(elf, elf_len, "tohost", &tohost))
      SET_CFG("exit_addr", tohost);
  }
  if (has_max_cycles) SET_CFG("max_cycles", max_cycles);
  if (has_mem_latency) SET_CFG("mem_latency", mem_latency);
  if (has_tlb_latency) SET_CFG("tlb_latency", tlb_latency);
  if (ic_rand) cfg[cl_type_field_offset(cfg_layout, "ic_rand_en")] = 1;
  if (has_ic_seed) SET_CFG("ic_rand_seed", ic_seed);
#undef SET_CFG

  const ClTypeLayout *tb_layout = layout_or_die("s_O3CoreBareMetalTb");
  void *tb_args[] = {cfg};
  uint8_t *tb = call_method("O3CoreBareMetalTb", "new", NULL, tb_args,
                            tb_layout->size);
  double t_build = now_ms();

  const ClTypeLayout *res_layout = layout_or_die("res_u64_string");
  if (elf) {
  uint8_t *elf_ptr = cl_host_alloc(elf_len, 1);
  memcpy(elf_ptr, elf, elf_len);
  uint8_t *slice = cl_host_alloc(16, 8);
  wr64(slice, (uint64_t)(uintptr_t)elf_ptr);
  wr64(slice + 8, (uint64_t)elf_len);
  void *load_args[] = {slice};
  uint8_t *load_res = call_method("O3CoreBareMetalTb", "load_elf_bytes",
                                  tb, load_args, res_layout->size);
  uint32_t load_tag;
  memcpy(&load_tag, load_res, 4);
  if (load_tag != 0) {
    fprintf(stderr, "failed to load ELF: %s\n",
            read_string(load_res + 8));
    return 1;
  }
  }
  if (kdb_path) {
    uint8_t *sim_addr = tb + cl_type_field_offset(tb_layout, "sim");
    char err[1024];
    if (cl_sim_write_kdb(cl_sim_at(sim_addr), project, kdb_path, err,
                         sizeof(err)) != 0) {
      fprintf(stderr, "kdb: %s\n", err);
      return 1;
    }
    printf("kdb: %s (project %s)\n", kdb_path, project);
  }
  if (kdb_only) return 0;
  if (fst_path) {
    uint8_t *sim_addr = tb + cl_type_field_offset(tb_layout, "sim");
    ClSim *sim = cl_sim_at(sim_addr);
    char err[1024];
    if (cl_sim_start_trace(sim, fst_path, err, sizeof(err)) != 0) {
      fprintf(stderr, "%s\n", err);
      return 1;
    }
  }
  uint8_t *run_res = call_method("O3CoreBareMetalTb", "run_until_halt", tb,
                                 NULL, res_layout->size);
  double t_run = now_ms();
  if (fst_path) {
    const ClTypeLayout *unit_res =
        layout_or_die("res_unit_string");
    call_method("O3CoreBareMetalTb", "trace_finish", tb, NULL,
                unit_res->size);
  }
  uint64_t cycles = rd64(tb + cl_type_field_offset(tb_layout, "cycles"));
  uint8_t *insts_out = call_method("O3CoreBareMetalTb",
                                   "committed_inst_count", tb, NULL, 8);
  uint64_t insts = rd64(insts_out);
  uint8_t *pc_out =
      call_method("O3CoreBareMetalTb", "commit_pc", tb, NULL, 8);
  uint64_t pc = rd64(pc_out);
  uint64_t reg_vals[32] = {0};
  if (regs) {
    for (int r = 1; r < 32; r++) {
      uint8_t *arg = cl_host_alloc(8, 8);
      wr64(arg, (uint64_t)r);
      void *args[] = {arg};
      uint8_t *out =
          call_method("O3CoreBareMetalTb", "read_xreg", tb, args, 8);
      reg_vals[r] = rd64(out);
    }
  }
  uint32_t tag;
  memcpy(&tag, run_res, 4);
  int ok = tag == 0;
  uint64_t exit_code = ok ? rd64(run_res + 8) : 0;
  if (ok) {
    const char *status =
        exit_code == 0 || exit_code == 1 ? "PASS" : "FAIL";
    printf("RESULT %s: %s exit_code=0x%llx cycles=%llu insts=%llu\n",
           elf_path, status, (unsigned long long)exit_code,
           (unsigned long long)cycles, (unsigned long long)insts);
  } else {
    printf("ERROR: %s (cycles=%llu insts=%llu pc=0x%llx)\n",
           read_string(run_res + 8), (unsigned long long)cycles,
           (unsigned long long)insts, (unsigned long long)pc);
  }
  if (regs) {
    printf("pc=0x%llx regs=", (unsigned long long)pc);
    for (int r = 1; r < 32; r++)
      printf("%s0x%llx", r > 1 ? "," : "",
             (unsigned long long)reg_vals[r]);
    printf("\n");
  }
  fprintf(stderr, "timing build=%.1fms run=%.1fms\n", t_build - t0,
          t_run - t_build);
  return ok && (exit_code == 0 || exit_code == 1) ? 0 : 1;
}
