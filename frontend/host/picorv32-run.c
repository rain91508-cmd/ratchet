/* WHAT ratchet-picorv32 demo driver over the C host:
 * native twin of picorv32-run.mjs. Runs the demo SoC
 * (SocCL::construct(sim, Vec<u32> firmware)) through
 * frontend-emitted NO_STUB objects + descriptors.c +
 * the C host, no rustc in the loop.
 *
 * Usage:
 *   RATCHET_FRONTEND_NO_STUB=1 ratchet-frontend \
 *     emit-tb model.rs out
 *   cc -O2 -I frontend/host @out/objects.rsp \
 *     out/descriptors.c frontend/host/ratchet-host.c \
 *     frontend/host/elab.c frontend/host/fst.c \
 *     frontend/host/picorv32-run.c -lz -lm -o picorv32-run
 *   ./picorv32-run firmware.hex [dump.fst]
 *     [--fst path] [--kdb path] [--project name]
 *     [--max-cycles N]
 *
 * KDB/FST env contract (used by `ratchet-frontend
 * build`): RATCHET_KDB=<path> writes the design
 * database after elaboration (project from
 * RATCHET_KDB_PROJECT, default "soc_tb");
 * RATCHET_KDB_ONLY=1 exits right after writing it
 * (firmware argument then optional); RATCHET_FST=<path>
 * starts the FST trace. Explicit flags win over env. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "ratchet-host.h"

/* The C host references the tap hooks unconditionally;
 * the frontend only emits them when the model uses
 * Sim::tap. Weak stubs keep models without taps
 * linkable and never shadow a model's real hooks. */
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

void ratchet_sim_new_into(void *out);
void __cl_host_elaborate(void *sim_addr, uint8_t *out);
void __cl_host_tick(void *sim_addr);
void __cl_host_trace_finish(void *sim_addr, uint8_t *out);

static uint64_t rd64(const void *p) {
  uint64_t v;
  memcpy(&v, p, 8);
  return v;
}
static void wr64(void *p, uint64_t v) { memcpy(p, &v, 8); }
static uint32_t rd32(const void *p) {
  uint32_t v;
  memcpy(&v, p, 4);
  return v;
}

/* CompHandle {entry*, 0}; entry+16 = instance ptr. */
static uint8_t *handle_instance(const uint8_t *h) {
  uint8_t *entry = (uint8_t *)(uintptr_t)rd64(h);
  return (uint8_t *)(uintptr_t)rd64(entry + 16);
}
static uint64_t field_off(const char *ty, const char *f) {
  const ClTypeLayout *l = cl_find_type_layout(ty);
  if (!l) cl_host_fatal("type layout %s missing", ty);
  return cl_type_field_offset(l, f);
}
static int env_flag(const char *name) {
  const char *v = getenv(name);
  return v && v[0] && strcmp(v, "0") != 0;
}

int main(int argc, char **argv) {
  const char *firmware_path = NULL;
  const char *fst_path = getenv("RATCHET_FST");
  const char *kdb_path = getenv("RATCHET_KDB");
  const char *project = getenv("RATCHET_KDB_PROJECT");
  int kdb_only = env_flag("RATCHET_KDB_ONLY");
  uint64_t max_cycles = 200000;
  for (int i = 1; i < argc; i++) {
    const char *a = argv[i];
    if (strcmp(a, "--fst") == 0 && i + 1 < argc) fst_path = argv[++i];
    else if (strcmp(a, "--kdb") == 0 && i + 1 < argc) kdb_path = argv[++i];
    else if (strcmp(a, "--project") == 0 && i + 1 < argc) project = argv[++i];
    else if (strcmp(a, "--kdb-only") == 0) kdb_only = 1;
    else if (strcmp(a, "--max-cycles") == 0 && i + 1 < argc)
      max_cycles = strtoull(argv[++i], NULL, 0);
    else if (a[0] != '-' && !firmware_path) firmware_path = a;
    else if (a[0] != '-' && !fst_path) fst_path = a;
    else {
      fprintf(stderr, "usage: %s firmware.hex [dump.fst] [--fst path] "
                      "[--kdb path] [--project name] [--max-cycles N]\n",
              argv[0]);
      return 2;
    }
  }
  if (!project || !project[0]) project = "soc_tb";
  if (!firmware_path && !kdb_only) {
    fprintf(stderr, "usage: %s firmware.hex [dump.fst]\n", argv[0]);
    return 2;
  }

  uint32_t *words = NULL;
  uint32_t n = 0, cap = 0;
  if (firmware_path) {
    FILE *fp = fopen(firmware_path, "r");
    if (!fp) {
      perror(firmware_path);
      return 2;
    }
    char line[256];
    while (fgets(line, sizeof line, fp)) {
      char *p = line;
      while (*p == ' ' || *p == '\t') p++;
      if (!*p || *p == '\n' || (p[0] == '/' && p[1] == '/')) continue;
      if (n == cap) {
        cap = cap ? cap * 2 : 128;
        words = realloc(words, cap * sizeof(uint32_t));
        if (!words) return 2;
      }
      words[n++] = (uint32_t)strtoul(p, NULL, 16);
    }
    fclose(fp);
    while (n && words[n - 1] == 0) n--;
    printf("firmware: %u words\n", n);
  }

  uint8_t *sim = cl_host_alloc(64, 8);
  ratchet_sim_new_into(sim);

  /* Vec<u32> canonical header {cap, ptr, len}. */
  uint32_t *buf = cl_host_alloc(n ? n * 4 : 4, 4);
  if (n) memcpy(buf, words, n * 4);
  uint8_t *vec = cl_host_alloc(24, 8);
  wr64(vec, n);
  wr64(vec + 8, (uint64_t)(uintptr_t)buf);
  wr64(vec + 16, n);
  uint8_t *sim_ref = cl_host_alloc(8, 8);
  wr64(sim_ref, (uint64_t)(uintptr_t)sim);

  const ClPlainMethod *m = cl_find_plain_method("SocCL", "construct");
  if (!m) cl_host_fatal("SocCL.construct missing (wrong model?)");
  uint8_t *top_handle = cl_host_alloc(16, 8);
  void *args[] = {sim_ref, vec};
  int32_t fault = cl_call_plain(m, NULL, args, top_handle);
  if (fault) {
    fprintf(stderr, "construct fault %d %s\n", fault,
            cl_fault_message(fault));
    return 1;
  }

  uint8_t *elab = cl_host_alloc(32, 8);
  __cl_host_elaborate(sim, elab);
  if (rd32(elab) != 0) {
    uint64_t ptr = rd64(elab + 16), len = rd64(elab + 24);
    fprintf(stderr, "elaborate error: %.*s\n", (int)len,
            (char *)(uintptr_t)ptr);
    return 1;
  }
  ClSim *csim = cl_sim_at(sim);
  if (kdb_path) {
    char err[1024];
    if (cl_sim_write_kdb(csim, project, kdb_path, err, sizeof err) != 0) {
      fprintf(stderr, "kdb: %s\n", err);
      return 1;
    }
    printf("kdb: %s (project %s)\n", kdb_path, project);
  }
  if (kdb_only) return 0;

  uint8_t *soc = handle_instance(top_handle);
  uint8_t *cpu = handle_instance(soc + field_off("s_SocCL", "cpu"));
  uint8_t *tb = handle_instance(soc + field_off("s_SocCL", "tb"));
  uint64_t o_trap = field_off("s_Picorv32CL", "trap");
  uint64_t o_pc = field_off("s_Picorv32CL", "reg_pc");
  uint64_t o_ci = field_off("s_Picorv32CL", "count_instr");
  uint64_t o_cc = field_off("s_Picorv32CL", "count_cycle");
  uint64_t o_done = field_off("s_SocTbCL", "done");
  uint64_t o_resetn = field_off("s_SocTbCL", "resetn");
  uint64_t o_uart = field_off("s_SocTbCL", "uart");
  uint64_t o_ulen = field_off("s_SocTbCL", "uart_len");

  int tracing = 0;
  if (fst_path) {
    char err[1024];
    if (cl_sim_start_trace(csim, fst_path, err, sizeof err) != 0) {
      fprintf(stderr, "trace: %s\n", err);
      return 1;
    }
    tracing = 1;
  }

  uint64_t cycles = 0;
  uint32_t printed = 0;
  int result = 2;
  for (;;) {
    __cl_host_tick(sim);
    cycles++;
    uint32_t ulen = rd32(tb + o_ulen);
    if (ulen > printed) {
      fwrite(tb + o_uart + printed, 1, ulen - printed, stdout);
      fflush(stdout);
      printed = ulen;
    }
    if (tb[o_done]) {
      printf("\nDONE: program signalled completion\n");
      result = 0;
      break;
    }
    if (tb[o_resetn] && cpu[o_trap]) {
      printf("\nCPU TRAP\n");
      result = 1;
      break;
    }
    if (cycles >= max_cycles) {
      printf("\nTIMEOUT\n");
      result = 1;
      break;
    }
  }
  printf("picorv32: %llu cycles, pc=0x%08x count_instr=%llu "
         "count_cycle=%llu\n",
         (unsigned long long)cycles, rd32(cpu + o_pc),
         (unsigned long long)rd64(cpu + o_ci),
         (unsigned long long)rd64(cpu + o_cc));
  if (tracing) {
    uint8_t *out = cl_host_alloc(32, 8);
    __cl_host_trace_finish(sim, out);
    if (rd32(out) != 0) {
      fprintf(stderr, "trace_finish failed\n");
      result = 1;
    }
  }
  return result;
}
