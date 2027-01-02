/* C host driver for frontend-emitted native objects
 * (batch 13b): native twin of ratchet-host.mjs.
 * Implements the fixed host import set over the
 * generated descriptor tables (descriptors.c), with no
 * rustc in the loop. Registration copies constructed
 * instances into arena storage, bind installs raw
 * binding entries (native trampoline addresses),
 * elaborate runs the C elaboration core (elab.c) over
 * descriptor tables + binding entries, tick executes
 * the serial Sim phases over exec/hook/probe/latency
 * trampolines. Trace/FST mirrors the JS host
 * (fst.c). */
#include "ratchet-host.h"

#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "elab.h"
#include "fst.h"

#define SIM_SIZE 64
#define ENTRY_OFFSET 24
#define RAW_BINDING_WORDS 22

void cl_host_fatal(const char *fmt, ...) {
  va_list ap;
  va_start(ap, fmt);
  fprintf(stderr, "ratchet-host: ");
  vfprintf(stderr, fmt, ap);
  fprintf(stderr, "\n");
  va_end(ap);
  abort();
}

static void *xmalloc(size_t n) {
  void *p = malloc(n ? n : 1);
  if (!p) abort();
  return p;
}
static void *xcalloc(size_t n, size_t sz) {
  void *p = calloc(n ? n : 1, sz);
  if (!p) abort();
  return p;
}
static void *xrealloc(void *p, size_t n) {
  p = realloc(p, n ? n : 1);
  if (!p) abort();
  return p;
}
static char *xstrdup(const char *s) {
  size_t n = strlen(s) + 1;
  char *p = xmalloc(n);
  memcpy(p, s, n);
  return p;
}
static uint64_t rd64(const void *p) {
  uint64_t v;
  memcpy(&v, p, 8);
  return v;
}
static void wr64(void *p, uint64_t v) { memcpy(p, &v, 8); }
static int64_t rdi64(const void *p) {
  int64_t v;
  memcpy(&v, p, 8);
  return v;
}

/* ---- allocator ----
 * Zeroing allocator with a live-pointer set so free of
 * dangling/data-literal pointers is a no-op (mirrors
 * the JS host heap-range guard). */
static void **live_set;
static size_t live_cap, live_n;
static size_t live_hash(void *p) {
  uintptr_t x = (uintptr_t)p >> 4;
  x *= 0x9E3779B97F4A7C15ULL;
  return (size_t)(x >> 32);
}
static void live_insert(void *p) {
  if ((live_n + 1) * 2 >= live_cap) {
    size_t ncap = live_cap ? live_cap * 2 : 1024;
    void **ns = xcalloc(ncap, sizeof(void *));
    for (size_t i = 0; i < live_cap; i++) {
      if (!live_set[i]) continue;
      size_t h = live_hash(live_set[i]) & (ncap - 1);
      while (ns[h]) h = (h + 1) & (ncap - 1);
      ns[h] = live_set[i];
    }
    free(live_set);
    live_set = ns;
    live_cap = ncap;
  }
  size_t h = live_hash(p) & (live_cap - 1);
  while (live_set[h]) {
    if (live_set[h] == p) return;
    h = (h + 1) & (live_cap - 1);
  }
  live_set[h] = p;
  live_n++;
}
static int live_remove(void *p) {
  if (!live_cap) return 0;
  size_t h = live_hash(p) & (live_cap - 1);
  while (live_set[h]) {
    if (live_set[h] == p) {
      /* backward-shift deletion */
      live_set[h] = NULL;
      live_n--;
      size_t i = h;
      for (;;) {
        i = (i + 1) & (live_cap - 1);
        if (!live_set[i]) break;
        void *q = live_set[i];
        live_set[i] = NULL;
        size_t hh = live_hash(q) & (live_cap - 1);
        while (live_set[hh]) hh = (hh + 1) & (live_cap - 1);
        live_set[hh] = q;
      }
      return 1;
    }
    h = (h + 1) & (live_cap - 1);
  }
  return 0;
}

void *cl_host_alloc(uint64_t size, uint64_t align) {
  if (align < 1) align = 1;
  if (size == 0) return (void *)(uintptr_t)align;
  void *p = NULL;
  if (align <= 16) {
    p = xmalloc(size);
  } else if (posix_memalign(&p, align, size) != 0) {
    abort();
  }
  memset(p, 0, size);
  live_insert(p);
  return p;
}
void cl_host_free(void *ptr, uint64_t size, uint64_t align) {
  (void)align;
  if (!ptr || size == 0) return;
  if (live_remove(ptr)) free(ptr);
}
void *__cl_alloc(uint64_t size, uint64_t align) {
  return cl_host_alloc(size, align);
}
void __cl_free(void *ptr, uint64_t size, uint64_t align) {
  cl_host_free(ptr, size, align);
}
void *__cl_realloc(void *ptr, uint64_t old_size, uint64_t new_size,
                   uint64_t align) {
  if (new_size == 0) {
    cl_host_free(ptr, old_size, align);
    return (void *)(uintptr_t)(align ? align : 1);
  }
  void *next = cl_host_alloc(new_size, align);
  uint64_t n = old_size < new_size ? old_size : new_size;
  if (ptr && n) memcpy(next, ptr, n);
  cl_host_free(ptr, old_size, align);
  return next;
}

/* ---- table lookups ---- */
const ClCompDesc *cl_find_descriptor(const char *mangled) {
  for (uint32_t i = 0; i < cl_n_descriptors; i++)
    if (strcmp(cl_descriptors[i].mangled, mangled) == 0)
      return &cl_descriptors[i];
  return NULL;
}
const ClPlainMethod *cl_find_plain_method(const char *comp,
                                          const char *name) {
  for (uint32_t i = 0; i < cl_n_plain_methods; i++)
    if (strcmp(cl_plain_methods[i].comp, comp) == 0 &&
        strcmp(cl_plain_methods[i].name, name) == 0)
      return &cl_plain_methods[i];
  return NULL;
}
const ClTypeLayout *cl_find_type_layout(const char *key) {
  uint32_t lo = 0, hi = cl_n_type_layouts;
  while (lo < hi) {
    uint32_t mid = (lo + hi) / 2;
    int cmp = strcmp(key, cl_type_layouts[mid].key);
    if (cmp == 0) return &cl_type_layouts[mid];
    if (cmp < 0)
      hi = mid;
    else
      lo = mid + 1;
  }
  return NULL;
}
uint64_t cl_type_field_offset(const ClTypeLayout *lay, const char *field) {
  for (uint32_t i = 0; i < lay->n_field_offsets; i++)
    if (strcmp(lay->field_offsets[i].name, field) == 0)
      return lay->field_offsets[i].offset;
  cl_host_fatal("type %s has no field %s", lay->key, field);
}
const char *cl_fault_message(int32_t code) {
  uint32_t lo = 0, hi = cl_n_faults;
  while (lo < hi) {
    uint32_t mid = (lo + hi) / 2;
    if (cl_faults[mid].code == code) return cl_faults[mid].message;
    if (code < cl_faults[mid].code)
      hi = mid;
    else
      lo = mid + 1;
  }
  return NULL;
}
static void check_fault(int32_t code, const char *what) {
  if (code != 0) {
    const char *msg = cl_fault_message(code);
    cl_host_fatal("%s: %s (fault %d)", what, msg ? msg : "CL fault", code);
  }
}

/* Plain method call: (self, args..., out?, desc).
 * The self slot is always present; associated
 * functions (self_kind None) receive NULL, matching
 * codegen's associated-call lowering and the JS host. */
int32_t cl_call_plain(const ClPlainMethod *m, void *self, void *const *args,
                      void *out) {
  typedef int32_t (*Fn)(void *, void *, void *, void *, void *, void *,
                        void *, void *);
  void *argv[8] = {0};
  uint32_t n = 0;
  argv[n++] = self;
  for (uint32_t i = 0; i < m->n_args; i++) argv[n++] = args[i];
  const ClTypeLayout *ret = cl_find_type_layout(m->ret_key);
  if (!ret || ret->size > 0) argv[n++] = out;
  argv[n++] = (void *)cl_layout_table;
  if (n > 8) cl_host_fatal("plain method %s.%s arity", m->comp, m->name);
  Fn fn = (Fn)(void *)m->fn;
  return fn(argv[0], argv[1], argv[2], argv[3], argv[4], argv[5], argv[6],
            argv[7]);
}

/* ---- Sim state ---- */
typedef struct {
  const ClCompDesc *desc;
  uint8_t *instance;
  char *name;
  /* latency states by method index, NULL if none */
  uint8_t **latency_states;
} Comp;

typedef struct {
  uint64_t sim;
  int64_t comp;
  const char *method;
  int64_t index;
  int has_index;
} Target;

typedef struct {
  Target target;
  uint8_t *cell;
} External;

typedef struct TraceState TraceState;

struct ClSim {
  uint64_t id;
  Comp *comps;
  uint32_t n_comps, cap_comps;
  External *externals;
  uint32_t n_externals, cap_externals;
  int has_seed;
  uint64_t seed;
  int elaborated;
  ElabNode *schedule;
  uint32_t n_schedule;
  char **node_names;
  /* actions in elab-input order: (comp, action index) */
  struct {
    int comp;
    uint32_t action;
  } *actions;
  uint32_t n_actions;
  uint64_t cycle;
  /* binding snapshot for rebind check */
  struct {
    int comp;
    const char *name;
    int64_t elem;
    int has_elem;
    int has_target;
    Target target;
  } *snapshot;
  uint32_t n_snapshot;
  uint64_t bound_gen_checked;
  TraceState *trace;
  int trace_gate;
  uint64_t (*trace_ranges)[2];
  uint32_t n_trace_ranges;
};

static ClSim **sims;
static uint32_t n_sims, cap_sims;
static uint64_t next_sim_id = 1;
static uint64_t bound_generation;

typedef struct {
  uint8_t *cell;
  Target target;
  const char *desc;
  uint64_t arg_size, ret_size;
  int latency;
  const ClDeclaredSummary *declared;
  const ClContract *contract;
} BindRecord;
static BindRecord *bind_records;
static uint32_t n_bind_records, cap_bind_records;

static BindRecord *find_bind_record(uint8_t *cell) {
  for (uint32_t i = 0; i < n_bind_records; i++)
    if (bind_records[i].cell == cell) return &bind_records[i];
  return NULL;
}

typedef struct {
  char *name;
  int on;
} Layer;
static Layer *layers;
static uint32_t n_layers, cap_layers;
void cl_sim_set_layer(const char *layer, int on) {
  for (uint32_t i = 0; i < n_layers; i++)
    if (strcmp(layers[i].name, layer) == 0) {
      layers[i].on = on;
      return;
    }
  if (n_layers == cap_layers) {
    cap_layers = cap_layers ? cap_layers * 2 : 16;
    layers = xrealloc(layers, cap_layers * sizeof(Layer));
  }
  layers[n_layers].name = xstrdup(layer);
  layers[n_layers].on = on;
  n_layers++;
}
static int layer_enabled(const char *layer) {
  for (uint32_t i = 0; i < n_layers; i++)
    if (strcmp(layers[i].name, layer) == 0) return layers[i].on;
  return 1;
}

static ClSim *sim_by_id(uint64_t id) {
  for (uint32_t i = 0; i < n_sims; i++)
    if (sims[i]->id == id) return sims[i];
  cl_host_fatal("unknown Sim id %llu", (unsigned long long)id);
}
ClSim *cl_sim_at(void *sim_addr) {
  uint64_t id = rd64(sim_addr);
  for (uint32_t i = 0; i < n_sims; i++)
    if (sims[i]->id == id) return sims[i];
  cl_host_fatal("Sim at %p has unknown id %llu", sim_addr,
                (unsigned long long)id);
}
uint64_t cl_sim_cycle(const ClSim *sim) { return sim->cycle; }

void ratchet_sim_new_into(void *out) {
  ClSim *sim = xcalloc(1, sizeof(ClSim));
  sim->id = next_sim_id++;
  sim->trace_gate = 1;
  memset(out, 0, SIM_SIZE);
  wr64(out, sim->id);
  wr64((uint8_t *)out + 8, 0x5241544348455401ULL);
  if (n_sims == cap_sims) {
    cap_sims = cap_sims ? cap_sims * 2 : 16;
    sims = xrealloc(sims, cap_sims * sizeof(ClSim *));
  }
  sims[n_sims++] = sim;
}
void ratchet_caller_unbound_into(void *out) {
  uint8_t *cell = cl_host_alloc(ENTRY_OFFSET + RAW_BINDING_WORDS * 8, 8);
  wr64(cell + ENTRY_OFFSET + 64, (uint64_t)-1);
  wr64(out, (uint64_t)(uintptr_t)cell);
  wr64((uint8_t *)out + 8, 0);
}
void ratchet_sim_set_sched_seed(void *sim_addr, uint64_t seed) {
  ClSim *sim = cl_sim_at(sim_addr);
  if (sim->trace)
    cl_host_fatal("set_sched_seed while tracing; trace_finish() first");
  sim->has_seed = 1;
  sim->seed = seed;
  sim->elaborated = 0;
}

/* canonical String header {cap, ptr, len} */
static char *read_string(const uint8_t *addr, uint64_t *len_out) {
  uint64_t ptr = rd64(addr + 8);
  uint64_t len = rd64(addr + 16);
  char *s = xmalloc(len + 1);
  memcpy(s, (void *)(uintptr_t)ptr, len);
  s[len] = 0;
  if (len_out) *len_out = len;
  return s;
}
static void write_string(uint8_t *addr, const char *str) {
  size_t len = strlen(str);
  uint8_t *ptr = len ? cl_host_alloc(len, 1) : (uint8_t *)(uintptr_t)1;
  if (len) memcpy(ptr, str, len);
  wr64(addr, len);
  wr64(addr + 8, (uint64_t)(uintptr_t)ptr);
  wr64(addr + 16, len);
}

void __cl_host_add_named(void *sim_addr, void *name_addr, void *comp_addr,
                         void *out, const char *mangled_ptr,
                         uint64_t mangled_len) {
  ClSim *sim = cl_sim_at(sim_addr);
  if (sim->elaborated)
    cl_host_fatal("Sim::add_named after elaborate()");
  char *mangled = xmalloc(mangled_len + 1);
  memcpy(mangled, mangled_ptr, mangled_len);
  mangled[mangled_len] = 0;
  const ClCompDesc *desc = cl_find_descriptor(mangled);
  if (!desc)
    cl_host_fatal("__cl_host_add_named: unknown component %s", mangled);
  if (!desc->complete) {
    char missing[256] = "";
    if (!desc->hook_compiled) strcat(missing, "hook trampolines, ");
    if (!desc->trace_covered) strcat(missing, "trace sections, ");
    if (desc->instance_size == 0 && desc->n_fields > 0) strcat(missing, "instance layout, ");
    size_t ml = strlen(missing);
    if (ml >= 2) missing[ml - 2] = 0;
    cl_host_fatal("__cl_host_add_named %s: descriptor incomplete (%s)",
                  mangled, ml ? missing : "see descriptor complete flag");
  }
  char *name = read_string(name_addr, NULL);
  uint8_t *instance =
      cl_host_alloc(desc->instance_size, desc->instance_align ? desc->instance_align : 8);
  memcpy(instance, comp_addr, desc->instance_size);
  uint32_t comp_id = sim->n_comps;
  uint8_t **latency_states =
      xcalloc(desc->n_methods ? desc->n_methods : 1, sizeof(uint8_t *));
  for (uint32_t i = 0; i < desc->n_methods; i++) {
    const ClMethodDesc *m = &desc->methods[i];
    if (!m->latency) continue;
    uint64_t cap =
        strcmp(m->latency_kind, "pipelined") == 0 ? m->latency_cycles + 1 : 1;
    uint8_t *entries = cl_host_alloc(cap * m->entry_stride, 8);
    uint8_t *header = cl_host_alloc(40, 8);
    uint64_t kind_word = strcmp(m->latency_kind, "pipelined") == 0 ? 0 : 1;
    wr64(header, m->latency_cycles | (kind_word << 32));
    wr64(header + 24, cap);
    wr64(header + 32, (uint64_t)(uintptr_t)entries);
    latency_states[i] = header;
  }
  if (sim->n_comps == sim->cap_comps) {
    sim->cap_comps = sim->cap_comps ? sim->cap_comps * 2 : 16;
    sim->comps = xrealloc(sim->comps, sim->cap_comps * sizeof(Comp));
  }
  sim->comps[sim->n_comps].desc = desc;
  sim->comps[sim->n_comps].instance = instance;
  sim->comps[sim->n_comps].name = name;
  sim->comps[sim->n_comps].latency_states = latency_states;
  sim->n_comps++;
  uint8_t *entry = cl_host_alloc(64, 8);
  wr64(entry + 16, (uint64_t)(uintptr_t)instance);
  wr64(entry + 24, sim->id);
  wr64(entry + 32, comp_id);
  wr64(entry + 40, (uint64_t)(desc - cl_descriptors) + 1);
  wr64(out, (uint64_t)(uintptr_t)entry);
  wr64((uint8_t *)out + 8, 0);
  free(mangled);
}

static void host_bind(int latency, uint8_t *caller, uint8_t *handle,
                      const char *comp_ptr, uint64_t comp_len,
                      const char *meth_ptr, uint64_t meth_len,
                      int64_t index, uint64_t arg_size, uint64_t ret_size,
                      const ClDeclaredSummary *declared,
                      const ClContract *contract) {
  char *comp_name = xmalloc(comp_len + 1);
  memcpy(comp_name, comp_ptr, comp_len);
  comp_name[comp_len] = 0;
  char *method = xmalloc(meth_len + 1);
  memcpy(method, meth_ptr, meth_len);
  method[meth_len] = 0;
  const ClCompDesc *desc = cl_find_descriptor(comp_name);
  if (!desc) cl_host_fatal("__cl_host_bind: unknown component %s", comp_name);
  const ClMethodDesc *md = NULL;
  uint32_t method_idx = 0;
  for (uint32_t i = 0; i < desc->n_methods; i++)
    if (strcmp(desc->methods[i].name, method) == 0) {
      md = &desc->methods[i];
      method_idx = i;
    }
  if (!md)
    cl_host_fatal("bind_raw: %s.%s not in descriptor", comp_name, method);
  if (!md->tramp_compiled)
    cl_host_fatal("bind_raw: %s.%s trampolines missing", comp_name, method);
  uint8_t *entry_alloc = (uint8_t *)(uintptr_t)rd64(handle);
  uint64_t instance = rd64(entry_alloc + 16);
  uint64_t sim_id = rd64(entry_alloc + 24);
  uint64_t comp_id = rd64(entry_alloc + 32);
  ClSim *sim = sim_by_id(sim_id);
  uint8_t *cell = (uint8_t *)(uintptr_t)rd64(caller);
  if (!cell) cl_host_fatal("bind_raw: caller cell not constructed");
  uint8_t *entry = cell + ENTRY_OFFSET;
  uint64_t epoch = rd64(entry + 8) + 1;
  uint64_t words[RAW_BINDING_WORDS] = {0};
  words[0] = 1;
  words[1] = epoch;
  words[2] = instance;
  words[3] = (uint64_t)(uintptr_t)(void *)md->call_fn;
  words[4] = (uint64_t)(uintptr_t)(void *)md->rdy_fn;
  words[5] = (uint64_t)(uintptr_t)cl_layout_table;
  words[6] = sim_id;
  words[7] = comp_id;
  words[8] = (uint64_t)index;
  words[9] = arg_size;
  words[10] = ret_size;
  if (latency) {
    uint8_t *state = NULL;
    if (comp_id < sim->n_comps)
      state = sim->comps[comp_id].latency_states[method_idx];
    if (!state)
      cl_host_fatal(
          "bind_latency_raw: %s.%s has no raw latency state (component "
          "not raw-registered)",
          comp_name, method);
    words[17] = (uint64_t)(uintptr_t)state;
  }
  words[20] = (uint64_t)(uintptr_t)desc;
  words[21] = 1; /* RAW_FLAG_FRONTEND_TRAMPOLINE */
  memcpy(entry, words, sizeof(words));
  wr64(caller + 8, epoch);
  bound_generation++;
  BindRecord *rec = find_bind_record(cell);
  if (!rec) {
    if (n_bind_records == cap_bind_records) {
      cap_bind_records = cap_bind_records ? cap_bind_records * 2 : 64;
      bind_records =
          xrealloc(bind_records, cap_bind_records * sizeof(BindRecord));
    }
    rec = &bind_records[n_bind_records++];
    rec->cell = cell;
  }
  rec->target.sim = sim_id;
  rec->target.comp = (int64_t)comp_id;
  rec->target.method = md->name;
  rec->target.index = index;
  rec->target.has_index = index >= 0;
  rec->desc = desc->mangled;
  rec->arg_size = arg_size;
  rec->ret_size = ret_size;
  rec->latency = latency;
  rec->declared = declared;
  rec->contract = contract;
  free(comp_name);
  free(method);
}

void __cl_host_bind(uint8_t *caller, uint8_t *handle, const char *comp_ptr,
                    uint64_t comp_len, const char *meth_ptr,
                    uint64_t meth_len, int64_t index, uint64_t arg_size,
                    uint64_t ret_size, const char *key_ptr,
                    uint64_t key_len) {
  (void)key_ptr;
  (void)key_len;
  host_bind(0, caller, handle, comp_ptr, comp_len, meth_ptr, meth_len,
            index, arg_size, ret_size, NULL, NULL);
}
void __cl_host_bind_latency(uint8_t *caller, uint8_t *handle,
                            const char *comp_ptr, uint64_t comp_len,
                            const char *meth_ptr, uint64_t meth_len,
                            int64_t index, uint64_t arg_size,
                            uint64_t ret_size, const char *key_ptr,
                            uint64_t key_len) {
  (void)key_ptr;
  (void)key_len;
  host_bind(1, caller, handle, comp_ptr, comp_len, meth_ptr, meth_len,
            index, arg_size, ret_size, NULL, NULL);
}
/* Batch 13d: declared/contract bind imports. The
 * info rides the key string slot (encodings in
 * codegen generic_bind_info); parse into leaked
 * host tables the bind record points at. */
static char **parse_name_list(char *list, uint32_t *n_out) {
  *n_out = 0;
  if (!list || !*list) return NULL;
  uint32_t n = 1;
  for (char *p = list; *p; p++)
    if (*p == ',') n++;
  char **names = xcalloc(n, sizeof(char *));
  char *save = NULL;
  for (char *tok = strtok_r(list, ",", &save); tok;
       tok = strtok_r(NULL, ",", &save))
    names[(*n_out)++] = xstrdup(tok);
  return names;
}
static const ClDeclaredSummary *parse_declared(const char *info_ptr,
                                               uint64_t info_len) {
  char *info = xmalloc(info_len + 1);
  memcpy(info, info_ptr, info_len);
  info[info_len] = 0;
  ClDeclaredSummary *d = xcalloc(1, sizeof(ClDeclaredSummary));
  char *save = NULL;
  for (char *part = strtok_r(info, ";", &save); part;
       part = strtok_r(NULL, ";", &save)) {
    char *eq = strchr(part, '=');
    if (!eq) continue;
    *eq = 0;
    char *list = eq + 1;
    if (strcmp(part, "set") == 0)
      d->set_writes = (const char *const *)parse_name_list(
          list, (uint32_t *)&d->n_set_writes);
    else if (strcmp(part, "consume") == 0)
      d->consume_writes = (const char *const *)parse_name_list(
          list, (uint32_t *)&d->n_consume_writes);
    else if (strcmp(part, "payload") == 0)
      d->payload_writes = (const char *const *)parse_name_list(
          list, (uint32_t *)&d->n_payload_writes);
    else if (strcmp(part, "reads") == 0)
      d->reads =
          (const char *const *)parse_name_list(list, (uint32_t *)&d->n_reads);
  }
  free(info);
  return d;
}
static const ClContract *parse_contract(const char *info_ptr,
                                        uint64_t info_len,
                                        const char *meth_ptr,
                                        uint64_t meth_len) {
  char *info = xmalloc(info_len + 1);
  memcpy(info, info_ptr, info_len);
  info[info_len] = 0;
  ClContract *c = xcalloc(1, sizeof(ClContract));
  char *bar1 = strchr(info, '|');
  char *bar2 = bar1 ? strchr(bar1 + 1, '|') : NULL;
  if (!bar1) cl_host_fatal("bind_contract: bad contract encoding %s", info);
  *bar1 = 0;
  if (bar2) *bar2 = 0;
  c->interface_name = xstrdup(info);
  c->method = xstrdup(bar1 + 1);
  if (strlen(c->method) != meth_len ||
      memcmp(c->method, meth_ptr, meth_len) != 0)
    cl_host_fatal(
        "bind: contract caller for %s.%s bound to method `%.*s` "
        "(contract method name must match)",
        c->interface_name, c->method, (int)meth_len, meth_ptr);
  char *bound = bar2 ? bar2 + 1 : (char *)"";
  if (*bound) {
    uint32_t n = 1;
    for (char *p = bound; *p; p++)
      if (*p == ',') n++;
    char **keys = xcalloc(n, sizeof(char *));
    char **vals = xcalloc(n, sizeof(char *));
    char *save = NULL;
    for (char *tok = strtok_r(bound, ",", &save); tok;
         tok = strtok_r(NULL, ",", &save)) {
      char *eq = strchr(tok, '=');
      if (!eq) continue;
      *eq = 0;
      keys[c->n_bound] = xstrdup(tok);
      vals[c->n_bound] = xstrdup(eq + 1);
      c->n_bound++;
    }
    c->bound_keys = (const char *const *)keys;
    c->bound_vals = (const char *const *)vals;
  }
  free(info);
  return c;
}
void __cl_host_bind_declared(uint8_t *caller, uint8_t *handle,
                             const char *comp_ptr, uint64_t comp_len,
                             const char *meth_ptr, uint64_t meth_len,
                             int64_t index, uint64_t arg_size,
                             uint64_t ret_size, const char *info_ptr,
                             uint64_t info_len) {
  host_bind(0, caller, handle, comp_ptr, comp_len, meth_ptr, meth_len,
            index, arg_size, ret_size, parse_declared(info_ptr, info_len),
            NULL);
}
void __cl_host_bind_contract(uint8_t *caller, uint8_t *handle,
                             const char *comp_ptr, uint64_t comp_len,
                             const char *meth_ptr, uint64_t meth_len,
                             int64_t index, uint64_t arg_size,
                             uint64_t ret_size, const char *info_ptr,
                             uint64_t info_len) {
  host_bind(0, caller, handle, comp_ptr, comp_len, meth_ptr, meth_len,
            index, arg_size, ret_size, NULL,
            parse_contract(info_ptr, info_len, meth_ptr, meth_len));
}

void __cl_host_declare_external(void *sim_addr, uint8_t *caller) {
  ClSim *sim = cl_sim_at(sim_addr);
  if (sim->elaborated)
    cl_host_fatal("declare_external after elaborate()");
  uint8_t *cell = (uint8_t *)(uintptr_t)rd64(caller);
  BindRecord *rec = find_bind_record(cell);
  if (!rec)
    cl_host_fatal("declare_external on an unbound Caller; bind first");
  if (rec->target.sim != sim->id)
    cl_host_fatal(
        "declare_external: caller is bound to %lld.%s on a component "
        "registered in a different Sim",
        (long long)rec->target.comp, rec->target.method);
  for (uint32_t i = 0; i < sim->n_externals; i++) {
    External *e = &sim->externals[i];
    if (e->target.comp == rec->target.comp &&
        strcmp(e->target.method, rec->target.method) == 0 &&
        e->target.has_index == rec->target.has_index &&
        (!e->target.has_index || e->target.index == rec->target.index))
      return;
  }
  if (sim->n_externals == sim->cap_externals) {
    sim->cap_externals = sim->cap_externals ? sim->cap_externals * 2 : 16;
    sim->externals =
        xrealloc(sim->externals, sim->cap_externals * sizeof(External));
  }
  sim->externals[sim->n_externals].target = rec->target;
  sim->externals[sim->n_externals].cell = cell;
  sim->n_externals++;
}

/* Caller-field cells of a registered component. */
typedef struct {
  const char *name;
  int64_t elem;
  int has_elem;
  uint8_t *cell;
} CallerCell;
static CallerCell *caller_field_cells(Comp *comp, uint32_t *n_out) {
  CallerCell *out = NULL;
  uint32_t n = 0, cap = 0;
#define PUSH_CELL(nm, el, has, cl)                                     \
  do {                                                                 \
    if (n == cap) {                                                    \
      cap = cap ? cap * 2 : 16;                                        \
      out = xrealloc(out, cap * sizeof(CallerCell));                   \
    }                                                                  \
    out[n].name = (nm);                                                \
    out[n].elem = (el);                                                \
    out[n].has_elem = (has);                                           \
    out[n].cell = (cl);                                                \
    n++;                                                               \
  } while (0)
  for (uint32_t i = 0; i < comp->desc->n_caller_fields; i++) {
    const ClCallerFieldDesc *cf = &comp->desc->caller_fields[i];
    if (cf->offset < 0)
      cl_host_fatal("caller field %s.%s offset unknown",
                    comp->desc->mangled, cf->name);
    if (cf->elems == 0) {
      uint64_t ptr = rd64(comp->instance + cf->offset + 8);
      uint64_t len = rd64(comp->instance + cf->offset + 16);
      for (uint64_t j = 0; j < len; j++)
        PUSH_CELL(cf->name, (int64_t)j, 1,
                  (uint8_t *)(uintptr_t)rd64(
                      (uint8_t *)(uintptr_t)ptr + j * 16));
    } else if (cf->elems == 1) {
      PUSH_CELL(cf->name, 0, 0,
                (uint8_t *)(uintptr_t)rd64(comp->instance + cf->offset));
    } else {
      for (uint64_t j = 0; j < cf->elems; j++)
        PUSH_CELL(cf->name, (int64_t)j, 1,
                  (uint8_t *)(uintptr_t)rd64(comp->instance + cf->offset +
                                             j * 16));
    }
  }
#undef PUSH_CELL
  *n_out = n;
  return out;
}

static int check_bound_callers(ClSim *sim, char *err, size_t err_len) {
  /* known cells */
  uint8_t **known = NULL;
  uint32_t n_known = 0, cap_known = 0;
  for (uint32_t ci = 0; ci < sim->n_comps; ci++) {
    uint32_t n;
    CallerCell *cells = caller_field_cells(&sim->comps[ci], &n);
    for (uint32_t i = 0; i < n; i++) {
      if (n_known == cap_known) {
        cap_known = cap_known ? cap_known * 2 : 64;
        known = xrealloc(known, cap_known * sizeof(uint8_t *));
      }
      known[n_known++] = cells[i].cell;
    }
    free(cells);
  }
  for (uint32_t i = 0; i < sim->n_externals; i++) {
    if (n_known == cap_known) {
      cap_known = cap_known ? cap_known * 2 : 64;
      known = xrealloc(known, cap_known * sizeof(uint8_t *));
    }
    known[n_known++] = sim->externals[i].cell;
  }
  int rc = 0;
  for (uint32_t i = 0; i < n_bind_records; i++) {
    BindRecord *rec = &bind_records[i];
    if (rec->target.sim != sim->id) continue;
    int is_known = 0;
    for (uint32_t j = 0; j < n_known; j++)
      if (known[j] == rec->cell) is_known = 1;
    if (is_known) continue;
    char name[512];
    if (rec->target.comp >= 0 &&
        rec->target.comp < (int64_t)sim->n_comps)
      snprintf(name, sizeof(name), "%s.%s",
               sim->comps[rec->target.comp].desc->name, rec->target.method);
    else
      snprintf(name, sizeof(name), "component#%lld.%s",
               (long long)rec->target.comp, rec->target.method);
    snprintf(
        err, err_len,
        "a bound Caller interface to %s is not a #[caller] field of any "
        "component registered in this Sim and was not declared "
        "external: its owning component was constructed and bound but "
        "never added with sim.add(...), so it would be silently absent "
        "from tick (or the Caller is a plain field, not #[caller])",
        name);
    rc = 1;
    break;
  }
  free(known);
  return rc;
}

/* Build elab input from descriptor tables + bindings,
 * run the elaboration core. Returns 0 or writes err. */
static int elaborate_sim(ClSim *sim, char *err, size_t err_len) {
  if (sim->trace) {
    snprintf(err, err_len,
             "elaborate() while an FST trace is active; trace_finish() "
             "first");
    return 1;
  }
  if (check_bound_callers(sim, err, err_len)) return 1;
  sim->bound_gen_checked = bound_generation;

  ElabComp *comps = xcalloc(sim->n_comps ? sim->n_comps : 1, sizeof(ElabComp));
  ElabAction *actions = NULL;
  uint32_t n_actions = 0, cap_actions = 0;
  ElabMethod *methods = NULL;
  uint32_t n_methods = 0, cap_methods = 0;
  ElabCallerField *caller_fields = NULL;
  uint32_t n_caller_fields = 0, cap_caller_fields = 0;
  /* scratch to free after */
  void **scratch = NULL;
  uint32_t n_scratch = 0, cap_scratch = 0;
#define SCRATCH(p)                                                     \
  do {                                                                 \
    if (n_scratch == cap_scratch) {                                    \
      cap_scratch = cap_scratch ? cap_scratch * 2 : 64;                \
      scratch = xrealloc(scratch, cap_scratch * sizeof(void *));       \
    }                                                                  \
    scratch[n_scratch++] = (p);                                        \
  } while (0)

  for (uint32_t ci = 0; ci < sim->n_comps; ci++) {
    Comp *comp = &sim->comps[ci];
    const ClCompDesc *desc = comp->desc;
    /* fields + synthetic latency fields */
    uint32_t n_lat = 0;
    for (uint32_t i = 0; i < desc->n_methods; i++)
      if (desc->methods[i].latency) n_lat++;
    ElabField *fields =
        xcalloc(desc->n_fields + n_lat ? desc->n_fields + n_lat : 1,
                sizeof(ElabField));
    SCRATCH(fields);
    uint32_t n_fields = 0;
    for (uint32_t fi = 0; fi < desc->n_fields; fi++) {
      const ClFieldDesc *f = &desc->fields[fi];
      ElabField *ef = &fields[n_fields++];
      ef->name = f->name;
      ef->cls = f->cls;
      ef->vis = f->vis;
      int single = strcmp(f->shape, "single") == 0;
      ef->single = single;
      if (single)
        ef->shape_len = 1;
      else if (f->shape_len > 0)
        ef->shape_len = f->shape_len;
      else
        ef->shape_len =
            f->offset >= 0 ? rd64(comp->instance + f->offset + 16) : 0;
      ef->batch = f->batch;
      ef->handle = strncmp(f->ty_key, "h_", 2) == 0;
      if (ef->handle && single && f->offset >= 0) {
        uint64_t entry_alloc = rd64(comp->instance + f->offset);
        if (entry_alloc) {
          ElabEmbedded *emb = xcalloc(1, sizeof(ElabEmbedded));
          SCRATCH(emb);
          emb->kind = 0;
          emb->sim = rd64((uint8_t *)(uintptr_t)entry_alloc + 24);
          emb->comp = (int64_t)rd64((uint8_t *)(uintptr_t)entry_alloc + 32);
          ef->embedded = emb;
          ef->n_embedded = 1;
        }
      }
    }
    for (uint32_t i = 0; i < desc->n_methods; i++) {
      const ClMethodDesc *m = &desc->methods[i];
      if (!m->latency) continue;
      char *field_name = xmalloc(strlen(m->name) + 16);
      sprintf(field_name, "__latency_%s", m->name);
      SCRATCH(field_name);
      int exists = 0;
      for (uint32_t fi = 0; fi < n_fields; fi++)
        if (strcmp(fields[fi].name, field_name) == 0) exists = 1;
      if (exists) continue;
      ElabField *ef = &fields[n_fields++];
      ef->name = field_name;
      ef->cls = "latency";
      ef->vis = NULL;
      ef->shape_len = 1;
      ef->single = 1;
    }
    comps[ci].name = desc->name;
    comps[ci].synth = desc->synth ? desc->synth : "none";
    comps[ci].fields = fields;
    comps[ci].n_fields = n_fields;
    comps[ci].contracts = desc->contracts;
    comps[ci].n_contracts = desc->n_contracts;
    for (uint32_t ai = 0; ai < desc->n_actions; ai++) {
      if (n_actions == cap_actions) {
        cap_actions = cap_actions ? cap_actions * 2 : 64;
        actions = xrealloc(actions, cap_actions * sizeof(ElabAction));
      }
      ElabAction *ea = &actions[n_actions++];
      ea->comp = (int)ci;
      ea->name = desc->actions[ai].name;
      ea->kind = desc->actions[ai].kind;
      ea->summary = desc->actions[ai].summary;
      ea->n_summary = desc->actions[ai].n_summary;
    }
    for (uint32_t mi = 0; mi < desc->n_methods; mi++) {
      if (n_methods == cap_methods) {
        cap_methods = cap_methods ? cap_methods * 2 : 64;
        methods = xrealloc(methods, cap_methods * sizeof(ElabMethod));
      }
      const ClMethodDesc *m = &desc->methods[mi];
      ElabMethod *em = &methods[n_methods++];
      em->comp = (int)ci;
      em->name = m->name;
      em->summary = m->summary;
      em->n_summary = m->n_summary;
      em->guard = m->guard_summary;
      em->n_guard = m->n_guard_summary;
      em->vis = m->vis;
      em->family = m->family;
      em->has_latency = m->latency;
      em->latency_cycles = m->latency_cycles;
      em->latency_kind = m->latency_kind;
    }
    uint32_t n_cells;
    CallerCell *cells = caller_field_cells(comp, &n_cells);
    SCRATCH(cells);
    for (uint32_t i = 0; i < n_cells; i++) {
      if (n_caller_fields == cap_caller_fields) {
        cap_caller_fields = cap_caller_fields ? cap_caller_fields * 2 : 64;
        caller_fields = xrealloc(caller_fields,
                                 cap_caller_fields * sizeof(ElabCallerField));
      }
      ElabCallerField *ecf = &caller_fields[n_caller_fields++];
      memset(ecf, 0, sizeof(*ecf));
      ecf->comp = (int)ci;
      ecf->name = cells[i].name;
      ecf->elem = cells[i].elem;
      ecf->has_elem = cells[i].has_elem;
      BindRecord *rec =
          cells[i].cell ? find_bind_record(cells[i].cell) : NULL;
      if (rec) {
        ecf->has_target = 1;
        ecf->target.sim = rec->target.sim;
        ecf->target.comp = rec->target.comp;
        ecf->target.method = rec->target.method;
        ecf->target.index = rec->target.index;
        ecf->target.has_index = rec->target.has_index;
        ecf->declared = rec->declared;
        ecf->contract = rec->contract;
      }
    }
  }
  ElabTarget *externals =
      xcalloc(sim->n_externals ? sim->n_externals : 1, sizeof(ElabTarget));
  const ClDeclaredSummary **external_declared =
      xcalloc(sim->n_externals ? sim->n_externals : 1, sizeof(void *));
  for (uint32_t i = 0; i < sim->n_externals; i++) {
    externals[i].sim = sim->externals[i].target.sim;
    externals[i].comp = sim->externals[i].target.comp;
    externals[i].method = sim->externals[i].target.method;
    externals[i].index = sim->externals[i].target.index;
    externals[i].has_index = sim->externals[i].target.has_index;
    BindRecord *rec = find_bind_record(sim->externals[i].cell);
    external_declared[i] = rec ? rec->declared : NULL;
  }
  ElabInput input;
  memset(&input, 0, sizeof(input));
  input.sim_id = sim->id;
  input.comps = comps;
  input.n_comps = sim->n_comps;
  input.actions = actions;
  input.n_actions = n_actions;
  input.methods = methods;
  input.n_methods = n_methods;
  input.caller_fields = caller_fields;
  input.n_caller_fields = n_caller_fields;
  input.externals = externals;
  input.n_externals = sim->n_externals;
  input.external_declared = external_declared;
  input.has_seed = sim->has_seed;
  input.seed = sim->seed;
  ElabOutput output;
  memset(&output, 0, sizeof(output));
  int rc = cl_elaborate(&input, &output, err, err_len);
  if (rc == 0) {
    sim->elaborated = 1;
    sim->schedule = output.order;
    sim->n_schedule = output.n_order;
    sim->node_names = output.node_names;
    /* action index map: elab actions are in the same
     * order as built above */
    sim->actions = xcalloc(n_actions ? n_actions : 1, sizeof(*sim->actions));
    sim->n_actions = n_actions;
    uint32_t idx = 0;
    for (uint32_t ci = 0; ci < sim->n_comps; ci++)
      for (uint32_t ai = 0; ai < sim->comps[ci].desc->n_actions; ai++) {
        sim->actions[idx].comp = (int)ci;
        sim->actions[idx].action = ai;
        idx++;
      }
    /* binding snapshot */
    sim->snapshot = NULL;
    sim->n_snapshot = 0;
    uint32_t cap_snapshot = 0;
    for (uint32_t ci = 0; ci < sim->n_comps; ci++) {
      uint32_t n_cells;
      CallerCell *cells = caller_field_cells(&sim->comps[ci], &n_cells);
      for (uint32_t i = 0; i < n_cells; i++) {
        if (sim->n_snapshot == cap_snapshot) {
          cap_snapshot = cap_snapshot ? cap_snapshot * 2 : 64;
          sim->snapshot =
              xrealloc(sim->snapshot, cap_snapshot * sizeof(*sim->snapshot));
        }
        BindRecord *rec =
            cells[i].cell ? find_bind_record(cells[i].cell) : NULL;
        sim->snapshot[sim->n_snapshot].comp = (int)ci;
        sim->snapshot[sim->n_snapshot].name = cells[i].name;
        sim->snapshot[sim->n_snapshot].elem = cells[i].elem;
        sim->snapshot[sim->n_snapshot].has_elem = cells[i].has_elem;
        sim->snapshot[sim->n_snapshot].has_target = rec != NULL;
        if (rec) sim->snapshot[sim->n_snapshot].target = rec->target;
        sim->n_snapshot++;
      }
      free(cells);
    }
  }
  for (uint32_t i = 0; i < n_scratch; i++) free(scratch[i]);
  free(scratch);
  free(comps);
  free(actions);
  free(methods);
  free(caller_fields);
  free(externals);
  free(external_declared);
  return rc;
#undef SCRATCH
}

void __cl_host_elaborate(void *sim_addr, uint8_t *out) {
  ClSim *sim = cl_sim_at(sim_addr);
  memset(out, 0, 32);
  char err[4096];
  if (elaborate_sim(sim, err, sizeof(err)) == 0) {
    uint32_t tag = 0;
    memcpy(out, &tag, 4);
  } else {
    uint32_t tag = 1;
    memcpy(out, &tag, 4);
    write_string(out + 8, err);
  }
}

static void check_bindings_unchanged(ClSim *sim) {
  uint32_t idx = 0;
  for (uint32_t ci = 0; ci < sim->n_comps; ci++) {
    uint32_t n_cells;
    CallerCell *cells = caller_field_cells(&sim->comps[ci], &n_cells);
    for (uint32_t i = 0; i < n_cells; i++) {
      BindRecord *rec =
          cells[i].cell ? find_bind_record(cells[i].cell) : NULL;
      int same;
      if (!rec && !sim->snapshot[idx].has_target)
        same = 1;
      else if (rec && sim->snapshot[idx].has_target) {
        Target *a = &rec->target, *b = &sim->snapshot[idx].target;
        same = a->sim == b->sim && a->comp == b->comp &&
               strcmp(a->method, b->method) == 0 &&
               a->has_index == b->has_index &&
               (!a->has_index || a->index == b->index);
      } else
        same = 0;
      if (!same)
        cl_host_fatal(
            "CL hard error: caller field %s.%s was rebound after "
            "elaborate(); re-elaborate",
            sim->comps[ci].desc->name, cells[i].name);
      idx++;
    }
    free(cells);
  }
  if (bound_generation != sim->bound_gen_checked) {
    char err[4096];
    if (check_bound_callers(sim, err, sizeof(err)))
      cl_host_fatal("CL hard error: elaboration error: %s", err);
    sim->bound_gen_checked = bound_generation;
  }
}

/* trace hooks (defined below) */
static void refresh_trace_gate(ClSim *sim);
static void trace_sample(ClSim *sim, uint64_t cycle);
static void finish_trace(ClSim *sim, char *err, size_t err_len);

static void run_trampoline(ClTrampFn fn, Comp *comp, const char *what) {
  if (!fn) return;
  check_fault(fn(comp->instance, cl_layout_table), what);
}
static void apply_probe_forces(ClSim *sim, int at_end) {
  for (uint32_t ci = 0; ci < sim->n_comps; ci++) {
    Comp *comp = &sim->comps[ci];
    for (uint32_t i = 0; i < comp->desc->n_probes; i++) {
      const ClProbeDesc *pr = &comp->desc->probes[i];
      if (pr->apply_at_end != at_end) continue;
      if (!layer_enabled(pr->layer)) continue;
      run_trampoline(pr->apply_fn, comp, "probe apply");
    }
  }
}
static void sample_probes(ClSim *sim) {
  for (uint32_t ci = 0; ci < sim->n_comps; ci++) {
    Comp *comp = &sim->comps[ci];
    for (uint32_t i = 0; i < comp->desc->n_probes; i++) {
      const ClProbeDesc *pr = &comp->desc->probes[i];
      if (!layer_enabled(pr->layer)) continue;
      run_trampoline(pr->sample_fn, comp, "probe sample");
    }
  }
}

typedef int32_t (*ClosureFn)(uint64_t ctx, uint64_t dummy);
static void refresh_tap_cycles(ClSim *sim);
static void tick_sim(ClSim *sim, int has_closure, uint64_t closure_ctx,
                     uint64_t closure_fn) {
  if (!sim->elaborated) cl_host_fatal("Sim::tick before elaborate()");
  if (has_closure && sim->n_externals == 0)
    cl_host_fatal(
        "CL hard error: testbench closure but no external interface "
        "declared; call declare_external() for each testbench-called "
        "interface");
  check_bindings_unchanged(sim);
  refresh_trace_gate(sim);
  refresh_tap_cycles(sim);
  for (uint32_t ci = 0; ci < sim->n_comps; ci++)
    run_trampoline(sim->comps[ci].desc->auto_commit_fn, &sim->comps[ci],
                   "auto_commit");
  for (uint32_t ci = 0; ci < sim->n_comps; ci++) {
    Comp *comp = &sim->comps[ci];
    for (uint32_t ai = 0; ai < comp->desc->n_actions; ai++)
      if (strcmp(comp->desc->actions[ai].kind, "commit") == 0)
        run_trampoline(comp->desc->actions[ai].exec_fn, comp, "commit");
  }
  for (uint32_t ci = 0; ci < sim->n_comps; ci++)
    run_trampoline(sim->comps[ci].desc->clear_fn, &sim->comps[ci], "clear");
  apply_probe_forces(sim, 0);
  int single_ran = 0;
  uint8_t *dummy = cl_host_alloc(8, 8);
  for (uint32_t i = 0; i < sim->n_schedule; i++) {
    ElabNode node = sim->schedule[i];
    if (node.is_external) {
      if (has_closure && !single_ran) {
        ClosureFn fn = (ClosureFn)(uintptr_t)closure_fn;
        check_fault(fn(closure_ctx, (uint64_t)(uintptr_t)dummy),
                    "testbench closure");
        single_ran = 1;
      }
    } else {
      int ci = sim->actions[node.index].comp;
      uint32_t ai = sim->actions[node.index].action;
      Comp *comp = &sim->comps[ci];
      run_trampoline(comp->desc->actions[ai].exec_fn, comp, "once");
    }
  }
  cl_host_free(dummy, 8, 8);
  apply_probe_forces(sim, 1);
  for (uint32_t ci = 0; ci < sim->n_comps; ci++) {
    Comp *comp = &sim->comps[ci];
    for (uint32_t mi = 0; mi < comp->desc->n_methods; mi++) {
      const ClMethodDesc *m = &comp->desc->methods[mi];
      if (m->latency && m->advance_fn)
        check_fault(m->advance_fn(comp->latency_states[mi],
                                  cl_layout_table),
                    "latency advance");
    }
  }
  sample_probes(sim);
  trace_sample(sim, sim->cycle);
  sim->cycle++;
}

void __cl_host_tick(void *sim_addr) {
  tick_sim(cl_sim_at(sim_addr), 0, 0, 0);
}

/* std::env::var host import: (name_ptr, name_len,
 * out_string) -> 0 Ok (canonical String header written) /
 * 1 NotPresent / 2 NotUnicode (contents dropped, matching
 * the stub and JS hosts). A name containing '=' or NUL
 * panics in std::env::var; here it is a host fatal. */
static int valid_utf8(const uint8_t *s, size_t n) {
  size_t i = 0;
  while (i < n) {
    uint8_t c = s[i];
    if (c < 0x80) {
      i++;
      continue;
    }
    uint32_t cp;
    size_t extra;
    if ((c & 0xE0) == 0xC0) {
      cp = c & 0x1F;
      extra = 1;
      if (cp < 2) return 0; /* overlong */
    } else if ((c & 0xF0) == 0xE0) {
      cp = c & 0x0F;
      extra = 2;
    } else if ((c & 0xF8) == 0xF0) {
      cp = c & 0x07;
      extra = 3;
      if (cp > 4) return 0;
    } else {
      return 0;
    }
    if (i + extra >= n) return 0;
    for (size_t k = 1; k <= extra; k++) {
      uint8_t cc = s[i + k];
      if ((cc & 0xC0) != 0x80) return 0;
      cp = (cp << 6) | (cc & 0x3F);
    }
    if (extra == 2 && cp < 0x800) return 0;
    if (extra == 3 && cp < 0x10000) return 0;
    if (cp > 0x10FFFF || (cp >= 0xD800 && cp <= 0xDFFF)) return 0;
    i += extra + 1;
  }
  return 1;
}
uint64_t __cl_host_env_var(const uint8_t *name_ptr, uint64_t name_len,
                           uint8_t *out) {
  for (uint64_t i = 0; i < name_len; i++) {
    if (name_ptr[i] == '=' || name_ptr[i] == 0)
      cl_host_fatal("std::env::var: key contains '=' or NUL");
  }
  char *name = xmalloc(name_len + 1);
  memcpy(name, name_ptr, name_len);
  name[name_len] = 0;
  const char *value = getenv(name);
  free(name);
  if (!value) return 1;
  if (!valid_utf8((const uint8_t *)value, strlen(value))) return 2;
  write_string(out, value);
  return 0;
}
int32_t ratchet_sim_tick_with_ctx(void *sim_addr, uint64_t ctx,
                                  uint64_t fn) {
  tick_sim(cl_sim_at(sim_addr), 1, ctx, fn);
  return 0;
}
void ratchet_sim_tick_reset(void *sim_addr) {
  ClSim *sim = cl_sim_at(sim_addr);
  if (!sim->elaborated)
    cl_host_fatal("Sim::tick_reset before elaborate()");
  check_bindings_unchanged(sim);
  refresh_trace_gate(sim);
  for (uint32_t ci = 0; ci < sim->n_comps; ci++) {
    Comp *comp = &sim->comps[ci];
    for (uint32_t i = 0; i < comp->desc->n_probes; i++)
      run_trampoline(comp->desc->probes[i].clear_force_fn, comp,
                     "probe clear_force");
    for (uint32_t mi = 0; mi < comp->desc->n_methods; mi++) {
      const ClMethodDesc *m = &comp->desc->methods[mi];
      if (m->latency && m->clear_fn)
        check_fault(m->clear_fn(comp->latency_states[mi], cl_layout_table),
                    "latency clear");
    }
  }
  for (uint32_t ci = 0; ci < sim->n_comps; ci++)
    run_trampoline(sim->comps[ci].desc->reset_fn, &sim->comps[ci], "reset");
  sample_probes(sim);
  trace_sample(sim, sim->cycle);
  sim->cycle++;
}

void __cl_host_trace_finish(void *sim_addr, uint8_t *out) {
  ClSim *sim = cl_sim_at(sim_addr);
  memset(out, 0, 40);
  char err[4096];
  err[0] = 0;
  finish_trace(sim, err, sizeof(err));
  if (!err[0]) {
    uint32_t tag = 0;
    memcpy(out, &tag, 4);
  } else {
    uint32_t tag = 1;
    memcpy(out, &tag, 4);
    write_string(out + 8, err);
  }
}

/* Host trace-range ops: compiled Sim::trace_range /
 * trace_range_clear / trace_ranges_from_spec /
 * trace_range_from_env (seeded TB entry methods). Result
 * outs are canonical ClRes: tag u32 at 0, payload at 8
 * (bool byte, or String header for the error). */
void __cl_host_trace_range(void *sim_addr, uint64_t start, uint64_t stop) {
  ClSim *sim = cl_sim_at(sim_addr);
  uint64_t ranges[2] = {start, stop};
  char err[512];
  err[0] = 0;
  if (cl_sim_trace_set_ranges(sim, ranges, 1, err, sizeof(err)))
    cl_host_fatal("%s", err);
}
void __cl_host_trace_range_clear(void *sim_addr) {
  ClSim *sim = cl_sim_at(sim_addr);
  char err[64];
  cl_sim_trace_set_ranges(sim, NULL, 0, err, sizeof(err));
}
/* Parse "start:stop,..." exactly as ratchet's
 * parse_trace_range_spec; on error writes the message
 * into err and returns nonzero. */
static int parse_trace_spec(const char *spec, uint64_t **ranges_out,
                            uint32_t *n_out, char *err, size_t err_len) {
  uint64_t *ranges = NULL;
  uint32_t n = 0, cap = 0;
  const char *p = spec;
  for (;;) {
    const char *comma = strchr(p, ',');
    size_t part_len = comma ? (size_t)(comma - p) : strlen(p);
    char *part = xmalloc(part_len + 1);
    memcpy(part, p, part_len);
    part[part_len] = 0;
    /* trim */
    char *t = part;
    while (*t == ' ' || *t == '\t' || *t == '\n' || *t == '\r') t++;
    char *end = t + strlen(t);
    while (end > t && (end[-1] == ' ' || end[-1] == '\t' ||
                       end[-1] == '\n' || end[-1] == '\r'))
      *--end = 0;
    if (*t) {
      char *colon = strchr(t, ':');
      if (!colon) {
        snprintf(err, err_len, "trace range \"%s\": expected start:stop", t);
        free(part);
        free(ranges);
        return 1;
      }
      *colon = 0;
      uint64_t bounds[2];
      const char *sides[2] = {t, colon + 1};
      for (int i = 0; i < 2; i++) {
        const char *s = sides[i];
        while (*s == ' ' || *s == '\t') s++;
        char *e = (char *)s + strlen(s);
        while (e > s && (e[-1] == ' ' || e[-1] == '\t')) *--e = 0;
        if (!*s) {
          bounds[i] = i == 0 ? 0 : UINT64_MAX;
        } else {
          char *ep = NULL;
          unsigned long long v = strtoull(s, &ep, 10);
          if (!ep || *ep || s[0] == '-') {
            snprintf(err, err_len,
                     "trace range \"%s:%s\": bad cycle number \"%s\"", t,
                     colon + 1, s);
            free(part);
            free(ranges);
            return 1;
          }
          bounds[i] = v;
        }
      }
      if (bounds[0] >= bounds[1]) {
        snprintf(err, err_len,
                 "trace range \"%s:%s\": start %llu must be < stop %llu "
                 "([start, stop))",
                 t, colon + 1, (unsigned long long)bounds[0],
                 (unsigned long long)bounds[1]);
        free(part);
        free(ranges);
        return 1;
      }
      if (n == cap) {
        cap = cap ? cap * 2 : 4;
        ranges = xrealloc(ranges, cap * 2 * sizeof(uint64_t));
      }
      ranges[2 * n] = bounds[0];
      ranges[2 * n + 1] = bounds[1];
      n++;
    }
    free(part);
    if (!comma) break;
    p = comma + 1;
  }
  *ranges_out = ranges;
  *n_out = n;
  return 0;
}
static void write_res_unit_string(uint8_t *out, const char *err) {
  memset(out, 0, 40);
  if (!err) return;
  uint32_t tag = 1;
  memcpy(out, &tag, 4);
  write_string(out + 8, err);
}
void __cl_host_trace_ranges_from_spec(void *sim_addr, const uint8_t *ptr,
                                      uint64_t len, uint8_t *out) {
  ClSim *sim = cl_sim_at(sim_addr);
  char *spec = xmalloc(len + 1);
  memcpy(spec, ptr, len);
  spec[len] = 0;
  uint64_t *ranges = NULL;
  uint32_t n = 0;
  char err[1024];
  err[0] = 0;
  if (parse_trace_spec(spec, &ranges, &n, err, sizeof(err))) {
    write_res_unit_string(out, err);
  } else {
    char serr[512];
    serr[0] = 0;
    if (cl_sim_trace_set_ranges(sim, ranges, n, serr, sizeof(serr)))
      write_res_unit_string(out, serr);
    else
      write_res_unit_string(out, NULL);
  }
  free(ranges);
  free(spec);
}
void __cl_host_trace_range_from_env(void *sim_addr, uint8_t *out) {
  ClSim *sim = cl_sim_at(sim_addr);
  memset(out, 0, 40);
  const char *spec = getenv("RATCHET_TRACE_RANGE");
  if (!spec) return; /* Ok(false) */
  uint64_t *ranges = NULL;
  uint32_t n = 0;
  char err[1024];
  err[0] = 0;
  char full[1200];
  if (parse_trace_spec(spec, &ranges, &n, err, sizeof(err))) {
    snprintf(full, sizeof(full), "RATCHET_TRACE_RANGE: %s", err);
    write_res_unit_string(out, full);
  } else {
    char serr[512];
    serr[0] = 0;
    if (cl_sim_trace_set_ranges(sim, ranges, n, serr, sizeof(serr))) {
      snprintf(full, sizeof(full), "RATCHET_TRACE_RANGE: %s", serr);
      write_res_unit_string(out, full);
    } else {
      out[8] = 1; /* Ok(true) */
    }
  }
  free(ranges);
}

/* Host monitor taps: Sim::tap / TapReceiver::drain.
 * Receiver blob (64 B): ctx pointer at 0, name String
 * header at 16. Ctx words: {buf, len, cap, arg_size,
 * ret_size, cycle, event_size}; the compiled
 * __cl_tap_pre/__cl_tap_post hooks maintain the queue.
 * Cycle words refresh at each tick. */
extern uint64_t __cl_tap_pre(uint64_t ctx, uint64_t entry, uint64_t args);
extern void __cl_tap_post(uint64_t ctx, uint64_t entry, uint64_t state,
                          uint64_t ret);
typedef struct {
  ClSim *sim;
  uint8_t *ctx;
} TapReg;
static TapReg *tap_regs;
static uint32_t n_tap_regs, cap_tap_regs;
static void refresh_tap_cycles(ClSim *sim) {
  for (uint32_t i = 0; i < n_tap_regs; i++)
    if (tap_regs[i].sim == sim) wr64(tap_regs[i].ctx + 40, sim->cycle);
}
void __cl_host_sim_tap(void *sim_addr, void *caller_addr,
                       const uint8_t *name_ptr, uint64_t name_len,
                       uint8_t *out, uint64_t arg_size, uint64_t ret_size) {
  ClSim *sim = cl_sim_at(sim_addr);
  uint8_t *cell = (uint8_t *)(uintptr_t)rd64(caller_addr);
  if (!cell) cl_host_fatal("Sim::tap on an unbound Caller; bind first");
  uint8_t *entry = cell + ENTRY_OFFSET;
  if (!rd64(entry)) cl_host_fatal("Sim::tap on an unbound Caller; bind first");
  if (rd64(entry + 48) != sim->id)
    cl_host_fatal("Sim::tap: caller bound in a different Sim");
  uint64_t event_size = 8 + ((arg_size + 7) & ~7ULL) +
                        ((ret_size + 7) & ~7ULL);
  uint8_t *ctx = cl_host_alloc(56, 8);
  memset(ctx, 0, 56);
  wr64(ctx + 24, arg_size);
  wr64(ctx + 32, ret_size);
  wr64(ctx + 40, sim->cycle);
  wr64(ctx + 48, event_size);
  if (rd64(entry + 120))
    cl_host_fatal("Sim::tap: caller already has a tap installed");
  wr64(entry + 112, (uint64_t)(uintptr_t)ctx);
  wr64(entry + 120, (uint64_t)(uintptr_t)(void *)__cl_tap_pre);
  wr64(entry + 128, (uint64_t)(uintptr_t)(void *)__cl_tap_post);
  if (n_tap_regs == cap_tap_regs) {
    cap_tap_regs = cap_tap_regs ? cap_tap_regs * 2 : 16;
    tap_regs = xrealloc(tap_regs, cap_tap_regs * sizeof(TapReg));
  }
  tap_regs[n_tap_regs].sim = sim;
  tap_regs[n_tap_regs].ctx = ctx;
  n_tap_regs++;
  memset(out, 0, 64);
  wr64(out, (uint64_t)(uintptr_t)ctx);
  char *name = xmalloc(name_len + 1);
  memcpy(name, name_ptr, name_len);
  name[name_len] = 0;
  write_string(out + 16, name);
  free(name);
}
void __cl_host_tap_drain(void *recv_addr, uint8_t *out,
                         uint64_t event_size, uint64_t arg_size,
                         uint64_t ret_size) {
  (void)arg_size;
  (void)ret_size;
  uint8_t *ctx = (uint8_t *)(uintptr_t)rd64(recv_addr);
  if (!ctx) cl_host_fatal("TapReceiver::drain on an empty receiver");
  uint64_t buf = rd64(ctx);
  uint64_t len = rd64(ctx + 8);
  uint64_t cap = rd64(ctx + 16);
  if (rd64(ctx + 48) != event_size)
    cl_host_fatal("TapReceiver::drain event size mismatch");
  /* Canonical Vec header {cap, ptr, len}; queue buffer
   * ownership transfers to the Vec. */
  wr64(out, cap);
  wr64(out + 8, buf ? buf : 8);
  wr64(out + 16, len);
  wr64(ctx, 0);
  wr64(ctx + 8, 0);
  wr64(ctx + 16, 0);
}
uint64_t __cl_host_tap_len(void *recv_addr) {
  uint8_t *ctx = (uint8_t *)(uintptr_t)rd64(recv_addr);
  return ctx ? rd64(ctx + 8) : 0;
}

/* ---- Rust format! subset (port of formatRust) ---- */
typedef struct {
  char *v;
  size_t n, cap;
} Str;
static void str_push(Str *s, const char *data, size_t n) {
  if (s->n + n + 1 > s->cap) {
    size_t cap = s->cap ? s->cap : 64;
    while (cap < s->n + n + 1) cap *= 2;
    s->v = xrealloc(s->v, cap);
    s->cap = cap;
  }
  memcpy(s->v + s->n, data, n);
  s->n += n;
  s->v[s->n] = 0;
}
static void str_puts(Str *s, const char *t) { str_push(s, t, strlen(t)); }
static void str_putc(Str *s, char ch) { str_push(s, &ch, 1); }
static void str_repeat(Str *s, char ch, size_t n) {
  for (size_t i = 0; i < n; i++) str_putc(s, ch);
}

static void escape_debug(Str *out, const char *s) {
  for (; *s; s++) {
    switch (*s) {
      case '\\': str_puts(out, "\\\\"); break;
      case '"': str_puts(out, "\\\""); break;
      case '\n': str_puts(out, "\\n"); break;
      case '\r': str_puts(out, "\\r"); break;
      case '\t': str_puts(out, "\\t"); break;
      default: str_putc(out, *s);
    }
  }
}

/* Format one argument value; appends to out. */
static void format_value(Str *out, const char *ty_key, const uint8_t *ptr,
                         const char *type, int alternate, int prec,
                         int plus, int *numeric_out) {
  *numeric_out = 0;
  /* integers iN/uN/isize/usize */
  if ((ty_key[0] == 'i' || ty_key[0] == 'u') && ty_key[1]) {
    const char *rest = ty_key + 1;
    int is_size = strcmp(rest, "size") == 0;
    char *end = NULL;
    long bits = is_size ? 64 : strtol(rest, &end, 10);
    if (is_size || (end && *end == 0 && bits > 0)) {
      int signed_ = ty_key[0] == 'i';
      __int128 v;
      if (bits <= 8)
        v = signed_ ? (__int128)(int8_t)ptr[0] : (__int128)ptr[0];
      else if (bits <= 16) {
        uint16_t x;
        memcpy(&x, ptr, 2);
        v = signed_ ? (__int128)(int16_t)x : (__int128)x;
      } else if (bits <= 32) {
        uint32_t x;
        memcpy(&x, ptr, 4);
        v = signed_ ? (__int128)(int32_t)x : (__int128)x;
      } else if (bits <= 64) {
        uint64_t x = rd64(ptr);
        v = signed_ ? (int64_t)x : (__int128)x;
      } else {
        uint64_t lo = rd64(ptr);
        uint64_t hi = rd64(ptr + 8);
        unsigned __int128 uv =
            ((unsigned __int128)hi << 64) | lo;
        v = signed_ ? (__int128)uv : (__int128)uv;
        if (!signed_ && hi >> 63) {
          /* u128 above i128 range: format unsigned */
          char buf[64];
          int pos = 63;
          buf[pos] = 0;
          unsigned __int128 mag = uv;
          int base = strcmp(type, "x") == 0 || strcmp(type, "X") == 0
                         ? 16
                         : strcmp(type, "b") == 0
                               ? 2
                               : strcmp(type, "o") == 0 ? 8 : 10;
          if (mag == 0) buf[--pos] = '0';
          while (mag) {
            int digit = (int)(mag % (unsigned)base);
            buf[--pos] = digit < 10 ? '0' + digit
                                    : (type[0] == 'X' ? 'A' : 'a') + digit - 10;
            mag /= (unsigned)base;
          }
          if (plus) str_putc(out, '+');
          if (alternate && base == 16)
            str_puts(out, type[0] == 'X' ? "0X" : "0x");
          if (alternate && base == 2) str_puts(out, "0b");
          if (alternate && base == 8) str_puts(out, "0o");
          str_puts(out, buf + pos);
          *numeric_out = 1;
          return;
        }
      }
      int negative = v < 0;
      unsigned __int128 mag = negative ? (unsigned __int128)(-v)
                                       : (unsigned __int128)v;
      *numeric_out = 1;
      if (strcmp(type, "e") == 0 || strcmp(type, "E") == 0) {
        char buf[128];
        if (prec >= 0)
          snprintf(buf, sizeof(buf), "%.*e", prec, (double)v);
        else
          snprintf(buf, sizeof(buf), "%e", (double)v);
        /* Rust exponent has no leading zero / plus:
         * normalize e+07 -> e7, e-07 -> e-7. */
        char *epos = strchr(buf, 'e');
        if (epos) {
          int exp = atoi(epos + 1);
          char tail[32];
          snprintf(tail, sizeof(tail), "e%d", exp);
          strcpy(epos, tail);
        }
        if (type[0] == 'E')
          for (char *p = buf; *p; p++)
            if (*p == 'e') *p = 'E';
        if (plus && !negative) str_putc(out, '+');
        str_puts(out, buf);
        return;
      }
      int base = strcmp(type, "x") == 0 || strcmp(type, "X") == 0
                     ? 16
                     : strcmp(type, "b") == 0
                           ? 2
                           : strcmp(type, "o") == 0 ? 8 : 10;
      char buf[160];
      int pos = 159;
      buf[pos] = 0;
      if (mag == 0) buf[--pos] = '0';
      while (mag) {
        int digit = (int)(mag % (unsigned)base);
        buf[--pos] = digit < 10 ? '0' + digit
                                : (type[0] == 'X' ? 'A' : 'a') + digit - 10;
        mag /= (unsigned)base;
      }
      if (negative)
        str_putc(out, '-');
      else if (plus)
        str_putc(out, '+');
      if (alternate && base == 16)
        str_puts(out, type[0] == 'X' ? "0X" : "0x");
      if (alternate && base == 2) str_puts(out, "0b");
      if (alternate && base == 8) str_puts(out, "0o");
      str_puts(out, buf + pos);
      return;
    }
  }
  if (strcmp(ty_key, "bool") == 0) {
    str_puts(out, ptr[0] ? "true" : "false");
    return;
  }
  if (strcmp(ty_key, "char") == 0) {
    uint32_t cp;
    memcpy(&cp, ptr, 4);
    char utf8[8];
    int n = 0;
    if (cp < 0x80) {
      utf8[n++] = (char)cp;
    } else if (cp < 0x800) {
      utf8[n++] = (char)(0xc0 | (cp >> 6));
      utf8[n++] = (char)(0x80 | (cp & 0x3f));
    } else if (cp < 0x10000) {
      utf8[n++] = (char)(0xe0 | (cp >> 12));
      utf8[n++] = (char)(0x80 | ((cp >> 6) & 0x3f));
      utf8[n++] = (char)(0x80 | (cp & 0x3f));
    } else {
      utf8[n++] = (char)(0xf0 | (cp >> 18));
      utf8[n++] = (char)(0x80 | ((cp >> 12) & 0x3f));
      utf8[n++] = (char)(0x80 | ((cp >> 6) & 0x3f));
      utf8[n++] = (char)(0x80 | (cp & 0x3f));
    }
    utf8[n] = 0;
    if (strcmp(type, "?") == 0) {
      str_putc(out, '\'');
      escape_debug(out, utf8);
      str_putc(out, '\'');
    } else {
      str_puts(out, utf8);
    }
    return;
  }
  if (strcmp(ty_key, "f32") == 0 || strcmp(ty_key, "f64") == 0) {
    double v;
    if (ty_key[1] == '3') {
      float f;
      memcpy(&f, ptr, 4);
      v = f;
    } else {
      memcpy(&v, ptr, 8);
    }
    *numeric_out = 1;
    char buf[128];
    if (strcmp(type, "e") == 0 || strcmp(type, "E") == 0) {
      if (prec >= 0)
        snprintf(buf, sizeof(buf), "%.*e", prec, v);
      else
        snprintf(buf, sizeof(buf), "%e", v);
      char *epos = strchr(buf, 'e');
      if (epos) {
        int exp = atoi(epos + 1);
        char tail[32];
        snprintf(tail, sizeof(tail), "e%d", exp);
        strcpy(epos, tail);
      }
      if (type[0] == 'E')
        for (char *p = buf; *p; p++)
          if (*p == 'e') *p = 'E';
    } else if (prec >= 0) {
      snprintf(buf, sizeof(buf), "%.*f", prec, v);
    } else if (v == (double)(int64_t)v && v < 1e16 && v > -1e16) {
      snprintf(buf, sizeof(buf), "%lld.0", (long long)v);
    } else {
      snprintf(buf, sizeof(buf), "%.15g", v);
    }
    if (plus && v >= 0) str_putc(out, '+');
    str_puts(out, buf);
    return;
  }
  if (strcmp(ty_key, "string") == 0) {
    char *str = read_string(ptr, NULL);
    if (strcmp(type, "?") == 0) {
      str_putc(out, '"');
      escape_debug(out, str);
      str_putc(out, '"');
    } else {
      str_puts(out, str);
    }
    free(str);
    return;
  }
  if (strncmp(ty_key, "op_", 3) == 0 && strstr(ty_key, "io__Error")) {
    char *str = read_string(ptr, NULL);
    if (strcmp(type, "?") == 0) {
      str_puts(out, "Custom { kind: Other, error: \"");
      escape_debug(out, str);
      str_puts(out, "\" }");
    } else {
      str_puts(out, str);
    }
    free(str);
    return;
  }
  if (strncmp(ty_key, "bits_", 5) == 0) {
    *numeric_out = 1;
    /* [u64; 8] little-endian words */
    int hex = strcmp(type, "x") == 0 || strcmp(type, "X") == 0;
    if (alternate && hex) str_puts(out, type[0] == 'X' ? "0X" : "0x");
    if (hex) {
      int started = 0;
      for (int w = 7; w >= 0; w--) {
        uint64_t word = rd64(ptr + w * 8);
        if (!started && word == 0 && w > 0) continue;
        char buf[32];
        if (!started)
          snprintf(buf, sizeof(buf), type[0] == 'X' ? "%llX" : "%llx",
                   (unsigned long long)word);
        else
          snprintf(buf, sizeof(buf), type[0] == 'X' ? "%016llX" : "%016llx",
                   (unsigned long long)word);
        str_puts(out, buf);
        started = 1;
      }
      if (!started) str_putc(out, '0');
    } else {
      /* decimal via repeated division of 8 words */
      uint64_t words[8];
      for (int w = 0; w < 8; w++) words[w] = rd64(ptr + w * 8);
      char digits[200];
      int nd = 0;
      int any = 1;
      while (any) {
        any = 0;
        unsigned __int128 rem = 0;
        for (int w = 7; w >= 0; w--) {
          unsigned __int128 cur = (rem << 64) | words[w];
          words[w] = (uint64_t)(cur / 10);
          rem = cur % 10;
          if (words[w]) any = 1;
        }
        digits[nd++] = (char)('0' + (int)rem);
      }
      for (int i = nd - 1; i >= 0; i--) str_putc(out, digits[i]);
    }
    return;
  }
  cl_host_fatal("format!: unsupported arg type %s (spec %s)", ty_key,
                type[0] ? type : "Display");
}

static void format_arg(Str *out, const char *ty_key, const uint8_t *ptr,
                       const char *spec) {
  const char *s = spec;
  char fill = ' ';
  int align = 0;
  if (s[0] && s[1] && (s[1] == '<' || s[1] == '>' || s[1] == '^')) {
    fill = s[0];
    align = s[1];
    s += 2;
  } else if (s[0] == '<' || s[0] == '>' || s[0] == '^') {
    align = s[0];
    s += 1;
  }
  int plus = 0;
  if (*s == '+' || *s == '-') {
    plus = *s == '+';
    s++;
  }
  int alternate = 0;
  if (*s == '#') {
    alternate = 1;
    s++;
  }
  int zero_pad = 0;
  if (s[0] == '0' && s[1] >= '0' && s[1] <= '9') {
    zero_pad = 1;
    s++;
  } else if (strcmp(s, "0") == 0) {
    zero_pad = 1;
    s++;
  }
  long width = 0;
  while (*s >= '0' && *s <= '9') width = width * 10 + (*s++ - '0');
  int prec = -1;
  if (*s == '.') {
    s++;
    prec = 0;
    while (*s >= '0' && *s <= '9') prec = prec * 10 + (*s++ - '0');
  }
  const char *type = s;
  Str text = {0};
  int numeric = 0;
  format_value(&text, ty_key, ptr, type, alternate, prec, plus, &numeric);
  if (!text.v) str_puts(&text, "");
  if ((long)text.n >= width) {
    str_push(out, text.v, text.n);
    free(text.v);
    return;
  }
  size_t pad = (size_t)width - text.n;
  if (zero_pad && numeric && !align) {
    size_t prefix = 0;
    if (text.v[prefix] == '+' || text.v[prefix] == '-') prefix++;
    if (text.v[prefix] == '0' &&
        (text.v[prefix + 1] == 'x' || text.v[prefix + 1] == 'X' ||
         text.v[prefix + 1] == 'b' || text.v[prefix + 1] == 'B' ||
         text.v[prefix + 1] == 'o' || text.v[prefix + 1] == 'O'))
      prefix += 2;
    str_push(out, text.v, prefix);
    str_repeat(out, '0', pad);
    str_push(out, text.v + prefix, text.n - prefix);
  } else {
    int a = align ? align : (numeric ? '>' : '<');
    if (a == '<') {
      str_push(out, text.v, text.n);
      str_repeat(out, fill, pad);
    } else if (a == '>') {
      str_repeat(out, fill, pad);
      str_push(out, text.v, text.n);
    } else {
      size_t left = pad / 2;
      str_repeat(out, fill, left);
      str_push(out, text.v, text.n);
      str_repeat(out, fill, pad - left);
    }
  }
  free(text.v);
}

void cl_host_format(uint32_t shim_index, void *const *args, void *out) {
  const ClFormatShim *shim = &cl_format_shims[shim_index];
  const char *fmt = shim->format;
  Str text = {0};
  uint32_t argi = 0;
  for (size_t i = 0; fmt[i];) {
    char ch = fmt[i];
    if (ch == '{') {
      if (fmt[i + 1] == '{') {
        str_putc(&text, '{');
        i += 2;
        continue;
      }
      const char *close = strchr(fmt + i, '}');
      if (!close) cl_host_fatal("format!: unclosed brace in %s", fmt);
      char spec[128];
      size_t spec_len = (size_t)(close - (fmt + i + 1));
      if (spec_len >= sizeof(spec)) spec_len = sizeof(spec) - 1;
      memcpy(spec, fmt + i + 1, spec_len);
      spec[spec_len] = 0;
      char *colon = strchr(spec, ':');
      const char *fmt_spec = "";
      if (colon) {
        *colon = 0;
        fmt_spec = colon + 1;
      }
      uint32_t idx;
      if (spec[0] == 0)
        idx = argi++;
      else
        idx = (uint32_t)strtoul(spec, NULL, 10);
      if (idx >= shim->n_args)
        cl_host_fatal("format!: arg index %s out of range in %s", spec, fmt);
      format_arg(&text, shim->arg_ty_keys[idx], args[idx], fmt_spec);
      i = (size_t)(close - fmt) + 1;
    } else if (ch == '}') {
      if (fmt[i + 1] == '}') {
        str_putc(&text, '}');
        i += 2;
        continue;
      }
      cl_host_fatal("format!: unmatched } in %s", fmt);
    } else {
      str_putc(&text, ch);
      i++;
    }
  }
  write_string(out, text.v ? text.v : "");
  free(text.v);
}

/* ---- trace ---- */
typedef struct {
  Comp *comp;
  const ClTraceSection *section;
  uint64_t *counts;
} FieldSection;
typedef struct {
  Target target;
  uint8_t **cells;
  uint32_t n_cells;
  const ClMethodDesc *md;
  Comp *target_comp;
  uint8_t *ctx; /* {gate, fired, arg_buf, ret_buf} */
  uint8_t *arg_buf, *ret_buf;
  int fired, captured;
} Iface;
struct TraceState {
  ClFstWriter *writer;
  ClTraceDef *defs;
  uint32_t n_defs;
  FieldSection *field_sections;
  uint32_t n_field_sections;
  Iface *ifaces;
  uint32_t n_ifaces;
  char *error;
  uint64_t samples;
  /* owned strings/arrays to free at finish */
  void **owned;
  uint32_t n_owned, cap_owned;
};
static void trace_own(TraceState *t, void *p) {
  if (t->n_owned == t->cap_owned) {
    t->cap_owned = t->cap_owned ? t->cap_owned * 2 : 64;
    t->owned = xrealloc(t->owned, t->cap_owned * sizeof(void *));
  }
  t->owned[t->n_owned++] = p;
}

/* Native trace capture hooks (same ABI as the compiled
 * wasm hooks, batch 12c): pre(ctx, entry, arg) -> state,
 * post(ctx, entry, state, ret). */
static uint64_t trace_pre(uint64_t ctx, uint64_t entry, uint64_t arg) {
  uint64_t *words = (uint64_t *)(uintptr_t)ctx;
  if (!words[0]) return 0;
  words[1] = 1;
  uint64_t size = rd64((uint8_t *)(uintptr_t)entry + 72);
  if (size) memcpy((void *)(uintptr_t)words[2], (void *)(uintptr_t)arg, size);
  return 0;
}
static void trace_post(uint64_t ctx, uint64_t entry, uint64_t state,
                       uint64_t ret) {
  (void)state;
  uint64_t *words = (uint64_t *)(uintptr_t)ctx;
  if (!words[0]) return;
  uint64_t size = rd64((uint8_t *)(uintptr_t)entry + 80);
  if (size) memcpy((void *)(uintptr_t)words[3], (void *)(uintptr_t)ret, size);
}

static int trace_effective(ClSim *sim, uint64_t cycle) {
  if (!sim->trace_gate) return 0;
  if (!sim->n_trace_ranges) return 1;
  for (uint32_t i = 0; i < sim->n_trace_ranges; i++)
    if (cycle >= sim->trace_ranges[i][0] && cycle < sim->trace_ranges[i][1])
      return 1;
  return 0;
}
static void refresh_trace_gate(ClSim *sim) {
  if (!sim->trace) return;
  int on = !sim->trace->error && trace_effective(sim, sim->cycle);
  for (uint32_t i = 0; i < sim->trace->n_ifaces; i++)
    if (sim->trace->ifaces[i].ctx)
      wr64(sim->trace->ifaces[i].ctx, on ? 1 : 0);
}
void cl_sim_trace_enable(ClSim *sim, int on) {
  sim->trace_gate = on;
  refresh_trace_gate(sim);
}
int32_t cl_sim_trace_set_ranges(ClSim *sim, const uint64_t *ranges,
                                uint32_t n_ranges, char *err,
                                size_t err_len) {
  /* validate + merge (sort by start, insertion sort) */
  uint64_t (*rs)[2] = xcalloc(n_ranges ? n_ranges : 1, sizeof(*rs));
  for (uint32_t i = 0; i < n_ranges; i++) {
    uint64_t a = ranges[2 * i], b = ranges[2 * i + 1];
    if (!(a < b)) {
      snprintf(err, err_len,
               "trace_range: start_cycle %llu must be < stop_cycle %llu "
               "(window is [start, stop); use trace_range_clear() for "
               "unrestricted)",
               (unsigned long long)a, (unsigned long long)b);
      free(rs);
      return 1;
    }
    rs[i][0] = a;
    rs[i][1] = b;
  }
  for (uint32_t i = 1; i < n_ranges; i++) {
    uint64_t a = rs[i][0], b = rs[i][1];
    int j = (int)i - 1;
    while (j >= 0 && rs[j][0] > a) {
      rs[j + 1][0] = rs[j][0];
      rs[j + 1][1] = rs[j][1];
      j--;
    }
    rs[j + 1][0] = a;
    rs[j + 1][1] = b;
  }
  uint32_t n_merged = 0;
  for (uint32_t i = 0; i < n_ranges; i++) {
    if (n_merged && rs[i][0] <= rs[n_merged - 1][1]) {
      if (rs[i][1] > rs[n_merged - 1][1]) rs[n_merged - 1][1] = rs[i][1];
    } else {
      rs[n_merged][0] = rs[i][0];
      rs[n_merged][1] = rs[i][1];
      n_merged++;
    }
  }
  free(sim->trace_ranges);
  sim->trace_ranges = rs;
  sim->n_trace_ranges = n_merged;
  refresh_trace_gate(sim);
  return 0;
}

/* Split a dotted path into segments (owned). */
static char **split_path(TraceState *t, const char *path, uint32_t *n_out) {
  uint32_t n = 1;
  for (const char *p = path; *p; p++)
    if (*p == '.') n++;
  char **segs = xcalloc(n, sizeof(char *));
  trace_own(t, segs);
  char *copy = xstrdup(path);
  trace_own(t, copy);
  uint32_t idx = 0;
  segs[idx++] = copy;
  for (char *p = copy; *p; p++) {
    if (*p == '.') {
      *p = 0;
      segs[idx++] = p + 1;
    }
  }
  *n_out = n;
  return segs;
}

typedef struct {
  ClTraceDef *defs;
  uint32_t n, cap;
} DefVec;
static void def_push(TraceState *t, DefVec *dv, char **path, uint32_t n_path,
                     const ClTraceLeaf *leaf) {
  if (dv->n == dv->cap) {
    dv->cap = dv->cap ? dv->cap * 2 : 1024;
    dv->defs = xrealloc(dv->defs, dv->cap * sizeof(ClTraceDef));
  }
  ClTraceDef *d = &dv->defs[dv->n++];
  d->path = path;
  d->n_path = n_path;
  d->width = leaf ? leaf->width : 1;
  d->kind = leaf ? leaf->kind : 1;
  d->enum_names = leaf && leaf->n_enum_names ? leaf->enum_names : NULL;
  d->n_enum_names = leaf ? leaf->n_enum_names : 0;
  (void)t;
}
/* path = base segments + leaf path segments */
static char **leaf_path(TraceState *t, char **base, uint32_t n_base,
                        const ClTraceLeaf *leaf, uint32_t *n_out) {
  if (!leaf->path || !leaf->path[0]) {
    *n_out = n_base;
    return base;
  }
  uint32_t n_leaf;
  char **leaf_segs = split_path(t, leaf->path, &n_leaf);
  char **path = xcalloc(n_base + n_leaf, sizeof(char *));
  trace_own(t, path);
  memcpy(path, base, n_base * sizeof(char *));
  memcpy(path + n_base, leaf_segs, n_leaf * sizeof(char *));
  *n_out = n_base + n_leaf;
  return path;
}

static void expand_section_defs(TraceState *t, const ClTraceSection *sec,
                                uint64_t *counts, char **comp_path,
                                uint32_t n_comp_path, DefVec *dv,
                                uint32_t dim, uint64_t *indices) {
  if (dim == sec->n_repeats) {
    for (uint32_t li = 0; li < sec->n_leaves; li++) {
      const ClTraceLeaf *leaf = &sec->leaves[li];
      /* substitute {i} in leaf path */
      char *path_str = NULL;
      if (leaf->path) {
        Str s = {0};
        for (const char *p = leaf->path; *p;) {
          if (p[0] == '{' && p[1] >= '0' && p[1] <= '9' && p[2] == '}') {
            char num[32];
            snprintf(num, sizeof(num), "%llu",
                     (unsigned long long)indices[p[1] - '0']);
            str_puts(&s, num);
            p += 3;
          } else {
            str_putc(&s, *p++);
          }
        }
        path_str = s.v ? s.v : xstrdup("");
        trace_own(t, path_str);
      }
      ClTraceLeaf tmp = *leaf;
      tmp.path = path_str;
      uint32_t n_path;
      char **path = leaf_path(t, comp_path, n_comp_path, &tmp, &n_path);
      def_push(t, dv, path, n_path, leaf);
    }
    return;
  }
  for (uint64_t i = 0; i < counts[dim]; i++) {
    indices[dim] = i;
    expand_section_defs(t, sec, counts, comp_path, n_comp_path, dv,
                        dim + 1, indices);
  }
}

int32_t cl_sim_start_trace(ClSim *sim, const char *path, char *err,
                           size_t err_len) {
  if (sim->trace) {
    snprintf(err, err_len,
             "trace_fst: a trace is already active; trace_finish() first");
    return 1;
  }
  if (!sim->elaborated) {
    snprintf(err, err_len,
             "trace_fst before elaborate(); elaborate first so bindings "
             "are known");
    return 1;
  }
  TraceState *t = xcalloc(1, sizeof(TraceState));
  /* component scope paths with duplicate disambiguation */
  char ***comp_paths = xcalloc(sim->n_comps ? sim->n_comps : 1,
                               sizeof(char **));
  uint32_t *comp_path_lens =
      xcalloc(sim->n_comps ? sim->n_comps : 1, sizeof(uint32_t));
  trace_own(t, comp_paths);
  trace_own(t, comp_path_lens);
  for (uint32_t ci = 0; ci < sim->n_comps; ci++) {
    Comp *comp = &sim->comps[ci];
    const char *base = comp->name && comp->name[0] ? comp->name
                                                   : comp->desc->name;
    comp_paths[ci] = split_path(t, base, &comp_path_lens[ci]);
  }
  for (uint32_t ci = 0; ci < sim->n_comps; ci++) {
    uint32_t count = 0, seen = 0;
    for (uint32_t j = 0; j < sim->n_comps; j++) {
      if (comp_path_lens[j] != comp_path_lens[ci]) continue;
      int same = 1;
      for (uint32_t k = 0; k < comp_path_lens[ci]; k++)
        if (strcmp(comp_paths[j][k], comp_paths[ci][k]) != 0) same = 0;
      if (same) {
        count++;
        if (j < ci) seen++;
      }
    }
    if (count > 1) {
      char *last = comp_paths[ci][comp_path_lens[ci] - 1];
      char *renamed = xmalloc(strlen(last) + 16);
      sprintf(renamed, "%s_%u", last, seen);
      trace_own(t, renamed);
      comp_paths[ci][comp_path_lens[ci] - 1] = renamed;
    }
  }
  DefVec dv = {0};
  FieldSection *field_sections = NULL;
  uint32_t n_field_sections = 0, cap_field_sections = 0;
  for (uint32_t ci = 0; ci < sim->n_comps; ci++) {
    Comp *comp = &sim->comps[ci];
    for (uint32_t fi = 0; fi < comp->desc->n_fields; fi++) {
      const char *field_name = comp->desc->fields[fi].name;
      for (uint32_t si = 0; si < comp->desc->n_trace_fields; si++) {
        const ClTraceSection *sec = &comp->desc->trace_fields[si];
        if (strcmp(sec->name, field_name) != 0) continue;
        uint64_t *counts =
            xcalloc(sec->n_repeats ? sec->n_repeats : 1, sizeof(uint64_t));
        trace_own(t, counts);
        for (uint32_t r = 0; r < sec->n_repeats; r++)
          counts[r] = sec->repeats[r].count >= 0
                          ? (uint64_t)sec->repeats[r].count
                          : rd64(comp->instance + sec->base_offset + 16);
        if (n_field_sections == cap_field_sections) {
          cap_field_sections =
              cap_field_sections ? cap_field_sections * 2 : 64;
          field_sections = xrealloc(
              field_sections, cap_field_sections * sizeof(FieldSection));
        }
        field_sections[n_field_sections].comp = comp;
        field_sections[n_field_sections].section = sec;
        field_sections[n_field_sections].counts = counts;
        n_field_sections++;
        uint64_t indices[8] = {0};
        expand_section_defs(t, sec, counts, comp_paths[ci],
                            comp_path_lens[ci], &dv, 0, indices);
      }
    }
  }
  /* interfaces: distinct bound targets, sorted */
  uint8_t **cells = NULL;
  uint32_t n_cells = 0, cap_cells = 0;
#define ADD_CELL(cell)                                                 \
  do {                                                                 \
    uint8_t *cell_ = (cell);                                           \
    if (cell_) {                                                       \
      int seen_ = 0;                                                   \
      for (uint32_t i_ = 0; i_ < n_cells; i_++)                        \
        if (cells[i_] == cell_) seen_ = 1;                             \
      if (!seen_) {                                                    \
        if (n_cells == cap_cells) {                                    \
          cap_cells = cap_cells ? cap_cells * 2 : 64;                  \
          cells = xrealloc(cells, cap_cells * sizeof(uint8_t *));      \
        }                                                              \
        cells[n_cells++] = cell_;                                      \
      }                                                                \
    }                                                                  \
  } while (0)
  for (uint32_t ci = 0; ci < sim->n_comps; ci++) {
    uint32_t n;
    CallerCell *cc = caller_field_cells(&sim->comps[ci], &n);
    for (uint32_t i = 0; i < n; i++) ADD_CELL(cc[i].cell);
    free(cc);
  }
  for (uint32_t i = 0; i < sim->n_externals; i++)
    ADD_CELL(sim->externals[i].cell);
#undef ADD_CELL
  Target *targets = NULL;
  uint32_t n_targets = 0, cap_targets = 0;
  for (uint32_t i = 0; i < n_cells; i++) {
    BindRecord *rec = find_bind_record(cells[i]);
    if (!rec) continue;
    int seen = 0;
    for (uint32_t j = 0; j < n_targets; j++)
      if (targets[j].comp == rec->target.comp &&
          strcmp(targets[j].method, rec->target.method) == 0 &&
          targets[j].has_index == rec->target.has_index &&
          (!targets[j].has_index ||
           targets[j].index == rec->target.index))
        seen = 1;
    if (!seen) {
      if (n_targets == cap_targets) {
        cap_targets = cap_targets ? cap_targets * 2 : 64;
        targets = xrealloc(targets, cap_targets * sizeof(Target));
      }
      targets[n_targets++] = rec->target;
    }
  }
  /* sort by (comp, method, index) */
  for (uint32_t i = 1; i < n_targets; i++) {
    Target key = targets[i];
    int j = (int)i - 1;
    while (j >= 0) {
      Target *a = &targets[j];
      int cmp = a->comp != key.comp
                    ? (a->comp < key.comp ? -1 : 1)
                    : strcmp(a->method, key.method);
      if (cmp == 0) {
        int64_t ai = a->has_index ? a->index : -1;
        int64_t ki = key.has_index ? key.index : -1;
        cmp = ai < ki ? -1 : ai > ki ? 1 : 0;
      }
      if (cmp <= 0) break;
      targets[j + 1] = targets[j];
      j--;
    }
    targets[j + 1] = key;
  }
  Iface *ifaces = xcalloc(n_targets ? n_targets : 1, sizeof(Iface));
  trace_own(t, ifaces);
  for (uint32_t ti = 0; ti < n_targets; ti++) {
    Target *target = &targets[ti];
    Comp *target_comp = &sim->comps[target->comp];
    const ClMethodDesc *md = NULL;
    for (uint32_t i = 0; i < target_comp->desc->n_methods; i++)
      if (strcmp(target_comp->desc->methods[i].name, target->method) == 0)
        md = &target_comp->desc->methods[i];
    Iface *iface = &ifaces[ti];
    iface->target = *target;
    iface->md = md;
    iface->target_comp = target_comp;
    for (uint32_t i = 0; i < n_cells; i++) {
      BindRecord *rec = find_bind_record(cells[i]);
      if (rec && rec->target.comp == target->comp &&
          strcmp(rec->target.method, target->method) == 0 &&
          rec->target.has_index == target->has_index &&
          (!rec->target.has_index ||
           rec->target.index == target->index)) {
        iface->cells =
            xrealloc(iface->cells,
                     (iface->n_cells + 1) * sizeof(uint8_t *));
        iface->cells[iface->n_cells++] = cells[i];
      }
    }
    trace_own(t, iface->cells);
    /* base path */
    uint32_t n_base = comp_path_lens[target->comp] + 1;
    char **base = xcalloc(n_base, sizeof(char *));
    trace_own(t, base);
    memcpy(base, comp_paths[target->comp],
           comp_path_lens[target->comp] * sizeof(char *));
    if (target->has_index) {
      char *seg = xmalloc(strlen(target->method) + 32);
      sprintf(seg, "%s[%lld]", target->method, (long long)target->index);
      trace_own(t, seg);
      base[n_base - 1] = seg;
    } else {
      base[n_base - 1] = (char *)target->method;
    }
    char **rdy_path = xcalloc(n_base + 1, sizeof(char *));
    trace_own(t, rdy_path);
    memcpy(rdy_path, base, n_base * sizeof(char *));
    rdy_path[n_base] = "rdy";
    def_push(t, &dv, rdy_path, n_base + 1, NULL);
    char **call_path = xcalloc(n_base + 1, sizeof(char *));
    trace_own(t, call_path);
    memcpy(call_path, base, n_base * sizeof(char *));
    call_path[n_base] = "call";
    def_push(t, &dv, call_path, n_base + 1, NULL);
    for (uint32_t i = 0; i < md->n_arg_leaves; i++) {
      uint32_t n_path;
      char **p = leaf_path(t, base, n_base, &md->arg_leaves[i], &n_path);
      def_push(t, &dv, p, n_path, &md->arg_leaves[i]);
    }
    for (uint32_t i = 0; i < md->n_ret_leaves; i++) {
      uint32_t n_path;
      char **p = leaf_path(t, base, n_base, &md->ret_leaves[i], &n_path);
      def_push(t, &dv, p, n_path, &md->ret_leaves[i]);
    }
    if (md->latency) {
      char **rv_path = xcalloc(n_base + 1, sizeof(char *));
      trace_own(t, rv_path);
      memcpy(rv_path, base, n_base * sizeof(char *));
      rv_path[n_base] = "resp_valid";
      def_push(t, &dv, rv_path, n_base + 1, NULL);
      for (uint32_t i = 0; i < md->n_resp_leaves; i++) {
        uint32_t n_path;
        char **p = leaf_path(t, base, n_base, &md->resp_leaves[i], &n_path);
        def_push(t, &dv, p, n_path, &md->resp_leaves[i]);
      }
    }
  }
  free(cells);
  free(targets);
  t->defs = dv.defs;
  trace_own(t, dv.defs);
  t->n_defs = dv.n;
  t->field_sections = field_sections;
  trace_own(t, field_sections);
  t->n_field_sections = n_field_sections;
  t->ifaces = ifaces;
  t->n_ifaces = n_targets;
  /* scope component keys */
  const char **scope_keys =
      xcalloc(sim->n_comps ? sim->n_comps : 1, sizeof(char *));
  const char **scope_components =
      xcalloc(sim->n_comps ? sim->n_comps : 1, sizeof(char *));
  for (uint32_t ci = 0; ci < sim->n_comps; ci++) {
    Str key = {0};
    for (uint32_t k = 0; k < comp_path_lens[ci]; k++) {
      if (k) str_putc(&key, 1);
      str_puts(&key, comp_paths[ci][k]);
    }
    scope_keys[ci] = key.v ? key.v : xstrdup("");
    scope_components[ci] = sim->comps[ci].desc->name;
    trace_own(t, (void *)scope_keys[ci]);
  }
  trace_own(t, scope_keys);
  trace_own(t, scope_components);
  t->writer = cl_fst_create(path, t->defs, t->n_defs, sim->cycle,
                            scope_keys, scope_components, sim->n_comps,
                            err, err_len);
  if (!t->writer) {
    for (uint32_t i = 0; i < t->n_owned; i++) free(t->owned[i]);
    free(t->owned);
    free(t);
    return 1;
  }
  /* install hooks */
  for (uint32_t ti = 0; ti < t->n_ifaces; ti++) {
    Iface *iface = &t->ifaces[ti];
    uint8_t *entry0 = iface->cells[0] + ENTRY_OFFSET;
    uint64_t arg_size = rd64(entry0 + 72);
    uint64_t ret_size = rd64(entry0 + 80);
    uint8_t *ctx = cl_host_alloc(32, 8);
    uint8_t *arg_buf = cl_host_alloc(arg_size ? arg_size : 1, 8);
    uint8_t *ret_buf = cl_host_alloc(ret_size ? ret_size : 1, 8);
    wr64(ctx + 16, (uint64_t)(uintptr_t)arg_buf);
    wr64(ctx + 24, (uint64_t)(uintptr_t)ret_buf);
    iface->ctx = ctx;
    iface->arg_buf = arg_size ? arg_buf : NULL;
    iface->ret_buf = ret_size ? ret_buf : NULL;
    iface->fired = 0;
    iface->captured = 0;
    for (uint32_t i = 0; i < iface->n_cells; i++) {
      uint8_t *entry = iface->cells[i] + ENTRY_OFFSET;
      wr64(entry + 88, (uint64_t)(uintptr_t)ctx);
      wr64(entry + 96, (uint64_t)(uintptr_t)(void *)trace_pre);
      wr64(entry + 104, (uint64_t)(uintptr_t)(void *)trace_post);
    }
  }
  sim->trace = t;
  refresh_trace_gate(sim);
  return 0;
}

static void uninstall_trace_hooks(TraceState *t) {
  for (uint32_t ti = 0; ti < t->n_ifaces; ti++) {
    Iface *iface = &t->ifaces[ti];
    if (iface->ctx) wr64(iface->ctx, 0);
    for (uint32_t i = 0; i < iface->n_cells; i++) {
      uint8_t *entry = iface->cells[i] + ENTRY_OFFSET;
      if (rd64(entry + 88) == (uint64_t)(uintptr_t)iface->ctx) {
        wr64(entry + 88, 0);
        wr64(entry + 96, 0);
        wr64(entry + 104, 0);
      }
    }
  }
}

static void sample_section(FieldSection *fs, char **values,
                           uint32_t *value_idx, uint32_t dim,
                           uint64_t *indices, const uint8_t *base,
                           uint64_t present_limit) {
  const ClTraceSection *sec = fs->section;
  if (dim == sec->n_repeats) {
    int present = (sec->n_repeats ? indices[0] : 0) < present_limit;
    for (uint32_t i = 0; i < sec->n_leaves; i++) {
      const ClTraceLeaf *leaf = &sec->leaves[i];
      char *buf = xmalloc(leaf->width + 1);
      if (present)
        cl_leaf_value(leaf, base, buf);
      else
        cl_leaf_x(leaf->width, buf);
      buf[leaf->width] = 0;
      values[(*value_idx)++] = buf;
    }
    return;
  }
  uint64_t stride = sec->repeats[dim].stride;
  for (uint64_t i = 0; i < fs->counts[dim]; i++) {
    indices[dim] = i;
    sample_section(fs, values, value_idx, dim + 1, indices,
                   base + i * stride, present_limit);
  }
}

static void trace_sample(ClSim *sim, uint64_t cycle) {
  TraceState *t = sim->trace;
  if (!t) return;
  if (t->error || !trace_effective(sim, cycle)) {
    for (uint32_t i = 0; i < t->n_ifaces; i++) {
      t->ifaces[i].fired = 0;
      if (t->ifaces[i].ctx) wr64(t->ifaces[i].ctx + 8, 0);
    }
    return;
  }
  char **values = xcalloc(t->n_defs ? t->n_defs : 1, sizeof(char *));
  uint32_t value_idx = 0;
  for (uint32_t i = 0; i < t->n_field_sections; i++) {
    FieldSection *fs = &t->field_sections[i];
    const ClTraceSection *sec = fs->section;
    uint64_t present_limit = UINT64_MAX;
    if (sec->repeat_kind == 2)
      present_limit = rd64(fs->comp->instance + sec->base_offset + 16);
    else if (sec->repeat_kind == 3)
      present_limit = rd64(fs->comp->instance + sec->aux_offset);
    const uint8_t *base;
    if (sec->repeat_kind == 2)
      base = (const uint8_t *)(uintptr_t)rd64(fs->comp->instance +
                                              sec->base_offset + 8);
    else
      base = fs->comp->instance + sec->base_offset;
    uint64_t indices[8] = {0};
    sample_section(fs, values, &value_idx, 0, indices, base,
                   present_limit);
  }
  for (uint32_t ti = 0; ti < t->n_ifaces; ti++) {
    Iface *iface = &t->ifaces[ti];
    const ClMethodDesc *md = iface->md;
    /* rdy */
    char *rdy_leaf = xmalloc(2);
    rdy_leaf[0] = 'x';
    rdy_leaf[1] = 0;
    {
      uint8_t *entry = iface->cells[0] + ENTRY_OFFSET;
      int64_t index = iface->target.has_index ? iface->target.index : -1;
      int32_t code = md->rdy_fn(
          (uint64_t)(uintptr_t)iface->target_comp->instance,
          (uint64_t)index, (uint64_t)(uintptr_t)cl_layout_table,
          (uint64_t)(uintptr_t)entry);
      if (code >= 0) rdy_leaf[0] = code == 1 ? '1' : '0';
    }
    values[value_idx++] = rdy_leaf;
    if (iface->ctx) {
      iface->fired = rd64(iface->ctx + 8) != 0;
      if (iface->fired) iface->captured = 1;
    }
    char *call_leaf = xmalloc(2);
    call_leaf[0] = iface->fired ? '1' : '0';
    call_leaf[1] = 0;
    values[value_idx++] = call_leaf;
    iface->fired = 0;
    if (iface->ctx) wr64(iface->ctx + 8, 0);
    for (uint32_t i = 0; i < md->n_arg_leaves; i++) {
      const ClTraceLeaf *leaf = &md->arg_leaves[i];
      char *buf = xmalloc(leaf->width + 1);
      if (iface->captured && iface->arg_buf)
        cl_leaf_value(leaf, iface->arg_buf, buf);
      else
        cl_leaf_x(leaf->width, buf);
      buf[leaf->width] = 0;
      values[value_idx++] = buf;
    }
    for (uint32_t i = 0; i < md->n_ret_leaves; i++) {
      const ClTraceLeaf *leaf = &md->ret_leaves[i];
      char *buf = xmalloc(leaf->width + 1);
      if (iface->captured && iface->ret_buf)
        cl_leaf_value(leaf, iface->ret_buf, buf);
      else
        cl_leaf_x(leaf->width, buf);
      buf[leaf->width] = 0;
      values[value_idx++] = buf;
    }
    if (md->latency) {
      /* find latency state */
      Comp *tc = iface->target_comp;
      uint8_t *state = NULL;
      for (uint32_t i = 0; i < tc->desc->n_methods; i++)
        if (&tc->desc->methods[i] == md) state = tc->latency_states[i];
      uint64_t len = rd64(state + 16);
      uint64_t head = rd64(state + 8);
      uint64_t entries = rd64(state + 32);
      uint32_t countdown = 1;
      if (len > 0)
        memcpy(&countdown,
               (uint8_t *)(uintptr_t)entries + head * md->entry_stride, 4);
      int valid = len > 0 && countdown == 0;
      char *rv = xmalloc(2);
      rv[0] = valid ? '1' : '0';
      rv[1] = 0;
      values[value_idx++] = rv;
      for (uint32_t i = 0; i < md->n_resp_leaves; i++) {
        const ClTraceLeaf *leaf = &md->resp_leaves[i];
        char *buf = xmalloc(leaf->width + 1);
        if (valid)
          cl_leaf_value(leaf,
                        (uint8_t *)(uintptr_t)entries +
                            head * md->entry_stride + md->payload_off,
                        buf);
        else
          cl_leaf_x(leaf->width, buf);
        buf[leaf->width] = 0;
        values[value_idx++] = buf;
      }
    }
  }
  char err[1024];
  err[0] = 0;
  if (value_idx != t->n_defs) {
    snprintf(err, sizeof(err),
             "trace: sampled %u leaves for %u signals (a frozen vec "
             "field changed length?)",
             value_idx, t->n_defs);
  } else if (cl_fst_sample(t->writer, cycle, values, err, sizeof(err))) {
    /* err set */
  } else {
    t->samples++;
  }
  if (err[0]) {
    t->error = xstrdup(err);
    refresh_trace_gate(sim);
  }
  for (uint32_t i = 0; i < value_idx; i++) free(values[i]);
  free(values);
}

static void finish_trace(ClSim *sim, char *err, size_t err_len) {
  TraceState *t = sim->trace;
  if (!t) return;
  sim->trace = NULL;
  uninstall_trace_hooks(t);
  cl_fst_finish(t->writer);
  if (t->error) snprintf(err, err_len, "%s", t->error);
  for (uint32_t i = 0; i < t->n_owned; i++) free(t->owned[i]);
  free(t->owned);
  free(t->error);
  free(t);
}

/* ---- KDB design database (native twin of kdb.mjs) ----
 * Emits the WHAT KDB container (CWDK + u32 LE size +
 * raw-block zstd frame of the proto3 KnowledgeBase
 * payload, docs/KDB.md) from an elaborated Sim: the
 * instance hierarchy, bindings, and frozen vec lengths
 * are runtime state, so generation is host-side at
 * elaborate time, joining descriptor tables (fields,
 * trace sections, summaries) with registration state —
 * the same join Sim::design_snapshot performs, and the
 * same encoding/driver rules as crates/ratchet-kdb and
 * frontend/host/kdb.mjs. Keep the three in sync. */

#include <time.h>

typedef struct KArenaBlock {
  struct KArenaBlock *next;
  size_t used, cap;
  uint8_t data[];
} KArenaBlock;
typedef struct {
  KArenaBlock *head;
} KArena;
static void *kalloc(KArena *a, size_t n) {
  n = (n + 7) & ~(size_t)7;
  if (!a->head || a->head->used + n > a->head->cap) {
    size_t cap = n > (1u << 20) ? n : (1u << 20);
    KArenaBlock *b = xmalloc(sizeof(KArenaBlock) + cap);
    b->next = a->head;
    b->used = 0;
    b->cap = cap;
    a->head = b;
  }
  void *p = a->head->data + a->head->used;
  a->head->used += n;
  memset(p, 0, n);
  return p;
}
static void karana_free(KArena *a) {
  while (a->head) {
    KArenaBlock *next = a->head->next;
    free(a->head);
    a->head = next;
  }
}
static char *kstrdup(KArena *a, const char *s) {
  size_t n = strlen(s) + 1;
  char *p = kalloc(a, n);
  memcpy(p, s, n);
  return p;
}

/* string -> int64 hash map (open addressing) */
typedef struct {
  char **keys;
  int64_t *vals;
  size_t cap, n;
  KArena *arena;
} KMap;
static uint64_t khash_str(const char *s) {
  uint64_t h = 1469598103934665603ULL;
  for (; *s; s++) {
    h ^= (uint8_t)*s;
    h *= 1099511628211ULL;
  }
  return h;
}
static void kmap_init(KMap *m, KArena *a) {
  m->arena = a;
  m->cap = 64;
  m->n = 0;
  m->keys = kalloc(a, m->cap * sizeof(char *));
  m->vals = kalloc(a, m->cap * sizeof(int64_t));
}
static int kmap_get(KMap *m, const char *key, int64_t *out) {
  size_t h = (size_t)khash_str(key) & (m->cap - 1);
  while (m->keys[h]) {
    if (strcmp(m->keys[h], key) == 0) {
      *out = m->vals[h];
      return 1;
    }
    h = (h + 1) & (m->cap - 1);
  }
  return 0;
}
static void kmap_put(KMap *m, const char *key, int64_t val) {
  if ((m->n + 1) * 2 >= m->cap) {
    size_t ncap = m->cap * 2;
    char **nkeys = kalloc(m->arena, ncap * sizeof(char *));
    int64_t *nvals = kalloc(m->arena, ncap * sizeof(int64_t));
    for (size_t i = 0; i < m->cap; i++) {
      if (!m->keys[i]) continue;
      size_t h = (size_t)khash_str(m->keys[i]) & (ncap - 1);
      while (nkeys[h]) h = (h + 1) & (ncap - 1);
      nkeys[h] = m->keys[i];
      nvals[h] = m->vals[i];
    }
    m->keys = nkeys;
    m->vals = nvals;
    m->cap = ncap;
  }
  size_t h = (size_t)khash_str(key) & (m->cap - 1);
  while (m->keys[h]) {
    if (strcmp(m->keys[h], key) == 0) {
      m->vals[h] = val;
      return;
    }
    h = (h + 1) & (m->cap - 1);
  }
  m->keys[h] = kstrdup(m->arena, key);
  m->vals[h] = val;
  m->n++;
}

/* byte buffer */
typedef struct {
  uint8_t *v;
  size_t n, cap;
  FILE *sink; /* when set, stream to file instead of RAM */
  int sink_err;
} KBuf;
static void kbuf_push(KBuf *b, const void *data, size_t n) {
  if (b->sink) {
    if (n && fwrite(data, 1, n, b->sink) != n) b->sink_err = 1;
    b->n += n;
    return;
  }
  if (b->n + n > b->cap) {
    size_t cap = b->cap ? b->cap : 4096;
    while (cap < b->n + n) cap *= 2;
    b->v = xrealloc(b->v, cap);
    b->cap = cap;
  }
  memcpy(b->v + b->n, data, n);
  b->n += n;
}
static void kbuf_byte(KBuf *b, uint8_t x) { kbuf_push(b, &x, 1); }
static void kbuf_varint(KBuf *b, uint64_t v) {
  for (;;) {
    uint8_t x = (uint8_t)(v & 0x7f);
    v >>= 7;
    if (!v) {
      kbuf_byte(b, x);
      return;
    }
    kbuf_byte(b, x | 0x80);
  }
}
static void kbuf_tag(KBuf *b, uint32_t field, uint32_t wire) {
  kbuf_varint(b, ((uint64_t)field << 3) | wire);
}
static void kbuf_u64(KBuf *b, uint32_t field, uint64_t v) {
  if (v) {
    kbuf_tag(b, field, 0);
    kbuf_varint(b, v);
  }
}
static void kbuf_enum(KBuf *b, uint32_t field, int32_t v) {
  if (v) {
    kbuf_tag(b, field, 0);
    kbuf_varint(b, (uint64_t)(int64_t)v);
  }
}
static void kbuf_bool(KBuf *b, uint32_t field, int v) {
  if (v) {
    kbuf_tag(b, field, 0);
    kbuf_varint(b, 1);
  }
}
static void kbuf_bytes_raw(KBuf *b, uint32_t field, const void *data,
                           size_t n) {
  kbuf_tag(b, field, 2);
  kbuf_varint(b, n);
  kbuf_push(b, data, n);
}
static void kbuf_str(KBuf *b, uint32_t field, const char *s) {
  if (s && s[0]) kbuf_bytes_raw(b, field, s, strlen(s));
}
static void kbuf_msg(KBuf *b, uint32_t field, KBuf *m) {
  kbuf_bytes_raw(b, field, m->v, m->n);
}
static void kbuf_packed(KBuf *b, uint32_t field, const uint32_t *vs,
                        uint32_t n) {
  if (!n) return;
  KBuf inner = {0};
  for (uint32_t i = 0; i < n; i++) kbuf_varint(&inner, vs[i]);
  kbuf_bytes_raw(b, field, inner.v, inner.n);
  free(inner.v);
}
static size_t k_varint_len(uint64_t v) {
  size_t n = 1;
  while (v >= 128) {
    v >>= 7;
    n++;
  }
  return n;
}
static size_t k_field_len(uint64_t v) {
  return v ? 1 + k_varint_len(v) : 0;
}

/* ---- snapshot / scope tree ---- */
typedef struct {
  char **path;
  uint32_t n_path;
  uint32_t width;
  int32_t kind; /* 0 logic 1 bit 2 signed 3 enum */
  const char *const *enum_names;
  uint32_t n_enum_names;
  uint32_t direction; /* 0 none 1 input 2 output */
  int origin_iface;   /* 0 field, 1 interface */
  int comp;           /* field origin component */
  const char *field;  /* field origin name */
  int iface;          /* interface origin index */
  int part;           /* 0 rdy 1 call 2 arg 3 ret 4 resp_valid 5 resp */
  uint32_t gid;
  const char *loc_file; /* definition site, NULL unknown */
  uint32_t loc_line;
} KLeaf;
typedef struct {
  KLeaf **v;
  uint32_t n, cap;
} KLeafVec;
typedef struct {
  char **path;
  uint32_t n_path;
  int parent;
  int *children;
  uint32_t n_children, cap_children;
  int comp; /* -1 none */
  KLeafVec signals;
} KNode;
typedef struct {
  Target target;
  const ClMethodDesc *md;
  KLeaf **signals;
  uint32_t n_signals, cap_signals;
} KIface;

typedef struct {
  KArena arena;
  ClSim *sim;
  char ***comp_paths;
  uint32_t *comp_path_lens;
  KNode *nodes;
  uint32_t n_nodes, cap_nodes;
  KMap node_by_path;
  KIface *ifaces;
  uint32_t n_ifaces;
  /* listing */
  Str listing;
  uint32_t listing_lines;
  uint32_t *comp_line;
  KMap field_line, action_line, method_line;
  /* resolved source table: file 1 = listing, then
   * referenced model files present in cl_source_files,
   * path order */
  const ClSourceFile **sources;
  uint32_t n_sources;
  KMap source_id; /* path -> file id */
} Kdb;
typedef struct {
  uint32_t file, line;
} KLoc;

static void kdb_leaf_push(Kdb *k, KLeafVec *vec, KLeaf *leaf) {
  if (vec->n == vec->cap) {
    uint32_t ncap = vec->cap ? vec->cap * 2 : 8;
    KLeaf **nv = kalloc(&k->arena, ncap * sizeof(KLeaf *));
    if (vec->v) memcpy(nv, vec->v, vec->n * sizeof(KLeaf *));
    vec->v = nv;
    vec->cap = ncap;
  }
  vec->v[vec->n++] = leaf;
}
static char *kdb_join_path(Kdb *k, char **path, uint32_t n, char sep) {
  size_t len = 1;
  for (uint32_t i = 0; i < n; i++) len += strlen(path[i]) + 1;
  char *out = kalloc(&k->arena, len);
  out[0] = 0;
  for (uint32_t i = 0; i < n; i++) {
    if (i) {
      size_t l = strlen(out);
      out[l] = sep;
      out[l + 1] = 0;
    }
    strcat(out, path[i]);
  }
  return out;
}
static char **kdb_split(Kdb *k, const char *path, uint32_t *n_out) {
  uint32_t n = 1;
  for (const char *p = path; *p; p++)
    if (*p == '.') n++;
  char **segs = kalloc(&k->arena, n * sizeof(char *));
  char *copy = kstrdup(&k->arena, path);
  uint32_t idx = 0;
  segs[idx++] = copy;
  for (char *p = copy; *p; p++) {
    if (*p == '.') {
      *p = 0;
      segs[idx++] = p + 1;
    }
  }
  *n_out = n;
  return segs;
}
static int kdb_ensure_node(Kdb *k, char **path, uint32_t n_path) {
  char *key = kdb_join_path(k, path, n_path, '\1');
  int64_t found;
  if (kmap_get(&k->node_by_path, key, &found)) return (int)found;
  int parent = n_path > 1 ? kdb_ensure_node(k, path, n_path - 1) : -1;
  if (k->n_nodes == k->cap_nodes) {
    uint32_t ncap = k->cap_nodes ? k->cap_nodes * 2 : 256;
    KNode *nv = kalloc(&k->arena, ncap * sizeof(KNode));
    if (k->nodes) memcpy(nv, k->nodes, k->n_nodes * sizeof(KNode));
    k->nodes = nv;
    k->cap_nodes = ncap;
  }
  int idx = (int)k->n_nodes++;
  KNode *node = &k->nodes[idx];
  node->path = path;
  node->n_path = n_path;
  node->parent = parent;
  node->comp = -1;
  kmap_put(&k->node_by_path, key, idx);
  if (parent >= 0) {
    KNode *p = &k->nodes[parent];
    if (p->n_children == p->cap_children) {
      uint32_t ncap = p->cap_children ? p->cap_children * 2 : 8;
      int *nv = kalloc(&k->arena, ncap * sizeof(int));
      if (p->children) memcpy(nv, p->children, p->n_children * sizeof(int));
      p->children = nv;
      p->cap_children = ncap;
    }
    p->children[p->n_children++] = idx;
  }
  return idx;
}
static KLeaf *kdb_new_leaf(Kdb *k, char **path, uint32_t n_path,
                           uint32_t width, int32_t kind,
                           const char *const *enum_names,
                           uint32_t n_enum_names) {
  KLeaf *leaf = kalloc(&k->arena, sizeof(KLeaf));
  leaf->path = path;
  leaf->n_path = n_path;
  leaf->width = width;
  leaf->kind = kind;
  leaf->enum_names = enum_names;
  leaf->n_enum_names = n_enum_names;
  return leaf;
}
static void kdb_expand_section(Kdb *k, const ClTraceSection *sec,
                               uint64_t *counts, char **comp_path,
                               uint32_t n_comp_path, int comp,
                               const char *field, uint32_t dim,
                               uint64_t *indices) {
  if (dim == sec->n_repeats) {
    for (uint32_t li = 0; li < sec->n_leaves; li++) {
      const ClTraceLeaf *tl = &sec->leaves[li];
      char *path_str = NULL;
      if (tl->path) {
        Str s = {0};
        for (const char *p = tl->path; *p;) {
          if (p[0] == '{' && p[1] >= '0' && p[1] <= '9' && p[2] == '}') {
            char num[32];
            snprintf(num, sizeof(num), "%llu",
                     (unsigned long long)indices[p[1] - '0']);
            str_puts(&s, num);
            p += 3;
          } else {
            str_putc(&s, *p++);
          }
        }
        path_str = kstrdup(&k->arena, s.v ? s.v : "");
        free(s.v);
      }
      char **path;
      uint32_t n_path;
      if (!path_str || !path_str[0]) {
        path = comp_path;
        n_path = n_comp_path;
      } else {
        uint32_t n_leaf;
        char **leaf_segs = kdb_split(k, path_str, &n_leaf);
        n_path = n_comp_path + n_leaf;
        path = kalloc(&k->arena, n_path * sizeof(char *));
        memcpy(path, comp_path, n_comp_path * sizeof(char *));
        memcpy(path + n_comp_path, leaf_segs, n_leaf * sizeof(char *));
      }
      KLeaf *leaf = kdb_new_leaf(k, path, n_path, tl->width, tl->kind,
                                 tl->enum_names, tl->n_enum_names);
      leaf->comp = comp;
      leaf->field = field;
      leaf->loc_file = tl->loc.file;
      leaf->loc_line = tl->loc.line;
      int parent = kdb_ensure_node(k, path, n_path - 1);
      kdb_leaf_push(k, &k->nodes[parent].signals, leaf);
    }
    return;
  }
  for (uint64_t i = 0; i < counts[dim]; i++) {
    indices[dim] = i;
    kdb_expand_section(k, sec, counts, comp_path, n_comp_path, comp,
                       field, dim + 1, indices);
  }
}
static const char *kdb_class_name(const char *cls) {
  if (strcmp(cls, "state") == 0) return "#[state]";
  if (strcmp(cls, "pending") == 0) return "#[pending]";
  if (strcmp(cls, "next") == 0) return "#[next]";
  if (strcmp(cls, "caller") == 0) return "#[caller]";
  if (strcmp(cls, "probe") == 0) return "#[probe]";
  if (strcmp(cls, "ghost") == 0) return "#[ghost]";
  if (strcmp(cls, "latency") == 0) return "#[latency]";
  return cls;
}
static void kdb_listing_line(Kdb *k, const char *text) {
  str_puts(&k->listing, text);
  str_putc(&k->listing, '\n');
  k->listing_lines++;
}
static void kdb_build_listing(Kdb *k, const char *project) {
  ClSim *sim = k->sim;
  char buf[4096];
  snprintf(buf, sizeof(buf),
           "// %s: generated design listing (fallback source for KDB).",
           project);
  kdb_listing_line(k, buf);
  kdb_listing_line(k, "// Entities with a recorded definition site point into the real");
  kdb_listing_line(k, "// model source files in the KDB source table; entities without");
  kdb_listing_line(k, "// one (synthetic, or source unavailable) point into this listing.");
  kdb_listing_line(k, "");
  k->comp_line = kalloc(&k->arena,
                        (sim->n_comps ? sim->n_comps : 1) * sizeof(uint32_t));
  for (uint32_t ci = 0; ci < sim->n_comps; ci++) {
    Comp *comp = &sim->comps[ci];
    const ClCompDesc *desc = comp->desc;
    k->comp_line[ci] = k->listing_lines + 1;
    char *scope = kdb_join_path(k, k->comp_paths[ci],
                                k->comp_path_lens[ci], '.');
    snprintf(buf, sizeof(buf), "component %s : %s (%s)", scope, desc->name,
             desc->synth ? desc->synth : "none");
    kdb_listing_line(k, buf);
    for (uint32_t fi = 0; fi < desc->n_fields; fi++) {
      const ClFieldDesc *f = &desc->fields[fi];
      char key[1024];
      snprintf(key, sizeof(key), "%u\1%s", ci, f->name);
      kmap_put(&k->field_line, key, k->listing_lines + 1);
      const ClProbeDesc *probe = NULL;
      for (uint32_t pi = 0; pi < desc->n_probes; pi++)
        if (strcmp(desc->probes[pi].name, f->name) == 0)
          probe = &desc->probes[pi];
      if (probe) {
        if (probe->target)
          snprintf(buf, sizeof(buf),
                   "  field %s %s layer=%s rw target=%s.%s", f->name,
                   kdb_class_name(f->cls), probe->layer, scope,
                   probe->target);
        else if (probe->state)
          snprintf(buf, sizeof(buf), "  field %s %s layer=%s state",
                   f->name, kdb_class_name(f->cls), probe->layer);
        else
          snprintf(buf, sizeof(buf), "  field %s %s layer=%s", f->name,
                   kdb_class_name(f->cls), probe->layer);
      } else {
        snprintf(buf, sizeof(buf), "  field %s %s", f->name,
                 kdb_class_name(f->cls));
      }
      kdb_listing_line(k, buf);
    }
    for (uint32_t ai = 0; ai < desc->n_actions; ai++) {
      char key[1024];
      snprintf(key, sizeof(key), "%u\1%s", ci, desc->actions[ai].name);
      kmap_put(&k->action_line, key, k->listing_lines + 1);
      snprintf(buf, sizeof(buf), "  action %s #[%s]",
               desc->actions[ai].name, desc->actions[ai].kind);
      kdb_listing_line(k, buf);
    }
    for (uint32_t mi = 0; mi < desc->n_methods; mi++) {
      char key[1024];
      snprintf(key, sizeof(key), "%u\1%s", ci, desc->methods[mi].name);
      kmap_put(&k->method_line, key, k->listing_lines + 1);
      snprintf(buf, sizeof(buf), "  callee %s", desc->methods[mi].name);
      kdb_listing_line(k, buf);
    }
    kdb_listing_line(k, "");
  }
  /* probes */
  uint32_t n_probes = 0;
  for (uint32_t ci = 0; ci < sim->n_comps; ci++)
    n_probes += sim->comps[ci].desc->n_probes;
  if (n_probes) {
    /* sorted unique layers */
    const char **layers = kalloc(&k->arena, n_probes * sizeof(char *));
    uint32_t n_layers = 0;
    for (uint32_t ci = 0; ci < sim->n_comps; ci++) {
      const ClCompDesc *desc = sim->comps[ci].desc;
      for (uint32_t pi = 0; pi < desc->n_probes; pi++) {
        const char *layer = desc->probes[pi].layer;
        int seen = 0;
        for (uint32_t i = 0; i < n_layers; i++)
          if (strcmp(layers[i], layer) == 0) seen = 1;
        if (!seen) layers[n_layers++] = layer;
      }
    }
    for (uint32_t i = 1; i < n_layers; i++) {
      const char *key = layers[i];
      int j = (int)i - 1;
      while (j >= 0 && strcmp(layers[j], key) > 0) {
        layers[j + 1] = layers[j];
        j--;
      }
      layers[j + 1] = key;
    }
    Str line = {0};
    str_puts(&line, "probe layers: [");
    for (uint32_t i = 0; i < n_layers; i++) {
      if (i) str_puts(&line, ", ");
      str_puts(&line, layers[i]);
    }
    str_puts(&line, "]");
    kdb_listing_line(k, line.v ? line.v : "");
    free(line.v);
    for (uint32_t ci = 0; ci < sim->n_comps; ci++) {
      const ClCompDesc *desc = sim->comps[ci].desc;
      char *scope = kdb_join_path(k, k->comp_paths[ci],
                                  k->comp_path_lens[ci], '.');
      for (uint32_t pi = 0; pi < desc->n_probes; pi++) {
        const ClProbeDesc *pr = &desc->probes[pi];
        if (pr->target)
          snprintf(buf, sizeof(buf),
                   "  probe %s.%s layer=%s rw target=%s.%s", scope,
                   pr->name, pr->layer, scope, pr->target);
        else if (pr->state)
          snprintf(buf, sizeof(buf), "  probe %s.%s layer=%s state",
                   scope, pr->name, pr->layer);
        else
          snprintf(buf, sizeof(buf), "  probe %s.%s layer=%s", scope,
                   pr->name, pr->layer);
        kdb_listing_line(k, buf);
      }
    }
    kdb_listing_line(k, "");
  }
  if (sim->n_schedule) {
    kdb_listing_line(k, "schedule:");
    for (uint32_t i = 0; i < sim->n_schedule; i++) {
      ElabNode *node = &sim->schedule[i];
      if (!node->is_external) {
        int ci = sim->actions[node->index].comp;
        uint32_t ai = sim->actions[node->index].action;
        char *scope = kdb_join_path(k, k->comp_paths[ci],
                                    k->comp_path_lens[ci], '.');
        snprintf(buf, sizeof(buf), "  %s.%s", scope,
                 sim->comps[ci].desc->actions[ai].name);
      } else {
        Target *t = &sim->externals[node->index].target;
        char *scope = kdb_join_path(k, k->comp_paths[t->comp],
                                    k->comp_path_lens[t->comp], '.');
        snprintf(buf, sizeof(buf), "  external %s.%s", scope, t->method);
      }
      kdb_listing_line(k, buf);
    }
  }
}

static KLeaf **kdb_gid_leaf;
typedef struct {
  uint32_t *v;
  uint32_t n, cap;
} KGidVec;
static void kgid_push(Kdb *k, KGidVec *vec, uint32_t gid) {
  (void)k;
  if (vec->n == vec->cap) {
    vec->cap = vec->cap ? vec->cap * 2 : 16;
    vec->v = xrealloc(vec->v, vec->cap * sizeof(uint32_t));
  }
  vec->v[vec->n++] = gid;
}
typedef struct {
  uint32_t gid, line, file;
  uint8_t kind, edge;
  uint16_t pad;
} KDriver;
typedef struct {
  KDriver *v;
  uint32_t n, cap;
} KDriverVec;
/* Driver dedup set: packed 64-bit keys (Nova-scale
 * driver sets are tens of millions of records; a
 * struct entry would double the footprint). Packing:
 * d,s < 2^21, line < 2^18, kind < 8, edge 1 bit;
 * anything larger falls back to a struct overflow set. */
typedef struct {
  uint32_t d, s, line, file;
  uint8_t kind, edge, used;
} KSeenEntry;
typedef struct {
  uint64_t *keys;
  size_t cap, n;
  KSeenEntry *overflow;
  size_t overflow_cap, overflow_n;
  KArena *arena;
} KSeen;
static uint64_t kseen_hash(uint64_t x) {
  x ^= x >> 30;
  x *= 0xbf58476d1ce4e5b9ULL;
  x ^= x >> 27;
  x *= 0x94d049bb133111ebULL;
  x ^= x >> 31;
  return x;
}
static int kseen_insert(KSeen *set, uint32_t d, uint32_t s, uint32_t file,
                        uint32_t line, uint32_t kind, int edge) {
  if (file != 1 || d >= (1u << 21) || s >= (1u << 21) ||
      line >= (1u << 18) || kind >= 8) {
    if (!set->overflow_cap ||
        (set->overflow_n + 1) * 10 >= set->overflow_cap * 7) {
      size_t ncap = set->overflow_cap ? set->overflow_cap * 2 : 256;
      KSeenEntry *nv = xcalloc(ncap, sizeof(KSeenEntry));
      for (size_t i = 0; i < set->overflow_cap; i++) {
        if (!set->overflow[i].used) continue;
        KSeenEntry e = set->overflow[i];
        uint64_t h = kseen_hash(((uint64_t)e.d << 32) ^ e.s ^
                                ((uint64_t)e.line << 8) ^ e.kind ^
                                ((uint64_t)e.file << 40));
        size_t pos = (size_t)h & (ncap - 1);
        while (nv[pos].used) pos = (pos + 1) & (ncap - 1);
        nv[pos] = e;
      }
      free(set->overflow);
      set->overflow = nv;
      set->overflow_cap = ncap;
    }
    uint64_t h = kseen_hash(((uint64_t)d << 32) ^ s ^
                            ((uint64_t)line << 8) ^ kind ^ (edge << 4) ^
                            ((uint64_t)file << 40));
    size_t pos = (size_t)h & (set->overflow_cap - 1);
    while (set->overflow[pos].used) {
      KSeenEntry *e = &set->overflow[pos];
      if (e->d == d && e->s == s && e->line == line && e->file == file &&
          e->kind == kind && e->edge == edge)
        return 0;
      pos = (pos + 1) & (set->overflow_cap - 1);
    }
    set->overflow[pos].d = d;
    set->overflow[pos].s = s;
    set->overflow[pos].line = line;
    set->overflow[pos].file = file;
    set->overflow[pos].kind = (uint8_t)kind;
    set->overflow[pos].edge = (uint8_t)edge;
    set->overflow[pos].used = 1;
    set->overflow_n++;
    set->n++;
    return 1;
  }
  uint64_t key = (((((uint64_t)d << 21) | s) << 18 | line) << 4 |
                  ((uint64_t)kind << 1) | (uint64_t)edge) + 1;
  if (!set->cap || (set->n + 1) * 10 >= set->cap * 7) {
    size_t ncap = set->cap ? set->cap * 2 : 4096;
    uint64_t *nv = xcalloc(ncap, sizeof(uint64_t));
    for (size_t i = 0; i < set->cap; i++) {
      if (!set->keys[i]) continue;
      size_t pos = (size_t)kseen_hash(set->keys[i]) & (ncap - 1);
      while (nv[pos]) pos = (pos + 1) & (ncap - 1);
      nv[pos] = set->keys[i];
    }
    free(set->keys);
    set->keys = nv;
    set->cap = ncap;
  }
  size_t pos = (size_t)kseen_hash(key) & (set->cap - 1);
  while (set->keys[pos]) {
    if (set->keys[pos] == key) return 0;
    pos = (pos + 1) & (set->cap - 1);
  }
  set->keys[pos] = key;
  set->n++;
  return 1;
}

typedef struct {
  Kdb *k;
  KDriverVec *drivers;
  uint32_t total;
  KSeen seen;
  KMap field_index; /* key -> index into index_vecs */
  KMap iface_index;
  KGidVec *index_vecs;
  uint32_t n_index_vecs, cap_index_vecs;
  uint32_t *mark;
  uint32_t mark_gen;
  KMap leaves_cache;
  KGidVec *cache_vecs;
  uint32_t n_cache_vecs, cap_cache_vecs;
  int count_only;
  uint64_t pairs;
} KDrivers;

static KGidVec *kdb_index_vec(KDrivers *d, KMap *map, const char *key,
                              int create) {
  int64_t idx;
  if (kmap_get(map, key, &idx)) return &d->index_vecs[idx];
  if (!create) return NULL;
  if (d->n_index_vecs == d->cap_index_vecs) {
    uint32_t ncap = d->cap_index_vecs ? d->cap_index_vecs * 2 : 256;
    KGidVec *nv = kalloc(&d->k->arena, ncap * sizeof(KGidVec));
    if (d->index_vecs)
      memcpy(nv, d->index_vecs, d->n_index_vecs * sizeof(KGidVec));
    d->index_vecs = nv;
    d->cap_index_vecs = ncap;
  }
  idx = d->n_index_vecs++;
  kmap_put(map, key, idx);
  return &d->index_vecs[idx];
}
static const ClFieldDesc *kdb_field_desc(Kdb *k, int comp,
                                         const char *field) {
  const ClCompDesc *desc = k->sim->comps[comp].desc;
  for (uint32_t i = 0; i < desc->n_fields; i++)
    if (strcmp(desc->fields[i].name, field) == 0) return &desc->fields[i];
  return NULL;
}
static uint32_t kdb_field_driver_kind(Kdb *k, int comp, const char *field) {
  const ClFieldDesc *f = kdb_field_desc(k, comp, field);
  if (!f) return 1;
  if (strcmp(f->cls, "state") == 0) return 2;
  if (strcmp(f->cls, "pending") == 0) {
    const char *vis = f->vis;
    if (!vis) {
      const ClCompDesc *desc = k->sim->comps[comp].desc;
      for (uint32_t mi = 0; mi < desc->n_methods && !vis; mi++) {
        const ClMethodDesc *m = &desc->methods[mi];
        for (uint32_t i = 0; i < m->n_summary; i++) {
          const ClSummaryRef *r = &m->summary[i];
          if ((r->kind == CL_SUM_SET_WRITES ||
               r->kind == CL_SUM_BATCH_PUSHES) &&
              strcmp(r->field, field) == 0) {
            vis = m->vis;
            break;
          }
        }
      }
    }
    return vis && strcmp(vis, "pipe") == 0 ? 2 : 1;
  }
  return 1;
}
enum KOp {
  KOP_SET, KOP_CONSUME, KOP_PAYLOAD, KOP_VALID, KOP_PEEK,
  KOP_CONSUMED, KOP_CONTROL, KOP_TAKE, KOP_ALL
};
static const char *kdb_leaf_role(KLeaf *leaf, uint32_t scope_len,
                                 char *buf, size_t buf_len) {
  if (scope_len + 1 >= leaf->n_path) return "";
  const char *seg = leaf->path[scope_len + 1];
  const char *bracket = strchr(seg, '[');
  size_t n = bracket ? (size_t)(bracket - seg) : strlen(seg);
  if (n >= buf_len) n = buf_len - 1;
  memcpy(buf, seg, n);
  buf[n] = 0;
  return buf;
}
static KGidVec kdb_leaves_of(KDrivers *d, int comp, const char *field,
                             int elem_kind, int64_t elem, int op,
                             int has_family, int64_t family) {
  Kdb *k = d->k;
  if (elem_kind == CL_ELEM_FAMILY && has_family) {
    elem_kind = CL_ELEM_INDEX;
    elem = family;
  }
  char cache_key[1024];
  snprintf(cache_key, sizeof(cache_key), "%d\1%s\1%d\1%lld\1%d", comp,
           field, elem_kind, (long long)elem, op);
  int64_t cached;
  if (kmap_get(&d->leaves_cache, cache_key, &cached))
    return d->cache_vecs[cached];
  char key[1024];
  snprintf(key, sizeof(key), "%d\1%s", comp, field);
  KGidVec *all_gids = kdb_index_vec(d, &d->field_index, key, 0);
  KGidVec out = {0};
  /* collect candidate leaves */
  typedef struct { KLeaf *leaf; } Cand;
  Cand *cands = NULL;
  uint32_t n_cands = 0, cap_cands = 0;
  if (all_gids) {
    cap_cands = all_gids->n;
    cands = xmalloc((cap_cands ? cap_cands : 1) * sizeof(Cand));
    for (uint32_t i = 0; i < all_gids->n; i++)
      cands[n_cands++].leaf = kdb_gid_leaf[all_gids->v[i]];
  }
  uint32_t scope_len = k->comp_path_lens[comp];
  if (elem_kind == CL_ELEM_INDEX) {
    char want[512];
    snprintf(want, sizeof(want), "%s[%lld]", field, (long long)elem);
    char want2[64];
    snprintf(want2, sizeof(want2), "[%lld]", (long long)elem);
    uint32_t n_filtered = 0;
    for (uint32_t i = 0; i < n_cands; i++) {
      KLeaf *leaf = cands[i].leaf;
      if ((scope_len < leaf->n_path &&
           strcmp(leaf->path[scope_len], want) == 0) ||
          (scope_len + 1 < leaf->n_path &&
           strcmp(leaf->path[scope_len + 1], want2) == 0))
        cands[n_filtered++] = cands[i];
    }
    if (n_filtered) n_cands = n_filtered;
  }
  const ClFieldDesc *f = kdb_field_desc(k, comp, field);
  const char *cls = f ? f->cls : "plain";
  int batch = f ? f->batch : 0;
  const char *roles[3] = {0};
  uint32_t n_roles = 0;
  if (strcmp(cls, "pending") == 0 && !batch) {
    switch (op) {
      case KOP_SET: roles[0]="valid"; roles[1]="consumed"; roles[2]="payload"; n_roles=3; break;
      case KOP_CONSUME: roles[0]="consumed"; n_roles=1; break;
      case KOP_PAYLOAD: roles[0]="payload"; n_roles=1; break;
      case KOP_VALID: roles[0]="valid"; n_roles=1; break;
      case KOP_PEEK: roles[0]="payload"; n_roles=1; break;
      case KOP_CONSUMED: roles[0]="consumed"; n_roles=1; break;
      default: break;
    }
  } else if (strcmp(cls, "pending") == 0 && batch) {
    switch (op) {
      case KOP_SET: case KOP_CONSUME:
        roles[0]="len"; roles[1]="entries"; n_roles=2; break;
      case KOP_PEEK: roles[0]="entries"; n_roles=1; break;
      case KOP_CONTROL: roles[0]="len"; n_roles=1; break;
      default: break;
    }
  } else if (strcmp(cls, "next") == 0) {
    switch (op) {
      case KOP_SET: roles[0]="valid"; roles[1]="value"; n_roles=2; break;
      case KOP_VALID: roles[0]="valid"; n_roles=1; break;
      case KOP_PEEK: roles[0]="value"; n_roles=1; break;
      case KOP_TAKE: roles[0]="valid"; n_roles=1; break;
      default: break;
    }
  }
  KGidVec filtered = {0};
  if (n_roles) {
    for (uint32_t i = 0; i < n_cands; i++) {
      char role_buf[256];
      const char *role = kdb_leaf_role(cands[i].leaf, scope_len,
                                       role_buf, sizeof(role_buf));
      for (uint32_t r = 0; r < n_roles; r++)
        if (strcmp(role, roles[r]) == 0) {
          kgid_push(k, &filtered, cands[i].leaf->gid);
          break;
        }
    }
  }
  if (filtered.n) {
    out = filtered;
  } else {
    free(filtered.v);
    for (uint32_t i = 0; i < n_cands; i++)
      kgid_push(k, &out, cands[i].leaf->gid);
  }
  free(cands);
  if (d->n_cache_vecs == d->cap_cache_vecs) {
    uint32_t ncap = d->cap_cache_vecs ? d->cap_cache_vecs * 2 : 256;
    KGidVec *nv = kalloc(&k->arena, ncap * sizeof(KGidVec));
    if (d->cache_vecs)
      memcpy(nv, d->cache_vecs, d->n_cache_vecs * sizeof(KGidVec));
    d->cache_vecs = nv;
    d->cap_cache_vecs = ncap;
  }
  int64_t idx = d->n_cache_vecs++;
  d->cache_vecs[idx] = out;
  kmap_put(&d->leaves_cache, cache_key, idx);
  return out;
}
static KGidVec kdb_iface_leaves(KDrivers *d, int iface, int part) {
  char key[64];
  snprintf(key, sizeof(key), "%d\1%d", iface, part);
  KGidVec *vec = kdb_index_vec(d, &d->iface_index, key, 0);
  KGidVec empty = {0};
  return vec ? *vec : empty;
}
static void kdb_add_drivers(KDrivers *d, KGidVec driven, KGidVec sources,
                            KLoc loc, uint32_t kind, int edge) {
  if (d->count_only) {
    d->pairs += (uint64_t)driven.n * sources.n;
    return;
  }
  for (uint32_t i = 0; i < driven.n; i++) {
    uint32_t driven_gid = driven.v[i];
    for (uint32_t j = 0; j < sources.n; j++) {
      uint32_t s = sources.v[j];
      if (s == driven_gid) continue;
      if (!kseen_insert(&d->seen, driven_gid, s, loc.file, loc.line, kind, edge))
        continue;
      KDriverVec *vec = &d->drivers[driven_gid];
      if (vec->n == vec->cap) {
        vec->cap = vec->cap ? vec->cap + vec->cap / 2 + 8 : 8;
        vec->v = xrealloc(vec->v, vec->cap * sizeof(KDriver));
      }
      vec->v[vec->n].gid = s;
      vec->v[vec->n].line = loc.line;
      vec->v[vec->n].file = loc.file;
      vec->v[vec->n].kind = (uint8_t)kind;
      vec->v[vec->n].edge = (uint8_t)edge;
      vec->n++;
    }
  }
}
static void kgid_push_unique(KDrivers *d, KGidVec *vec, KGidVec src) {
  for (uint32_t i = 0; i < src.n; i++) {
    if (d->mark[src.v[i]] == d->mark_gen) continue;
    d->mark[src.v[i]] = d->mark_gen;
    kgid_push(d->k, vec, src.v[i]);
  }
}
static KGidVec kdb_read_gids(KDrivers *d, int comp,
                             const ClSummaryRef *refs, uint32_t n_refs,
                             int has_family, int64_t family) {
  /* Category order mirrors the grouped summary lists
   * (ratchet-kdb / kdb.mjs), so driver order matches. */
  static const struct { int kind; int op; } order[] = {
      {CL_SUM_VALID_TESTS, KOP_VALID},
      {CL_SUM_PEEKS, KOP_PEEK},
      {CL_SUM_CONSUMED_TESTS, KOP_CONSUMED},
      {CL_SUM_CONTROL_TESTS, KOP_CONTROL},
      {CL_SUM_CONSUME_WRITES, KOP_PEEK},
      {CL_SUM_PAYLOAD_WRITES, KOP_PEEK},
      {CL_SUM_TAKES, KOP_ALL},
      {CL_SUM_GETS, KOP_ALL},
  };
  KGidVec out = {0};
  d->mark_gen++;
  for (size_t o = 0; o < sizeof(order) / sizeof(order[0]); o++) {
    for (uint32_t i = 0; i < n_refs; i++) {
      const ClSummaryRef *r = &refs[i];
      if (r->kind != order[o].kind) continue;
      kgid_push_unique(d, &out,
                       kdb_leaves_of(d, comp, r->field, r->elem_kind,
                                     r->elem, order[o].op, has_family,
                                     family));
    }
  }
  static const int field_kinds[] = {CL_SUM_FIELD_READS, CL_SUM_HELPER_REF,
                                    CL_SUM_HELPER_MUT};
  for (size_t o = 0; o < sizeof(field_kinds) / sizeof(field_kinds[0]); o++) {
    for (uint32_t i = 0; i < n_refs; i++) {
      const ClSummaryRef *r = &refs[i];
      if (r->kind != field_kinds[o]) continue;
      kgid_push_unique(d, &out,
                       kdb_leaves_of(d, comp, r->field, CL_ELEM_WHOLE, 0,
                                     KOP_ALL, has_family, family));
    }
  }
  return out;
}

static int kdb_resolve_calls(Kdb *k, int comp, const char *caller_field,
                             int elem_kind, int64_t elem, int *out,
                             uint32_t cap) {
  uint32_t n = 0;
  ClSim *sim = k->sim;
  for (uint32_t ci = 0; ci < sim->n_comps; ci++) {
    if ((int)ci != comp) continue;
    uint32_t n_cells;
    CallerCell *cells = caller_field_cells(&sim->comps[ci], &n_cells);
    for (uint32_t i = 0; i < n_cells; i++) {
      if (strcmp(cells[i].name, caller_field) != 0) continue;
      int matches = !cells[i].has_elem || elem_kind == CL_ELEM_WHOLE ||
                    elem_kind == CL_ELEM_FAMILY ||
                    (elem_kind == CL_ELEM_INDEX && cells[i].elem == elem);
      if (!matches || !cells[i].cell) continue;
      BindRecord *rec = find_bind_record(cells[i].cell);
      if (!rec || rec->target.sim != sim->id) continue;
      int ii = -1;
      for (uint32_t j = 0; j < k->n_ifaces; j++) {
        Target *t = &k->ifaces[j].target;
        if (t->comp == rec->target.comp &&
            strcmp(t->method, rec->target.method) == 0 &&
            t->has_index == rec->target.has_index &&
            (!t->has_index || t->index == rec->target.index))
          ii = (int)j;
      }
      if (ii < 0) continue;
      int seen = 0;
      for (uint32_t j = 0; j < n; j++)
        if (out[j] == ii) seen = 1;
      if (!seen && n < cap) out[n++] = ii;
    }
    free(cells);
  }
  return (int)n;
}
static int kdb_slot_overlaps(const ClSummaryRef *a, const ClSummaryRef *b) {
  if (strcmp(a->field, b->field) != 0) return 0;
  return a->elem_kind == CL_ELEM_WHOLE || b->elem_kind == CL_ELEM_WHOLE ||
         a->elem_kind == CL_ELEM_FAMILY || b->elem_kind == CL_ELEM_FAMILY ||
         (a->elem_kind == CL_ELEM_INDEX && b->elem_kind == CL_ELEM_INDEX &&
          a->elem == b->elem);
}
static void kdb_write_ops(KDrivers *d, int comp, const ClSummaryRef *refs,
                          uint32_t n_refs, KGidVec sources, KLoc line,
                          int edge, int has_family, int64_t family) {
  /* Category order mirrors the grouped summary lists
   * (ratchet-kdb / kdb.mjs), so driver order matches. */
  static const struct { int kind; int op; } order[] = {
      {CL_SUM_SET_WRITES, KOP_SET},
      {CL_SUM_CONSUME_WRITES, KOP_CONSUME},
      {CL_SUM_PAYLOAD_WRITES, KOP_PAYLOAD},
      {CL_SUM_TAKES, KOP_TAKE},
      {CL_SUM_HELPER_WRITES, KOP_ALL},
  };
  for (size_t o = 0; o < sizeof(order) / sizeof(order[0]); o++) {
    for (uint32_t i = 0; i < n_refs; i++) {
      const ClSummaryRef *r = &refs[i];
      if (r->kind != order[o].kind) continue;
      kdb_add_drivers(d,
                      kdb_leaves_of(d, comp, r->field, r->elem_kind,
                                    r->elem, order[o].op, has_family,
                                    family),
                      sources, line,
                      kdb_field_driver_kind(d->k, comp, r->field), edge);
    }
  }
  static const int field_kinds[] = {CL_SUM_FIELD_WRITES, CL_SUM_HELPER_MUT};
  for (size_t o = 0; o < sizeof(field_kinds) / sizeof(field_kinds[0]); o++) {
    for (uint32_t i = 0; i < n_refs; i++) {
      const ClSummaryRef *r = &refs[i];
      if (r->kind != field_kinds[o]) continue;
      kdb_add_drivers(d,
                      kdb_leaves_of(d, comp, r->field, CL_ELEM_WHOLE, 0,
                                    KOP_ALL, has_family, family),
                      sources, line,
                      kdb_field_driver_kind(d->k, comp, r->field), edge);
    }
  }
}
static uint32_t kdb_line_of(KMap *map, int comp, const char *name) {
  char key[1024];
  snprintf(key, sizeof(key), "%d\1%s", comp, name);
  int64_t line;
  return kmap_get(map, key, &line) ? (uint32_t)line : 1;
}
/* Source-location resolution (mirror of ratchet-kdb /
 * kdb.mjs): a recorded definition site resolves into
 * the source table only when its file content is
 * carried; otherwise the entity falls back to its
 * listing line. */
static KLoc kdb_resolve(Kdb *k, const char *file, uint32_t line,
                        uint32_t fallback_line) {
  KLoc loc = {1, fallback_line};
  int64_t id;
  if (file && line && kmap_get(&k->source_id, file, &id)) {
    loc.file = (uint32_t)id;
    loc.line = line;
  }
  return loc;
}
static KLoc kdb_comp_loc(Kdb *k, int comp) {
  const ClCompDesc *desc = k->sim->comps[comp].desc;
  return kdb_resolve(k, desc->loc.file, desc->loc.line, k->comp_line[comp]);
}
static KLoc kdb_field_loc(Kdb *k, int comp, const char *field) {
  const ClFieldDesc *f = kdb_field_desc(k, comp, field);
  return kdb_resolve(k, f ? f->loc.file : NULL, f ? f->loc.line : 0,
                     kdb_line_of(&k->field_line, comp, field));
}
static KLoc kdb_action_loc(Kdb *k, int comp, const ClActionDesc *a) {
  return kdb_resolve(k, a->loc.file, a->loc.line,
                     kdb_line_of(&k->action_line, comp, a->name));
}
static KLoc kdb_method_loc(Kdb *k, int comp, const char *method) {
  const ClCompDesc *desc = k->sim->comps[comp].desc;
  const ClMethodDesc *m = NULL;
  for (uint32_t i = 0; i < desc->n_methods; i++)
    if (strcmp(desc->methods[i].name, method) == 0) m = &desc->methods[i];
  return kdb_resolve(k, m ? m->loc.file : NULL, m ? m->loc.line : 0,
                     kdb_line_of(&k->method_line, comp, method));
}
/* Declaration location: leaf's own definition site
 * first (struct member definition), else owning
 * field/method definition. */
static KLoc kdb_decl_loc(Kdb *k, KLeaf *leaf) {
  KLoc fallback = !leaf->origin_iface
                      ? kdb_field_loc(k, leaf->comp, leaf->field)
                      : kdb_method_loc(k, (int)k->ifaces[leaf->iface].target.comp,
                                       k->ifaces[leaf->iface].target.method);
  if (leaf->loc_file && leaf->loc_line)
    return kdb_resolve(k, leaf->loc_file, leaf->loc_line, fallback.line);
  return fallback;
}
static int kdb_source_cmp(const void *a, const void *b) {
  const ClSourceFile *x = *(const ClSourceFile *const *)a;
  const ClSourceFile *y = *(const ClSourceFile *const *)b;
  return strcmp(x->path, y->path);
}
static void kdb_build_sources(Kdb *k) {
  KMap referenced;
  kmap_init(&referenced, &k->arena);
#define KDB_NOTE_LOC(loc)                                              \
  do {                                                                 \
    if ((loc).file) kmap_put(&referenced, (loc).file, 1);              \
  } while (0)
  for (uint32_t ci = 0; ci < k->sim->n_comps; ci++) {
    const ClCompDesc *desc = k->sim->comps[ci].desc;
    KDB_NOTE_LOC(desc->loc);
    for (uint32_t i = 0; i < desc->n_fields; i++) KDB_NOTE_LOC(desc->fields[i].loc);
    for (uint32_t i = 0; i < desc->n_caller_fields; i++)
      KDB_NOTE_LOC(desc->caller_fields[i].loc);
    for (uint32_t i = 0; i < desc->n_actions; i++) KDB_NOTE_LOC(desc->actions[i].loc);
    for (uint32_t i = 0; i < desc->n_methods; i++) KDB_NOTE_LOC(desc->methods[i].loc);
    for (uint32_t i = 0; i < desc->n_probes; i++) KDB_NOTE_LOC(desc->probes[i].loc);
  }
  for (uint32_t ni = 0; ni < k->n_nodes; ni++)
    for (uint32_t pos = 0; pos < k->nodes[ni].signals.n; pos++) {
      KLeaf *leaf = k->nodes[ni].signals.v[pos];
      if (leaf->loc_file) kmap_put(&referenced, leaf->loc_file, 1);
    }
#undef KDB_NOTE_LOC
  k->sources = kalloc(&k->arena,
                      (cl_n_source_files ? cl_n_source_files : 1) *
                          sizeof(ClSourceFile *));
  k->n_sources = 0;
  for (uint32_t i = 0; i < cl_n_source_files; i++) {
    int64_t found;
    if (kmap_get(&referenced, cl_source_files[i].path, &found))
      k->sources[k->n_sources++] = &cl_source_files[i];
  }
  if (k->n_sources > 1)
    qsort(k->sources, k->n_sources, sizeof(ClSourceFile *), kdb_source_cmp);
  kmap_init(&k->source_id, &k->arena);
  for (uint32_t i = 0; i < k->n_sources; i++)
    kmap_put(&k->source_id, k->sources[i]->path, i + 2);
}
static void kdb_derive_drivers(KDrivers *d) {
  Kdb *k = d->k;
  ClSim *sim = k->sim;
  /* actions */
  for (uint32_t ai = 0; ai < sim->n_actions; ai++) {
    int comp = sim->actions[ai].comp;
    const ClActionDesc *action =
        &sim->comps[comp].desc->actions[sim->actions[ai].action];
    KLoc line = kdb_action_loc(k, comp, action);
    int edge = strcmp(action->kind, "commit") == 0;
    KGidVec reads = kdb_read_gids(d, comp, action->summary,
                                  action->n_summary, 0, 0);
    d->mark_gen++;
    for (uint32_t i = 0; i < reads.n; i++) d->mark[reads.v[i]] = d->mark_gen;
    for (uint32_t i = 0; i < action->n_summary; i++) {
      const ClSummaryRef *call = &action->summary[i];
      if (call->kind != CL_SUM_CALL) continue;
      int ifaces[4096];
      int n_ifaces = kdb_resolve_calls(k, comp, call->field,
                                       call->elem_kind, call->elem,
                                       ifaces, 4096);
      for (int j = 0; j < n_ifaces; j++) {
        KGidVec parts[2];
        uint32_t n_parts = 0;
        if (call->form == CL_CALL_CALL || call->form == CL_CALL_TRY_CALL) {
          parts[n_parts++] = kdb_iface_leaves(d, ifaces[j], 3);
          parts[n_parts++] = kdb_iface_leaves(d, ifaces[j], 0);
        } else if (call->form == CL_CALL_RDY) {
          parts[n_parts++] = kdb_iface_leaves(d, ifaces[j], 0);
        } else if (call->form == CL_CALL_RESP_VALID) {
          parts[n_parts++] = kdb_iface_leaves(d, ifaces[j], 4);
        } else if (call->form == CL_CALL_RESP) {
          parts[n_parts++] = kdb_iface_leaves(d, ifaces[j], 4);
          parts[n_parts++] = kdb_iface_leaves(d, ifaces[j], 5);
        }
        for (uint32_t p = 0; p < n_parts; p++)
          kgid_push_unique(d, &reads, parts[p]);
      }
    }
    kdb_write_ops(d, comp, action->summary, action->n_summary, reads,
                  line, edge, 0, 0);
    for (uint32_t i = 0; i < action->n_summary; i++) {
      const ClSummaryRef *call = &action->summary[i];
      if (call->kind != CL_SUM_CALL) continue;
      if (call->form != CL_CALL_CALL && call->form != CL_CALL_TRY_CALL)
        continue;
      int ifaces[4096];
      int n_ifaces = kdb_resolve_calls(k, comp, call->field,
                                       call->elem_kind, call->elem,
                                       ifaces, 4096);
      for (int j = 0; j < n_ifaces; j++) {
        int ii = ifaces[j];
        KGidVec own = {0};
        kgid_push_unique(d, &own, kdb_iface_leaves(d, ii, 3));
        /* mark own via a fresh generation trick: rebuild
         * sources excluding own ret/rdy */
        d->mark_gen++;
        KGidVec ret = kdb_iface_leaves(d, ii, 3);
        KGidVec rdy = kdb_iface_leaves(d, ii, 0);
        for (uint32_t x = 0; x < ret.n; x++) d->mark[ret.v[x]] = d->mark_gen;
        for (uint32_t x = 0; x < rdy.n; x++) d->mark[rdy.v[x]] = d->mark_gen;
        KGidVec sources = {0};
        for (uint32_t x = 0; x < reads.n; x++)
          if (d->mark[reads.v[x]] != d->mark_gen)
            kgid_push(k, &sources, reads.v[x]);
        KGidVec driven = {0};
        KGidVec arg = kdb_iface_leaves(d, ii, 2);
        KGidVec callv = kdb_iface_leaves(d, ii, 1);
        for (uint32_t x = 0; x < arg.n; x++) kgid_push(k, &driven, arg.v[x]);
        for (uint32_t x = 0; x < callv.n; x++)
          kgid_push(k, &driven, callv.v[x]);
        kdb_add_drivers(d, driven, sources, line, 4, 0);
        if (k->ifaces[ii].md->latency) {
          d->mark_gen++;
          KGidVec rv = kdb_iface_leaves(d, ii, 4);
          KGidVec resp = kdb_iface_leaves(d, ii, 5);
          for (uint32_t x = 0; x < rv.n; x++) d->mark[rv.v[x]] = d->mark_gen;
          for (uint32_t x = 0; x < resp.n; x++)
            d->mark[resp.v[x]] = d->mark_gen;
          KGidVec resp_sources = {0};
          for (uint32_t x = 0; x < sources.n; x++)
            if (d->mark[sources.v[x]] != d->mark_gen)
              kgid_push(k, &resp_sources, sources.v[x]);
          KGidVec resp_driven = {0};
          for (uint32_t x = 0; x < rv.n; x++)
            kgid_push(k, &resp_driven, rv.v[x]);
          for (uint32_t x = 0; x < resp.n; x++)
            kgid_push(k, &resp_driven, resp.v[x]);
          kdb_add_drivers(d, resp_driven, resp_sources, line, 4, 0);
          free(resp_sources.v);
          free(resp_driven.v);
        }
        free(own.v);
        free(sources.v);
        free(driven.v);
      }
    }
    free(reads.v);
    if (getenv("RATCHET_KDB_DEBUG") && (ai % 20 == 0 || ai + 1 == sim->n_actions))
      fprintf(stderr, "kdb-debug: action %u/%u seen=%zu reads=%u\n",
              ai, sim->n_actions, d->seen.n, reads.n);
  }
  /* methods */
  for (uint32_t ci = 0; ci < sim->n_comps; ci++) {
    const ClCompDesc *desc = sim->comps[ci].desc;
    for (uint32_t mi = 0; mi < desc->n_methods; mi++) {
      const ClMethodDesc *method = &desc->methods[mi];
      KLoc line = kdb_method_loc(k, (int)ci, method->name);
      int any_iface = 0;
      for (uint32_t ii = 0; ii < k->n_ifaces; ii++) {
        Target *t = &k->ifaces[ii].target;
        if (t->comp != (int64_t)ci || strcmp(t->method, method->name) != 0)
          continue;
        any_iface = 1;
        int has_family = t->has_index;
        int64_t family = t->index;
        KGidVec reads = kdb_read_gids(d, (int)ci, method->summary,
                                      method->n_summary, has_family,
                                      family);
        d->mark_gen++;
        for (uint32_t x = 0; x < reads.n; x++)
          d->mark[reads.v[x]] = d->mark_gen;
        kgid_push_unique(d, &reads, kdb_iface_leaves(d, (int)ii, 2));
        kdb_write_ops(d, (int)ci, method->summary, method->n_summary,
                      reads, line, 0, has_family, family);
        kdb_add_drivers(d, kdb_iface_leaves(d, (int)ii, 3), reads, line,
                        4, 0);
        KGidVec rdy_sources = kdb_read_gids(
            d, (int)ci, method->guard_summary, method->n_guard_summary,
            has_family, family);
        d->mark_gen++;
        for (uint32_t x = 0; x < rdy_sources.n; x++)
          d->mark[rdy_sources.v[x]] = d->mark_gen;
        for (uint32_t i = 0; i < method->n_summary; i++) {
          const ClSummaryRef *r = &method->summary[i];
          if (r->kind != CL_SUM_SET_WRITES) continue;
          int freed = 0;
          for (uint32_t j = 0; j < method->n_summary; j++) {
            const ClSummaryRef *c = &method->summary[j];
            if (c->kind == CL_SUM_CONSUME_BEFORE_SET &&
                kdb_slot_overlaps(c, r))
              freed = 1;
          }
          if (freed) continue;
          const ClFieldDesc *f = kdb_field_desc(k, (int)ci, r->field);
          if (!f || strcmp(f->cls, "pending") != 0) continue;
          if (f->batch) {
            kgid_push_unique(d, &rdy_sources,
                             kdb_leaves_of(d, (int)ci, r->field,
                                           r->elem_kind, r->elem,
                                           KOP_CONTROL, has_family,
                                           family));
          } else {
            kgid_push_unique(d, &rdy_sources,
                             kdb_leaves_of(d, (int)ci, r->field,
                                           r->elem_kind, r->elem, KOP_VALID,
                                           has_family, family));
            kgid_push_unique(d, &rdy_sources,
                             kdb_leaves_of(d, (int)ci, r->field,
                                           r->elem_kind, r->elem,
                                           KOP_CONSUMED, has_family,
                                           family));
          }
        }
        kdb_add_drivers(d, kdb_iface_leaves(d, (int)ii, 0), rdy_sources,
                        line, 4, 0);
        free(reads.v);
        free(rdy_sources.v);
      }
      if (!any_iface) {
        KGidVec reads = kdb_read_gids(d, (int)ci, method->summary,
                                      method->n_summary, 0, 0);
        kdb_write_ops(d, (int)ci, method->summary, method->n_summary,
                      reads, line, 0, 0, 0);
        free(reads.v);
      }
    }
  }
  /* auto-commit + pending invalidation */
  for (uint32_t ci = 0; ci < sim->n_comps; ci++) {
    const ClCompDesc *desc = sim->comps[ci].desc;
    for (uint32_t fi = 0; fi < desc->n_fields; fi++) {
      const ClFieldDesc *f = &desc->fields[fi];
      KLoc line = kdb_field_loc(k, (int)ci, f->name);
      if (strcmp(f->cls, "next") == 0 && f->paired_state) {
        kdb_add_drivers(
            d,
            kdb_leaves_of(d, (int)ci, f->paired_state, CL_ELEM_WHOLE, 0,
                          KOP_ALL, 0, 0),
            kdb_leaves_of(d, (int)ci, f->name, CL_ELEM_WHOLE, 0, KOP_ALL,
                          0, 0),
            line, 2, 1);
      }
      if (strcmp(f->cls, "pending") == 0 && !f->batch) {
        kdb_add_drivers(
            d,
            kdb_leaves_of(d, (int)ci, f->name, CL_ELEM_WHOLE, 0, KOP_VALID,
                          0, 0),
            kdb_leaves_of(d, (int)ci, f->name, CL_ELEM_WHOLE, 0,
                          KOP_CONSUMED, 0, 0),
            line, kdb_field_driver_kind(k, (int)ci, f->name), 1);
      }
    }
  }
  /* constant sentinel */
  uint32_t first_instance_gid = UINT32_MAX;
  for (uint32_t ni = 0; ni < k->n_nodes; ni++)
    for (uint32_t pos = 0; pos < k->nodes[ni].signals.n; pos++) {
      uint32_t gid = k->nodes[ni].signals.v[pos]->gid;
      if (gid < first_instance_gid) first_instance_gid = gid;
    }
  if (first_instance_gid == UINT32_MAX) first_instance_gid = 0;
  for (uint32_t ni = 0; ni < k->n_nodes; ni++) {
    for (uint32_t pos = 0; pos < k->nodes[ni].signals.n; pos++) {
      KLeaf *leaf = k->nodes[ni].signals.v[pos];
      if (leaf->gid < first_instance_gid ||
          d->drivers[leaf->gid].n != 0)
        continue;
      KLoc line = kdb_decl_loc(k, leaf);
      KGidVec driven = {0}, sources = {0};
      kgid_push(k, &driven, leaf->gid);
      kgid_push(k, &sources, 0);
      /* gid 0 is the sentinel itself; add directly
       * (kdb_add_drivers would skip s==d only when the
       * driven leaf is gid 0, which is a definition
       * signal and never reaches here) */
      kdb_add_drivers(d, driven, sources, line, 0, 0);
      free(driven.v);
      free(sources.v);
    }
  }
}

/* ---- modules / encode / API ---- */
typedef struct {
  char *name;
  uint32_t parent;
  KLoc def_loc;
  KLeaf **signal_defs;
  uint32_t n_signal_defs;
  int is_instance;
  uint32_t *children;
  uint32_t n_children;
  uint32_t def_module;
  uint32_t *widths;
  uint32_t n_widths;
  uint32_t start_id;
} KModule;
typedef struct {
  char *name;
  uint32_t width;
  const char *const *literals;
  uint32_t n_literals;
  KLoc decl_loc;
} KEnumType;

static void kdb_signal_type(int32_t kind, int32_t *ty, int *is_signed) {
  switch (kind) {
    case 1: *ty = 4; *is_signed = 0; break;
    case 2: *ty = 3; *is_signed = 1; break;
    case 3: *ty = 12; *is_signed = 0; break;
    default: *ty = 3; *is_signed = 0; break;
  }
}
static char *kdb_sanitize(Kdb *k, const char *label) {
  char *out = kstrdup(&k->arena, label);
  for (char *p = out; *p; p++) {
    char c = *p;
    if (!((c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') ||
          (c >= '0' && c <= '9') || c == '_'))
      *p = '_';
  }
  return out;
}
static int kdb_target_cmp(const void *a, const void *b) {
  const Target *x = a, *y = b;
  if (x->comp != y->comp) return x->comp < y->comp ? -1 : 1;
  int c = strcmp(x->method, y->method);
  if (c) return c;
  int64_t xi = x->has_index ? x->index : -1;
  int64_t yi = y->has_index ? y->index : -1;
  return xi < yi ? -1 : xi > yi ? 1 : 0;
}
static void kdb_add_iface_leaf(Kdb *k, int iface, char **base,
                               uint32_t n_base, const ClTraceLeaf *tl,
                               int part, uint32_t direction) {
  char **path;
  uint32_t n_path;
  if (!tl || !tl->path || !tl->path[0]) {
    /* rdy/call/resp_valid, or a leaf with no sub-path:
     * path is base (+ fixed part name for the former). */
    if (tl) {
      path = base;
      n_path = n_base;
    } else {
      static const char *part_names[6] = {"rdy", "call", "arg", "ret",
                                          "resp_valid", "resp"};
      n_path = n_base + 1;
      path = kalloc(&k->arena, n_path * sizeof(char *));
      memcpy(path, base, n_base * sizeof(char *));
      path[n_base] = (char *)part_names[part];
    }
  } else {
    uint32_t n_leaf;
    char **segs = kdb_split(k, tl->path, &n_leaf);
    n_path = n_base + n_leaf;
    path = kalloc(&k->arena, n_path * sizeof(char *));
    memcpy(path, base, n_base * sizeof(char *));
    memcpy(path + n_base, segs, n_leaf * sizeof(char *));
  }
  KLeaf *leaf = kdb_new_leaf(k, path, n_path, tl ? tl->width : 1,
                             tl ? tl->kind : 1,
                             tl ? tl->enum_names : NULL,
                             tl ? tl->n_enum_names : 0);
  leaf->direction = direction;
  if (tl) {
    leaf->loc_file = tl->loc.file;
    leaf->loc_line = tl->loc.line;
  } else if (k->ifaces[iface].md) {
    leaf->loc_file = k->ifaces[iface].md->loc.file;
    leaf->loc_line = k->ifaces[iface].md->loc.line;
  }
  leaf->origin_iface = 1;
  leaf->iface = iface;
  leaf->part = part;
  int parent = kdb_ensure_node(k, path, n_path - 1);
  kdb_leaf_push(k, &k->nodes[parent].signals, leaf);
}

static void kdb_debug(const char *phase) {
  if (!getenv("RATCHET_KDB_DEBUG")) return;
  long rss_kb = 0;
  FILE *f = fopen("/proc/self/status", "r");
  if (f) {
    char line[256];
    while (fgets(line, sizeof line, f))
      if (sscanf(line, "VmRSS: %ld kB", &rss_kb) == 1) break;
    fclose(f);
  }
  fprintf(stderr, "kdb-debug: %s rss=%ldMB\n", phase, rss_kb / 1024);
}
static int32_t kdb_build_and_write(ClSim *sim, const char *project,
                                   const char *path, char *err,
                                   size_t err_len) {
  if (!sim->elaborated) {
    snprintf(err, err_len,
             "write_kdb before elaborate(); elaborate first so bindings "
             "are final");
    return 1;
  }
  if (!project) project = "design";
  Kdb k;
  memset(&k, 0, sizeof(k));
  k.sim = sim;
  kmap_init(&k.node_by_path, &k.arena);
  kmap_init(&k.field_line, &k.arena);
  kmap_init(&k.action_line, &k.arena);
  kmap_init(&k.method_line, &k.arena);

  /* component scope paths + duplicate disambiguation */
  k.comp_paths = kalloc(&k.arena,
                        (sim->n_comps ? sim->n_comps : 1) * sizeof(char **));
  k.comp_path_lens = kalloc(&k.arena, (sim->n_comps ? sim->n_comps : 1) *
                                          sizeof(uint32_t));
  for (uint32_t ci = 0; ci < sim->n_comps; ci++) {
    Comp *comp = &sim->comps[ci];
    const char *base = comp->name && comp->name[0] ? comp->name
                                                   : comp->desc->name;
    k.comp_paths[ci] = kdb_split(&k, base, &k.comp_path_lens[ci]);
  }
  for (uint32_t ci = 0; ci < sim->n_comps; ci++) {
    uint32_t count = 0, seen = 0;
    for (uint32_t j = 0; j < sim->n_comps; j++) {
      if (k.comp_path_lens[j] != k.comp_path_lens[ci]) continue;
      int same = 1;
      for (uint32_t x = 0; x < k.comp_path_lens[ci]; x++)
        if (strcmp(k.comp_paths[j][x], k.comp_paths[ci][x]) != 0) same = 0;
      if (same) {
        count++;
        if (j < ci) seen++;
      }
    }
    if (count > 1) {
      char *last = k.comp_paths[ci][k.comp_path_lens[ci] - 1];
      char *renamed = kalloc(&k.arena, strlen(last) + 16);
      sprintf(renamed, "%s_%u", last, seen);
      k.comp_paths[ci][k.comp_path_lens[ci] - 1] = renamed;
    }
  }
  kdb_build_listing(&k, project);
  kdb_debug("listing");

  /* scope tree: components, field leaves, interface leaves */
  for (uint32_t ci = 0; ci < sim->n_comps; ci++) {
    int node = kdb_ensure_node(&k, k.comp_paths[ci], k.comp_path_lens[ci]);
    k.nodes[node].comp = (int)ci;
  }
  for (uint32_t ci = 0; ci < sim->n_comps; ci++) {
    Comp *comp = &sim->comps[ci];
    for (uint32_t fi = 0; fi < comp->desc->n_fields; fi++) {
      const char *field_name = comp->desc->fields[fi].name;
      for (uint32_t si = 0; si < comp->desc->n_trace_fields; si++) {
        const ClTraceSection *sec = &comp->desc->trace_fields[si];
        if (strcmp(sec->name, field_name) != 0) continue;
        uint64_t *counts = kalloc(
            &k.arena, (sec->n_repeats ? sec->n_repeats : 1) * sizeof(uint64_t));
        for (uint32_t r = 0; r < sec->n_repeats; r++)
          counts[r] = sec->repeats[r].count >= 0
                          ? (uint64_t)sec->repeats[r].count
                          : rd64(comp->instance + sec->base_offset + 16);
        uint64_t indices[8] = {0};
        kdb_expand_section(&k, sec, counts, k.comp_paths[ci],
                           k.comp_path_lens[ci], (int)ci, field_name, 0,
                           indices);
      }
    }
  }
  /* interfaces: distinct bound targets, sorted */
  {
    uint8_t **cells = NULL;
    uint32_t n_cells = 0, cap_cells = 0;
#define KDB_ADD_CELL(cell)                                             \
  do {                                                                 \
    uint8_t *cell_ = (cell);                                           \
    if (cell_) {                                                       \
      int seen_ = 0;                                                   \
      for (uint32_t i_ = 0; i_ < n_cells; i_++)                        \
        if (cells[i_] == cell_) seen_ = 1;                             \
      if (!seen_) {                                                    \
        if (n_cells == cap_cells) {                                    \
          cap_cells = cap_cells ? cap_cells * 2 : 64;                  \
          cells = xrealloc(cells, cap_cells * sizeof(uint8_t *));      \
        }                                                              \
        cells[n_cells++] = cell_;                                      \
      }                                                                \
    }                                                                  \
  } while (0)
    for (uint32_t ci = 0; ci < sim->n_comps; ci++) {
      uint32_t n;
      CallerCell *cc = caller_field_cells(&sim->comps[ci], &n);
      for (uint32_t i = 0; i < n; i++) KDB_ADD_CELL(cc[i].cell);
      free(cc);
    }
    for (uint32_t i = 0; i < sim->n_externals; i++)
      KDB_ADD_CELL(sim->externals[i].cell);
#undef KDB_ADD_CELL
    Target *targets = NULL;
    uint32_t n_targets = 0, cap_targets = 0;
    for (uint32_t i = 0; i < n_cells; i++) {
      BindRecord *rec = find_bind_record(cells[i]);
      if (!rec) continue;
      int seen = 0;
      for (uint32_t j = 0; j < n_targets; j++)
        if (targets[j].comp == rec->target.comp &&
            strcmp(targets[j].method, rec->target.method) == 0 &&
            targets[j].has_index == rec->target.has_index &&
            (!targets[j].has_index || targets[j].index == rec->target.index))
          seen = 1;
      if (!seen) {
        if (n_targets == cap_targets) {
          cap_targets = cap_targets ? cap_targets * 2 : 64;
          targets = xrealloc(targets, cap_targets * sizeof(Target));
        }
        targets[n_targets++] = rec->target;
      }
    }
    if (n_targets > 1)
      qsort(targets, n_targets, sizeof(Target), kdb_target_cmp);
    k.ifaces = kalloc(&k.arena, (n_targets ? n_targets : 1) * sizeof(KIface));
    k.n_ifaces = n_targets;
    for (uint32_t ti = 0; ti < n_targets; ti++) {
      Target *target = &targets[ti];
      Comp *target_comp = &sim->comps[target->comp];
      const ClMethodDesc *md = NULL;
      for (uint32_t i = 0; i < target_comp->desc->n_methods; i++)
        if (strcmp(target_comp->desc->methods[i].name, target->method) == 0)
          md = &target_comp->desc->methods[i];
      k.ifaces[ti].target = *target;
      k.ifaces[ti].md = md;
      uint32_t n_base = k.comp_path_lens[target->comp] + 1;
      char **base = kalloc(&k.arena, n_base * sizeof(char *));
      memcpy(base, k.comp_paths[target->comp],
             k.comp_path_lens[target->comp] * sizeof(char *));
      if (target->has_index) {
        char *seg = kalloc(&k.arena, strlen(target->method) + 32);
        sprintf(seg, "%s[%lld]", target->method, (long long)target->index);
        base[n_base - 1] = seg;
      } else {
        base[n_base - 1] = (char *)target->method;
      }
      kdb_add_iface_leaf(&k, (int)ti, base, n_base, NULL, 0, 2);
      kdb_add_iface_leaf(&k, (int)ti, base, n_base, NULL, 1, 1);
      for (uint32_t i = 0; i < md->n_arg_leaves; i++)
        kdb_add_iface_leaf(&k, (int)ti, base, n_base, &md->arg_leaves[i], 2,
                           1);
      for (uint32_t i = 0; i < md->n_ret_leaves; i++)
        kdb_add_iface_leaf(&k, (int)ti, base, n_base, &md->ret_leaves[i], 3,
                           2);
      if (md->latency) {
        kdb_add_iface_leaf(&k, (int)ti, base, n_base, NULL, 4, 2);
        for (uint32_t i = 0; i < md->n_resp_leaves; i++)
          kdb_add_iface_leaf(&k, (int)ti, base, n_base, &md->resp_leaves[i],
                             5, 2);
      }
    }
    free(cells);
    free(targets);
  }

  kdb_build_sources(&k);
  kdb_debug("tree+ifaces");
  /* roots + preorder (entry -1 = synthetic TOP) */
  uint32_t n_roots = 0;
  for (uint32_t i = 0; i < k.n_nodes; i++)
    if (k.nodes[i].parent < 0) n_roots++;
  int synthetic_top = n_roots != 1;
  int *preorder = kalloc(&k.arena, (k.n_nodes + 1) * sizeof(int));
  uint32_t n_pre = 0;
  int *node_pre_pos = kalloc(&k.arena,
                             (k.n_nodes ? k.n_nodes : 1) * sizeof(int));
  for (uint32_t i = 0; i < k.n_nodes; i++) node_pre_pos[i] = -1;
  if (synthetic_top) preorder[n_pre++] = -1;
  {
    int *stack = kalloc(&k.arena, (k.n_nodes + 1) * sizeof(int));
    uint32_t n_stack = 0;
    for (uint32_t i = k.n_nodes; i-- > 0;)
      if (k.nodes[i].parent < 0) stack[n_stack++] = (int)i;
    while (n_stack) {
      int idx = stack[--n_stack];
      node_pre_pos[idx] = (int)n_pre;
      preorder[n_pre++] = idx;
      KNode *node = &k.nodes[idx];
      for (uint32_t i = node->n_children; i-- > 0;)
        stack[n_stack++] = node->children[i];
    }
  }

  /* enum types, deduplicated by (width, literals) */
  KMap enum_map;
  kmap_init(&enum_map, &k.arena);
  KEnumType *enum_types = NULL;
  uint32_t n_enum_types = 0, cap_enum_types = 0;
  for (uint32_t ni = 0; ni < k.n_nodes; ni++) {
    for (uint32_t pos = 0; pos < k.nodes[ni].signals.n; pos++) {
      KLeaf *leaf = k.nodes[ni].signals.v[pos];
      if (leaf->kind != 3) continue;
      Str key = {0};
      char num[32];
      snprintf(num, sizeof(num), "%u", leaf->width);
      str_puts(&key, num);
      for (uint32_t i = 0; i < leaf->n_enum_names; i++) {
        str_putc(&key, '\1');
        str_puts(&key, leaf->enum_names[i]);
      }
      int64_t found;
      if (!kmap_get(&enum_map, key.v ? key.v : "", &found)) {
        if (n_enum_types == cap_enum_types) {
          cap_enum_types = cap_enum_types ? cap_enum_types * 2 : 16;
          KEnumType *nv =
              kalloc(&k.arena, cap_enum_types * sizeof(KEnumType));
          if (enum_types)
            memcpy(nv, enum_types, n_enum_types * sizeof(KEnumType));
          enum_types = nv;
        }
        char *name = kalloc(&k.arena, 64);
        snprintf(name, 64, "__ratchet_enum_%u", n_enum_types);
        enum_types[n_enum_types].name = name;
        enum_types[n_enum_types].width = leaf->width;
        enum_types[n_enum_types].literals = leaf->enum_names;
        enum_types[n_enum_types].n_literals = leaf->n_enum_names;
        enum_types[n_enum_types].decl_loc = kdb_decl_loc(&k, leaf);
        kmap_put(&enum_map, key.v ? key.v : "", n_enum_types);
        n_enum_types++;
      }
      free(key.v);
    }
  }

  /* iface labels by scope path */
  KMap iface_label;
  kmap_init(&iface_label, &k.arena);
  char **iface_labels =
      kalloc(&k.arena, (k.n_ifaces ? k.n_ifaces : 1) * sizeof(char *));
  for (uint32_t ii = 0; ii < k.n_ifaces; ii++) {
    Target *t = &k.ifaces[ii].target;
    uint32_t n_scope = k.comp_path_lens[t->comp] + 1;
    char **scope = kalloc(&k.arena, n_scope * sizeof(char *));
    memcpy(scope, k.comp_paths[t->comp],
           k.comp_path_lens[t->comp] * sizeof(char *));
    if (t->has_index) {
      char *seg = kalloc(&k.arena, strlen(t->method) + 32);
      sprintf(seg, "%s[%lld]", t->method, (long long)t->index);
      scope[n_scope - 1] = seg;
    } else {
      scope[n_scope - 1] = (char *)t->method;
    }
    char *key = kdb_join_path(&k, scope, n_scope, '\1');
    const char *type_name = sim->comps[t->comp].desc->name;
    char *label = kalloc(&k.arena, strlen(type_name) + strlen(t->method) + 2);
    sprintf(label, "%s_%s", type_name, t->method);
    iface_labels[ii] = label;
    kmap_put(&iface_label, key, ii);
  }

  /* definition modules grouped by (label, shape) */
  KModule *modules = NULL;
  uint32_t n_modules = 0, cap_modules = 0;
#define KDB_NEW_MODULE()                                               \
  (n_modules == cap_modules                                            \
       ? (cap_modules = cap_modules ? cap_modules * 2 : 256,           \
          modules = ({                                                 \
            KModule *nv_ =                                             \
                kalloc(&k.arena, cap_modules * sizeof(KModule));       \
            if (modules)                                               \
              memcpy(nv_, modules, n_modules * sizeof(KModule));       \
            nv_;                                                       \
          }))                                                          \
       : modules,                                                      \
   &modules[n_modules++])
  KMap def_index, def_name_used;
  kmap_init(&def_index, &k.arena);
  kmap_init(&def_name_used, &k.arena);
  uint32_t *node_def = kalloc(&k.arena, (n_pre ? n_pre : 1) * sizeof(uint32_t));
  for (uint32_t pi = 0; pi < n_pre; pi++) {
    int entry = preorder[pi];
    const char *label;
    KLeaf **signals = NULL;
    uint32_t n_signals = 0;
    KLoc def_loc;
    char label_buf[1024];
    if (entry < 0) {
      label = "TOP";
      def_loc.file = 1;
      def_loc.line = 1;
    } else {
      KNode *node = &k.nodes[entry];
      if (node->comp >= 0) {
        label = sim->comps[node->comp].desc->name;
      } else {
        char *key = kdb_join_path(&k, node->path, node->n_path, '\1');
        int64_t ii;
        if (kmap_get(&iface_label, key, &ii)) {
          label = iface_labels[ii];
        } else {
          const char *seg = node->path[node->n_path - 1];
          const char *bracket = strchr(seg, '[');
          size_t n = bracket ? (size_t)(bracket - seg) : strlen(seg);
          if (n >= sizeof(label_buf)) n = sizeof(label_buf) - 1;
          memcpy(label_buf, seg, n);
          label_buf[n] = 0;
          label = label_buf;
        }
      }
      def_loc = node->comp >= 0
                    ? kdb_comp_loc(&k, node->comp)
                    : (node->signals.n
                           ? kdb_decl_loc(&k, node->signals.v[0])
                           : (KLoc){1, 1});
      signals = node->signals.v;
      n_signals = node->signals.n;
    }
    Str shape = {0};
    str_puts(&shape, label);
    for (uint32_t i = 0; i < n_signals; i++) {
      KLeaf *leaf = signals[i];
      int32_t ty;
      int is_signed;
      kdb_signal_type(leaf->kind, &ty, &is_signed);
      char num[96];
      str_putc(&shape, '\3');
      str_puts(&shape, leaf->path[leaf->n_path - 1]);
      KLoc dl = kdb_decl_loc(&k, leaf);
      snprintf(num, sizeof(num), "\1%u\1%d\1%d\1%u\1%u\1%u", leaf->width,
               ty, is_signed, leaf->direction, dl.file, dl.line);
      str_puts(&shape, num);
      for (uint32_t e = 0; e < leaf->n_enum_names; e++) {
        str_putc(&shape, '\2');
        str_puts(&shape, leaf->enum_names[e]);
      }
    }
    int64_t di;
    if (!kmap_get(&def_index, shape.v ? shape.v : "", &di)) {
      char *base = kalloc(&k.arena, strlen(label) + 16);
      sprintf(base, "work@%s", kdb_sanitize(&k, label));
      int64_t used = 0;
      kmap_get(&def_name_used, base, &used);
      kmap_put(&def_name_used, base, used + 1);
      di = n_modules;
      kmap_put(&def_index, shape.v ? shape.v : "", di);
      KModule *m = KDB_NEW_MODULE();
      if (used == 0) {
        m->name = base;
      } else {
        m->name = kalloc(&k.arena, strlen(base) + 24);
        sprintf(m->name, "%s_%lld", base, (long long)used);
      }
      m->def_loc = def_loc;
      m->signal_defs = signals;
      m->n_signal_defs = n_signals;
      m->n_widths = n_signals;
      m->widths = kalloc(&k.arena,
                         (n_signals ? n_signals : 1) * sizeof(uint32_t));
      for (uint32_t i = 0; i < n_signals; i++)
        m->widths[i] = signals[i]->width;
    }
    free(shape.v);
    node_def[pi] = (uint32_t)di;
  }
  uint32_t def_count = n_modules;

  /* instance modules + leaf gids */
  uint32_t gid_cursor = 0;
  for (uint32_t i = 0; i < def_count; i++) gid_cursor += modules[i].n_widths;
  uint32_t total_signals = gid_cursor;
  for (uint32_t pi = 0; pi < n_pre; pi++)
    if (preorder[pi] >= 0)
      total_signals += k.nodes[preorder[pi]].signals.n;
  kdb_gid_leaf = kalloc(&k.arena,
                        (total_signals ? total_signals : 1) * sizeof(KLeaf *));
  for (uint32_t pi = 0; pi < n_pre; pi++) {
    int entry = preorder[pi];
    KModule *m = KDB_NEW_MODULE();
    m->is_instance = 1;
    m->def_module = node_def[pi] + 1;
    if (entry < 0) {
      m->name = "TOP";
      m->parent = 0;
      m->def_loc.file = 1;
      m->def_loc.line = 1;
      m->n_children = n_roots;
      m->children = kalloc(&k.arena,
                           (n_roots ? n_roots : 1) * sizeof(uint32_t));
      uint32_t ci = 0;
      for (uint32_t i = 0; i < k.n_nodes; i++)
        if (k.nodes[i].parent < 0)
          m->children[ci++] = def_count + 1 + (uint32_t)node_pre_pos[i];
    } else {
      KNode *node = &k.nodes[entry];
      m->name = node->path[node->n_path - 1];
      m->parent = node->parent >= 0
                      ? def_count + 1 + (uint32_t)node_pre_pos[node->parent]
                      : (synthetic_top ? def_count + 1 : 0);
      m->def_loc = node->comp >= 0
                       ? kdb_comp_loc(&k, node->comp)
                       : (node->signals.n
                              ? kdb_decl_loc(&k, node->signals.v[0])
                              : (KLoc){1, 1});
      m->n_children = node->n_children;
      m->children = kalloc(&k.arena, (node->n_children ? node->n_children : 1) *
                                         sizeof(uint32_t));
      for (uint32_t i = 0; i < node->n_children; i++)
        m->children[i] =
            def_count + 1 + (uint32_t)node_pre_pos[node->children[i]];
      m->n_widths = node->signals.n;
      m->widths = kalloc(&k.arena,
                         (node->signals.n ? node->signals.n : 1) *
                             sizeof(uint32_t));
      for (uint32_t pos = 0; pos < node->signals.n; pos++) {
        KLeaf *leaf = node->signals.v[pos];
        m->widths[pos] = leaf->width;
        leaf->gid = gid_cursor + pos;
        kdb_gid_leaf[leaf->gid] = leaf;
      }
      gid_cursor += node->signals.n;
    }
  }
#undef KDB_NEW_MODULE
  uint32_t cursor = 0;
  for (uint32_t i = 0; i < n_modules; i++) {
    modules[i].start_id = cursor;
    cursor += modules[i].n_widths;
  }
  uint32_t top_module_id = def_count + 1;

  /* drivers */
  KDrivers d;
  memset(&d, 0, sizeof(d));
  d.k = &k;
  d.total = total_signals;
  d.drivers = kalloc(&k.arena,
                     (total_signals ? total_signals : 1) * sizeof(KDriverVec));
  d.seen.arena = &k.arena;
  d.mark = kalloc(&k.arena,
                  (total_signals ? total_signals : 1) * sizeof(uint32_t));
  kmap_init(&d.field_index, &k.arena);
  kmap_init(&d.iface_index, &k.arena);
  kmap_init(&d.leaves_cache, &k.arena);
  for (uint32_t ni = 0; ni < k.n_nodes; ni++) {
    for (uint32_t pos = 0; pos < k.nodes[ni].signals.n; pos++) {
      KLeaf *leaf = k.nodes[ni].signals.v[pos];
      char key[1024];
      if (!leaf->origin_iface) {
        snprintf(key, sizeof(key), "%d\1%s", leaf->comp, leaf->field);
        KGidVec *vec = kdb_index_vec(&d, &d.field_index, key, 1);
        kgid_push(&k, vec, leaf->gid);
      } else {
        snprintf(key, sizeof(key), "%d\1%d", leaf->iface, leaf->part);
        KGidVec *vec = kdb_index_vec(&d, &d.iface_index, key, 1);
        kgid_push(&k, vec, leaf->gid);
      }
    }
  }
  kdb_debug("modules");
  /* Driver derivation is field-level cartesian (same
   * as ratchet-kdb): Nova-scale designs reach billions
   * of driver pairs and cannot materialize a KDB in
   * memory. Count first (cheap; leaves are cached)
   * and fail honestly instead of OOM-killing the host.
   * RATCHET_KDB_MAX_DRIVER_PAIRS overrides the cap. */
  d.count_only = 1;
  kdb_derive_drivers(&d);
  d.count_only = 0;
  {
    const char *cap_env = getenv("RATCHET_KDB_MAX_DRIVER_PAIRS");
    uint64_t cap = cap_env ? strtoull(cap_env, NULL, 0) : 48000000ULL;
    if (cap && d.pairs > cap) {
      snprintf(err, err_len,
               "write_kdb: %llu field-level driver pairs exceeds cap %llu "
               "(KDB would be gigabytes; design too large for field-level "
               "driver tracing — set RATCHET_KDB_MAX_DRIVER_PAIRS to "
               "override, or skip KDB)",
               (unsigned long long)d.pairs, (unsigned long long)cap);
      for (uint32_t i = 0; i < d.n_index_vecs; i++) free(d.index_vecs[i].v);
      for (uint32_t i = 0; i < d.n_cache_vecs; i++) free(d.cache_vecs[i].v);
      free(k.listing.v);
      kdb_gid_leaf = NULL;
      karana_free(&k.arena);
      return 1;
    }
  }
  kdb_derive_drivers(&d);
  if (getenv("RATCHET_KDB_DEBUG")) {
    size_t total_drivers = 0;
    for (uint32_t i = 0; i < total_signals; i++) total_drivers += d.drivers[i].n;
    fprintf(stderr, "kdb-debug: drivers=%zu pairs=%llu seen=%zu/%zu signals=%u nodes=%u\n",
            total_drivers, (unsigned long long)d.pairs,
            d.seen.n, d.seen.cap, total_signals, k.n_nodes);
  }
  kdb_debug("drivers");

  /* Dedup/index state is dead after derivation;
   * release it before encoding (Nova-scale). */
  free(d.seen.keys);
  d.seen.keys = NULL;
  free(d.seen.overflow);
  d.seen.overflow = NULL;
  for (uint32_t i = 0; i < d.n_index_vecs; i++) free(d.index_vecs[i].v);
  for (uint32_t i = 0; i < d.n_cache_vecs; i++) free(d.cache_vecs[i].v);
  d.n_index_vecs = 0;
  d.n_cache_vecs = 0;

  /* encode payload (streamed to a temp file beside
   * the output; the container header needs the
   * payload size before the frame) */
  char *payload_tmp = kalloc(&k.arena, strlen(path) + 32);
  sprintf(payload_tmp, "%s.payload-tmp", path);
  FILE *payload_f = fopen(payload_tmp, "w+b");
  if (!payload_f) {
    snprintf(err, err_len, "write_kdb: cannot open temp %s", payload_tmp);
    for (uint32_t i = 0; i < total_signals; i++) free(d.drivers[i].v);
    free(k.listing.v);
    kdb_gid_leaf = NULL;
    karana_free(&k.arena);
    return 1;
  }
  KBuf kb = {0};
  kb.sink = payload_f;
  {
    char created[64];
    snprintf(created, sizeof(created), "%llds since epoch",
             (long long)time(NULL));
    KBuf header = {0};
    kbuf_str(&header, 1, "1.0");
    kbuf_str(&header, 2, project);
    kbuf_str(&header, 3, created);
    kbuf_msg(&kb, 1, &header);
    free(header.v);

    char *file_path = kalloc(&k.arena, strlen(project) + 32);
    sprintf(file_path, "%s.ratchet.txt", project);
    for (char *p = file_path; *p; p++)
      if (*p == '/') *p = '_';
    /* file 1 = fallback listing, then real model
     * source files with contents */
    for (uint32_t fi = 0; fi <= k.n_sources; fi++) {
      const char *path = fi == 0 ? file_path : k.sources[fi - 1]->path;
      const char *text = fi == 0 ? (k.listing.v ? k.listing.v : "")
                                 : k.sources[fi - 1]->content;
      size_t text_len = fi == 0 ? k.listing.n : strlen(text);
      uint32_t total_lines = 0;
      for (size_t i = 0; i < text_len; i++)
        if (text[i] == '\n') total_lines++;
      if (text_len && text[text_len - 1] != '\n') total_lines++;
      if (!total_lines) total_lines = 1;
      uint32_t *offsets = NULL;
      uint32_t n_offsets = 0, cap_offsets = 0;
#define KDB_PUSH_OFFSET(v)                                             \
  do {                                                                 \
    if (n_offsets == cap_offsets) {                                    \
      cap_offsets = cap_offsets ? cap_offsets * 2 : 16;                \
      offsets = xrealloc(offsets, cap_offsets * sizeof(uint32_t));     \
    }                                                                  \
    offsets[n_offsets++] = (v);                                        \
  } while (0)
      KDB_PUSH_OFFSET(0);
      uint32_t line_no = 1;
      for (size_t i = 0; i < text_len; i++) {
        if (text[i] == '\n') {
          line_no++;
          if ((line_no - 1) % 256 == 0 && line_no <= total_lines)
            KDB_PUSH_OFFSET((uint32_t)(i + 1));
        }
      }
#undef KDB_PUSH_OFFSET
      KBuf info = {0};
      kbuf_str(&info, 1, path);
      kbuf_u64(&info, 2, total_lines);
      kbuf_packed(&info, 3, offsets, n_offsets);
      kbuf_msg(&kb, 2, &info);
      free(info.v);
      free(offsets);
      KBuf content = {0};
      if (text_len) kbuf_bytes_raw(&content, 1, text, text_len);
      kbuf_msg(&kb, 3, &content);
      free(content.v);
    }
  }
  for (uint32_t mi = 0; mi < n_modules; mi++) {
    KModule *m = &modules[mi];
    KBuf mm = {0};
    kbuf_str(&mm, 1, m->name);
    kbuf_u64(&mm, 2, m->parent);
    KBuf defloc = {0};
    kbuf_u64(&defloc, 1, m->def_loc.file);
    kbuf_u64(&defloc, 2, m->def_loc.line);
    kbuf_u64(&defloc, 3, m->def_loc.line);
    kbuf_msg(&mm, 3, &defloc);
    free(defloc.v);
    for (uint32_t si = 0; si < m->n_signal_defs; si++) {
      KLeaf *leaf = m->signal_defs[si];
      int32_t ty;
      int is_signed;
      kdb_signal_type(leaf->kind, &ty, &is_signed);
      const char *type_name = "";
      if (leaf->kind == 3) {
        Str key = {0};
        char num[32];
        snprintf(num, sizeof(num), "%u", leaf->width);
        str_puts(&key, num);
        for (uint32_t e = 0; e < leaf->n_enum_names; e++) {
          str_putc(&key, '\1');
          str_puts(&key, leaf->enum_names[e]);
        }
        int64_t ei;
        if (kmap_get(&enum_map, key.v ? key.v : "", &ei))
          type_name = enum_types[ei].name;
        free(key.v);
      }
      KBuf s = {0};
      kbuf_str(&s, 2, leaf->path[leaf->n_path - 1]);
      kbuf_enum(&s, 3, ty);
      KBuf decl = {0};
      KLoc dl = kdb_decl_loc(&k, leaf);
      kbuf_u64(&decl, 1, dl.file);
      kbuf_u64(&decl, 2, dl.line);
      kbuf_msg(&s, 4, &decl);
      free(decl.v);
      kbuf_enum(&s, 5, (int32_t)leaf->direction);
      kbuf_str(&s, 6, type_name);
      kbuf_u64(&s, 10, leaf->width ? leaf->width - 1 : 0);
      kbuf_bool(&s, 13, is_signed);
      if (leaf->kind == 3) {
        for (uint32_t e = 0; e < leaf->n_enum_names; e++) {
          KBuf lit = {0};
          kbuf_str(&lit, 1, leaf->enum_names[e]);
          kbuf_u64(&lit, 2, e);
          kbuf_msg(&s, 12, &lit);
          free(lit.v);
        }
      }
      kbuf_msg(&mm, 4, &s);
      free(s.v);
    }
    kbuf_bool(&mm, 6, m->is_instance);
    kbuf_packed(&mm, 7, m->children, m->n_children);
    kbuf_u64(&mm, 8, m->def_module);
    kbuf_u64(&mm, 9, m->start_id);
    kbuf_msg(&kb, 4, &mm);
    free(mm.v);
  }
  {
    KBuf hier = {0};
    kbuf_u64(&hier, 1, top_module_id);
    uint32_t *ids = kalloc(&k.arena,
                           (n_modules ? n_modules : 1) * sizeof(uint32_t));
    for (uint32_t i = 0; i < n_modules; i++) ids[i] = i + 1;
    kbuf_packed(&hier, 2, ids, n_modules);
    kbuf_msg(&kb, 5, &hier);
    free(hier.v);
  }
  /* signal instances + driver pool (two passes, no
   * pool copy: Nova-scale driver sets are the bulk) */
  {
    size_t n_pool = 0;
    for (uint32_t mi = 0; mi < n_modules; mi++) {
      KModule *m = &modules[mi];
      for (uint32_t pos = 0; pos < m->n_widths; pos++) {
        KDriverVec *drv = &d.drivers[m->start_id + pos];
        uint32_t msb = m->widths[pos] ? m->widths[pos] - 1 : 0;
        uint32_t count = drv->n < 0xffff ? drv->n : 0xffff;
        kbuf_tag(&kb, 6, 2);
        kbuf_varint(&kb, k_field_len(msb) + k_field_len(mi + 1) +
                             k_field_len(n_pool) + k_field_len(count));
        kbuf_u64(&kb, 3, msb);
        kbuf_u64(&kb, 5, mi + 1);
        kbuf_u64(&kb, 6, n_pool);
        kbuf_u64(&kb, 7, count);
        n_pool += count;
      }
    }
    for (uint32_t mi = 0; mi < n_modules; mi++) {
      KModule *m = &modules[mi];
      for (uint32_t pos = 0; pos < m->n_widths; pos++) {
        KDriverVec *drv = &d.drivers[m->start_id + pos];
        uint32_t count = drv->n < 0xffff ? drv->n : 0xffff;
        for (uint32_t i = 0; i < count; i++) {
          KDriver *dr = &drv->v[i];
          kbuf_tag(&kb, 7, 2);
          kbuf_varint(&kb, k_field_len(dr->gid) + k_field_len(dr->line) +
                               k_field_len(dr->kind) + (dr->edge ? 2 : 0) +
                               k_field_len(dr->file));
          kbuf_u64(&kb, 1, dr->gid);
          kbuf_u64(&kb, 2, dr->line);
          kbuf_enum(&kb, 3, (int32_t)dr->kind);
          kbuf_bool(&kb, 4, dr->edge);
          /* tag 5 file_id extension (see ratchet-kdb) */
          kbuf_u64(&kb, 5, dr->file);
        }
      }
    }
  }
  for (uint32_t i = 0; i < n_enum_types; i++) {
    KEnumType *et = &enum_types[i];
    KBuf td = {0};
    kbuf_str(&td, 1, et->name);
    kbuf_enum(&td, 2, 12);
    kbuf_u64(&td, 3, et->decl_loc.file);
    kbuf_u64(&td, 4, et->decl_loc.line);
    kbuf_u64(&td, 5, et->decl_loc.line);
    for (uint32_t e = 0; e < et->n_literals; e++) {
      KBuf lit = {0};
      kbuf_str(&lit, 1, et->literals[e]);
      kbuf_u64(&lit, 2, e);
      kbuf_msg(&td, 7, &lit);
      free(lit.v);
    }
    kbuf_msg(&kb, 8, &td);
    free(td.v);
  }

  /* container: CWDK + u32 LE size + raw-block zstd
   * frame, streamed (no second payload copy) */
  int32_t rc = kb.sink_err ? 1 : 0;
  if (rc) snprintf(err, err_len, "write_kdb: short write to temp %s",
                   payload_tmp);
  fflush(payload_f);
  rewind(payload_f);
  FILE *f = rc ? NULL : fopen(path, "wb");
  if (!f) {
    if (!rc) {
      snprintf(err, err_len, "write_kdb: cannot open %s", path);
      rc = 1;
    }
  } else {
    uint32_t payload_size = (uint32_t)kb.n;
    uint8_t head[21];
    memcpy(head, "CWDK", 4);
    head[4] = (uint8_t)payload_size;
    head[5] = (uint8_t)(payload_size >> 8);
    head[6] = (uint8_t)(payload_size >> 16);
    head[7] = (uint8_t)(payload_size >> 24);
    size_t size = kb.n;
    int fcs_flag, fcs_len;
    if (size < 256) { fcs_flag = 0; fcs_len = 1; }
    else if (size <= 65791) { fcs_flag = 1; fcs_len = 2; }
    else if (size <= 0xffffffffULL) { fcs_flag = 2; fcs_len = 4; }
    else { fcs_flag = 3; fcs_len = 8; }
    head[8] = 0x28; head[9] = 0xb5; head[10] = 0x2f; head[11] = 0xfd;
    head[12] = (uint8_t)((fcs_flag << 6) | (1 << 5));
    uint64_t fcs = fcs_flag == 1 ? size - 256 : size;
    for (int i = 0; i < fcs_len; i++) {
      head[13 + i] = (uint8_t)(fcs & 0xff);
      fcs >>= 8;
    }
    if (fwrite(head, 1, 13 + fcs_len, f) != (size_t)(13 + fcs_len))
      rc = 1;
    if (size == 0) {
      uint8_t empty_block[3] = {1, 0, 0};
      if (fwrite(empty_block, 1, 3, f) != 3) rc = 1;
    } else {
      const size_t MAX_BLOCK = 128 * 1024;
      uint8_t *block = xmalloc(MAX_BLOCK);
      for (size_t off = 0; off < size && rc == 0; off += MAX_BLOCK) {
        size_t n = size - off < MAX_BLOCK ? size - off : MAX_BLOCK;
        uint32_t block_header =
            (uint32_t)((off + n >= size ? 1 : 0) | (n << 3));
        uint8_t bh[3] = {(uint8_t)block_header,
                         (uint8_t)(block_header >> 8),
                         (uint8_t)(block_header >> 16)};
        if (fread(block, 1, n, payload_f) != n ||
            fwrite(bh, 1, 3, f) != 3 || fwrite(block, 1, n, f) != n)
          rc = 1;
      }
      free(block);
    }
    if (rc) snprintf(err, err_len, "write_kdb: short write to %s", path);
    if (fclose(f) != 0 && rc == 0) {
      snprintf(err, err_len, "write_kdb: cannot close %s", path);
      rc = 1;
    }
  }
  fclose(payload_f);
  remove(payload_tmp);
  free(kb.v);
  /* driver vecs are realloc-backed (index/cache/seen
   * were released before encoding) */
  for (uint32_t i = 0; i < total_signals; i++) free(d.drivers[i].v);
  for (uint32_t i = 0; i < d.n_index_vecs; i++) free(d.index_vecs[i].v);
  for (uint32_t i = 0; i < d.n_cache_vecs; i++) free(d.cache_vecs[i].v);
  free(d.seen.keys);
  free(d.seen.overflow);
  free(k.listing.v);
  kdb_gid_leaf = NULL;
  karana_free(&k.arena);
  return rc;
}

/* Write the KDB design database for an elaborated Sim
 * (hierarchy + signal/driver tracing for WHAT, the
 * companion to the FST trace). Call after elaboration,
 * typically before ticking; `project` names the design
 * in the header/listing (e.g. "soc_tb"). Returns 0 on
 * success, nonzero with `err` filled otherwise. */
int32_t cl_sim_write_kdb(ClSim *sim, const char *project, const char *path,
                         char *err, size_t err_len) {
  return kdb_build_and_write(sim, project, path, err, err_len);
}
