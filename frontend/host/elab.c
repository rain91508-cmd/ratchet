/* Elaboration core, C port of elab.mjs (batch 13b).
 * Error strings verbatim from the Rust core. All
 * scratch allocation goes through a per-call arena;
 * only the output order/node names outlive the call. */
#include "elab.h"

#include <setjmp.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ---- arena ---- */
typedef struct ArenaBlock {
  struct ArenaBlock *next;
  size_t used, cap;
  char data[];
} ArenaBlock;
typedef struct {
  ArenaBlock *head;
} Arena;

static void *arena_alloc(Arena *a, size_t n) {
  n = (n + 15) & ~(size_t)15;
  if (!a->head || a->head->used + n > a->head->cap) {
    size_t cap = n > (1 << 20) ? n : (1 << 20);
    ArenaBlock *blk = malloc(sizeof(ArenaBlock) + cap);
    if (!blk) abort();
    blk->next = a->head;
    blk->used = 0;
    blk->cap = cap;
    a->head = blk;
  }
  void *p = a->head->data + a->head->used;
  a->head->used += n;
  memset(p, 0, n);
  return p;
}
static void arena_free(Arena *a) {
  while (a->head) {
    ArenaBlock *next = a->head->next;
    free(a->head);
    a->head = next;
  }
}
static char *arena_strdup(Arena *a, const char *s) {
  size_t n = strlen(s) + 1;
  char *p = arena_alloc(a, n);
  memcpy(p, s, n);
  return p;
}
static char *arena_printf(Arena *a, const char *fmt, ...) {
  va_list ap;
  va_start(ap, fmt);
  va_list ap2;
  va_copy(ap2, ap);
  int n = vsnprintf(NULL, 0, fmt, ap);
  va_end(ap);
  char *p = arena_alloc(a, (size_t)n + 1);
  vsnprintf(p, (size_t)n + 1, fmt, ap2);
  va_end(ap2);
  return p;
}

/* ---- vectors over the arena ---- */
#define VEC(T)                                                         \
  struct {                                                             \
    T *v;                                                              \
    uint32_t n, cap;                                                   \
  }
#define VEC_PUSH(a, vec, item)                                         \
  do {                                                                 \
    if ((vec)->n == (vec)->cap) {                                      \
      uint32_t ncap = (vec)->cap ? (vec)->cap * 2 : 8;                 \
      void *nv = arena_alloc((a), ncap * sizeof(*(vec)->v));           \
      if ((vec)->v)                                                    \
        memcpy(nv, (vec)->v, (vec)->n * sizeof(*(vec)->v));            \
      (vec)->v = nv;                                                   \
      (vec)->cap = ncap;                                               \
    }                                                                  \
    (vec)->v[(vec)->n++] = (item);                                     \
  } while (0)

/* ---- error ---- */
typedef struct {
  Arena arena;
  jmp_buf jb;
  char *err;
  size_t err_len;
} ElabCtx;

static void errf(ElabCtx *c, const char *fmt, ...)
    __attribute__((format(printf, 2, 3), noreturn));
static void errf(ElabCtx *c, const char *fmt, ...) {
  va_list ap;
  va_start(ap, fmt);
  vsnprintf(c->err, c->err_len, fmt, ap);
  va_end(ap);
  longjmp(c->jb, 1);
}

static int streq(const char *a, const char *b) {
  return a && b && strcmp(a, b) == 0;
}

static const char *class_display(const char *cls) {
  if (streq(cls, "state")) return "#[state]";
  if (streq(cls, "pending")) return "#[pending]";
  if (streq(cls, "next")) return "#[next]";
  if (streq(cls, "caller")) return "#[caller]";
  if (streq(cls, "probe")) return "#[probe]";
  if (streq(cls, "ghost")) return "#[ghost]";
  if (streq(cls, "latency")) return "#[latency]";
  return "plain";
}

/* ---- resolved summary ---- */
typedef struct {
  int comp;
  const char *field;
  int64_t elem;
  int has_elem;
} SlotKey;
typedef struct {
  int comp;
  const char *field;
} CompField;

typedef VEC(SlotKey) SlotVec;
typedef VEC(CompField) CompFieldVec;

typedef struct {
  SlotVec valid_tests, peeks, consumed_tests, control_tests;
  SlotVec set_writes, consume_writes, payload_writes;
  SlotVec next_writes, next_reads, next_takes;
  CompFieldVec state_reads, state_writes, plain_writes;
  SlotVec consume_before_set, helper_mut;
} RSum;

static void rsum_extend(ElabCtx *c, RSum *dst, const RSum *o) {
  SlotVec *dslots[] = {&dst->valid_tests, &dst->peeks,
                       &dst->consumed_tests, &dst->control_tests,
                       &dst->set_writes, &dst->consume_writes,
                       &dst->payload_writes, &dst->next_writes,
                       &dst->next_reads, &dst->next_takes,
                       &dst->consume_before_set, &dst->helper_mut};
  const SlotVec *oslots[] = {&o->valid_tests, &o->peeks,
                             &o->consumed_tests, &o->control_tests,
                             &o->set_writes, &o->consume_writes,
                             &o->payload_writes, &o->next_writes,
                             &o->next_reads, &o->next_takes,
                             &o->consume_before_set, &o->helper_mut};
  for (int k = 0; k < 12; k++)
    for (uint32_t i = 0; i < oslots[k]->n; i++)
      VEC_PUSH(&c->arena, dslots[k], oslots[k]->v[i]);
  CompFieldVec *dcf[] = {&dst->state_reads, &dst->state_writes,
                         &dst->plain_writes};
  const CompFieldVec *ocf[] = {&o->state_reads, &o->state_writes,
                               &o->plain_writes};
  for (int k = 0; k < 3; k++)
    for (uint32_t i = 0; i < ocf[k]->n; i++)
      VEC_PUSH(&c->arena, dcf[k], ocf[k]->v[i]);
}

static int slot_overlaps(SlotKey a, SlotKey b) {
  return a.comp == b.comp && streq(a.field, b.field) &&
         (!a.has_elem || !b.has_elem || a.elem == b.elem);
}

/* op codes for slotTouches */
enum { OP_SET, OP_CONSUME, OP_PAYLOAD, OP_VALID, OP_PEEK, OP_CONSUMED,
       OP_CONTROL };
static const char *op_name(int op) {
  switch (op) {
    case OP_SET: return "set";
    case OP_CONSUME: return "consume";
    case OP_PAYLOAD: return "payload-write";
    case OP_VALID: return "valid-test";
    case OP_PEEK: return "peek";
    case OP_CONSUMED: return "consumed-test";
    default: return "len-test";
  }
}
typedef struct {
  SlotKey slot;
  int op;
} Touch;
typedef VEC(Touch) TouchVec;

static TouchVec slot_touches(ElabCtx *c, const RSum *r) {
  TouchVec out = {0};
  const struct {
    const SlotVec *vec;
    int op;
  } parts[] = {{&r->set_writes, OP_SET},
               {&r->consume_writes, OP_CONSUME},
               {&r->payload_writes, OP_PAYLOAD},
               {&r->valid_tests, OP_VALID},
               {&r->peeks, OP_PEEK},
               {&r->consumed_tests, OP_CONSUMED},
               {&r->control_tests, OP_CONTROL}};
  for (int k = 0; k < 7; k++)
    for (uint32_t i = 0; i < parts[k].vec->n; i++) {
      Touch t = {parts[k].vec->v[i], parts[k].op};
      VEC_PUSH(&c->arena, &out, t);
    }
  return out;
}

static int observable(int a, int b, int is_batch) {
  if (a == OP_SET || b == OP_SET) return 1;
  int lo = a < b ? a : b, hi = a < b ? b : a;
  /* pairs from elab.mjs observable() */
  if (lo == OP_CONSUME && hi == OP_PAYLOAD) return 1;
  if (lo == OP_CONSUME && hi == OP_CONSUMED) return 1;
  if (lo == OP_CONSUME && hi == OP_CONTROL) return 1;
  if (lo == OP_PAYLOAD && hi == OP_PEEK) return 1;
  if (lo == OP_PAYLOAD && hi == OP_PAYLOAD) return 1;
  if (lo == OP_CONSUME && hi == OP_PEEK) return is_batch;
  return 0;
}

/* ---- input helpers ---- */
static const ElabField *field_info(const ElabInput *in, int comp,
                                   const char *field) {
  const ElabComp *c = &in->comps[comp];
  for (uint32_t i = 0; i < c->n_fields; i++)
    if (streq(c->fields[i].name, field)) return &c->fields[i];
  return NULL;
}
static const char *field_class(const ElabInput *in, int comp,
                               const char *field) {
  const ElabField *f = field_info(in, comp, field);
  return f ? f->cls : NULL;
}
static int field_is_batch(const ElabInput *in, int comp,
                          const char *field) {
  const ElabField *f = field_info(in, comp, field);
  return f && f->batch;
}
static char *slot_display(ElabCtx *c, const ElabInput *in, SlotKey k) {
  if (k.has_elem)
    return arena_printf(&c->arena, "%s.%s[%lld]", in->comps[k.comp].name,
                        k.field, (long long)k.elem);
  return arena_printf(&c->arena, "%s.%s", in->comps[k.comp].name, k.field);
}

/* Summary refs of one kind, in order. */
typedef VEC(const ClSummaryRef *) RefVec;
static RefVec refs_of_kind(ElabCtx *c, const ClSummaryRef *refs,
                           uint32_t n, int kind) {
  RefVec out = {0};
  for (uint32_t i = 0; i < n; i++)
    if (refs[i].kind == kind) VEC_PUSH(&c->arena, &out, &refs[i]);
  return out;
}
static uint32_t count_kind(const ClSummaryRef *refs, uint32_t n, int kind) {
  uint32_t k = 0;
  for (uint32_t i = 0; i < n; i++)
    if (refs[i].kind == kind) k++;
  return k;
}

static SlotKey resolve_ref(int comp, const ClSummaryRef *r,
                           int64_t family_index, int has_family) {
  SlotKey k = {comp, r->field, 0, 0};
  if (r->elem_kind == CL_ELEM_FAMILY) {
    k.elem = family_index;
    k.has_elem = has_family;
  } else if (r->elem_kind == CL_ELEM_INDEX) {
    k.elem = r->elem;
    k.has_elem = 1;
  }
  return k;
}

/* ---- contract check ---- */
static void check_contract(ElabCtx *c, const ClContract *info,
                           const char *display,
                           const ClSummaryRef *summary, uint32_t n_summary,
                           const char *vis) {
  const char *bound_vis = NULL;
  for (uint32_t i = 0; i < info->n_bound; i++)
    if (streq(info->bound_keys[i], "vis")) bound_vis = info->bound_vals[i];
  if (streq(bound_vis, "pipe") && streq(vis, "bypass")) {
    errf(c,
         "bind: %s summary exceeds %s contract (vis=bypass, contract "
         "allows pipe) (\xc2\xa7" "3 API/impl)",
         display, info->interface_name);
  }
  uint32_t reads = count_kind(summary, n_summary, CL_SUM_VALID_TESTS) +
                   count_kind(summary, n_summary, CL_SUM_PEEKS) +
                   count_kind(summary, n_summary, CL_SUM_CONSUMED_TESTS) +
                   count_kind(summary, n_summary, CL_SUM_CONTROL_TESTS) +
                   count_kind(summary, n_summary, CL_SUM_GETS) +
                   count_kind(summary, n_summary, CL_SUM_FIELD_READS);
  uint32_t writes = count_kind(summary, n_summary, CL_SUM_SET_WRITES) +
                    count_kind(summary, n_summary, CL_SUM_CONSUME_WRITES) +
                    count_kind(summary, n_summary, CL_SUM_PAYLOAD_WRITES) +
                    count_kind(summary, n_summary, CL_SUM_FIELD_WRITES);
  const struct {
    const char *what;
    uint32_t got;
    const char *key;
  } parts[] = {
      {"set-writes", count_kind(summary, n_summary, CL_SUM_SET_WRITES), "sets"},
      {"consume-writes", count_kind(summary, n_summary, CL_SUM_CONSUME_WRITES), "consumes"},
      {"payload-writes", count_kind(summary, n_summary, CL_SUM_PAYLOAD_WRITES), "payload"},
      {"valid-tests", count_kind(summary, n_summary, CL_SUM_VALID_TESTS), "valid"},
      {"peeks", count_kind(summary, n_summary, CL_SUM_PEEKS), "peeks"},
      {"consumed-tests", count_kind(summary, n_summary, CL_SUM_CONSUMED_TESTS), "consumed"},
      {"control-tests", count_kind(summary, n_summary, CL_SUM_CONTROL_TESTS), "control"},
      {"batch-pushes", count_kind(summary, n_summary, CL_SUM_BATCH_PUSHES), "pushes"},
      {"gets", count_kind(summary, n_summary, CL_SUM_GETS), "gets"},
      {"takes", count_kind(summary, n_summary, CL_SUM_TAKES), "takes"},
      {"field-reads", count_kind(summary, n_summary, CL_SUM_FIELD_READS), "field_reads"},
      {"field-writes", count_kind(summary, n_summary, CL_SUM_FIELD_WRITES), "field_writes"},
      {"calls", count_kind(summary, n_summary, CL_SUM_CALL), "calls"},
      {"reads", reads, "reads"},
      {"writes", writes, "writes"},
  };
  for (int k = 0; k < 15; k++) {
    const char *raw = NULL;
    for (uint32_t i = 0; i < info->n_bound; i++)
      if (streq(info->bound_keys[i], parts[k].key)) raw = info->bound_vals[i];
    if (!raw) continue;
    /* /^\s*\d+\s*$/ */
    const char *p = raw;
    while (*p == ' ' || *p == '\t' || *p == '\n' || *p == '\r') p++;
    if (!(*p >= '0' && *p <= '9')) continue;
    long max = strtol(p, (char **)&p, 10);
    while (*p == ' ' || *p == '\t' || *p == '\n' || *p == '\r') p++;
    if (*p) continue;
    if ((long)parts[k].got > max) {
      errf(c,
           "bind: %s summary exceeds %s.%s contract (%s=%u, contract "
           "allows %ld) (\xc2\xa7" "3 API/impl)",
           display, info->interface_name, info->method, parts[k].what,
           parts[k].got, max);
    }
  }
}

/* ---- resolve ---- */
static const char *class_of(ElabCtx *c, const ElabInput *in, int comp,
                            const char *field, const char *ctx) {
  const char *cls = field_class(in, comp, field);
  if (!cls)
    errf(c, "%s: access to unknown field `%s` of %s", ctx, field,
         in->comps[comp].name);
  return cls;
}

static RSum resolve(ElabCtx *c, const ElabInput *in, int comp,
                    const ClSummaryRef *s, uint32_t n_s,
                    int64_t family_index, int has_family,
                    const char *ctx) {
  RSum out;
  memset(&out, 0, sizeof(out));
  /* Interface-only access backstop. */
  {
    typedef struct {
      const char *field;
      int control;
    } TouchName;
    VEC(TouchName) touches = {0};
    const int touch_kinds[] = {
        CL_SUM_VALID_TESTS, CL_SUM_PEEKS, CL_SUM_CONSUMED_TESTS,
        CL_SUM_BATCH_PUSHES, CL_SUM_SET_WRITES, CL_SUM_CONSUME_WRITES,
        CL_SUM_PAYLOAD_WRITES, CL_SUM_TAKES, CL_SUM_GETS,
        CL_SUM_HELPER_WRITES, CL_SUM_HELPER_MUT_FIELDS,
        CL_SUM_CONSUME_BEFORE_SET};
    for (int k = 0; k < 12; k++) {
      RefVec refs = refs_of_kind(c, s, n_s, touch_kinds[k]);
      for (uint32_t i = 0; i < refs.n; i++) {
        const char *field = refs.v[i]->field;
        int seen = 0;
        for (uint32_t j = 0; j < touches.n; j++)
          if (streq(touches.v[j].field, field) && !touches.v[j].control)
            seen = 1;
        if (!seen) {
          TouchName t = {field, 0};
          VEC_PUSH(&c->arena, &touches, t);
        }
      }
    }
    {
      RefVec refs = refs_of_kind(c, s, n_s, CL_SUM_CONTROL_TESTS);
      for (uint32_t i = 0; i < refs.n; i++) {
        const char *field = refs.v[i]->field;
        int seen = 0;
        for (uint32_t j = 0; j < touches.n; j++)
          if (streq(touches.v[j].field, field) && touches.v[j].control)
            seen = 1;
        if (!seen) {
          TouchName t = {field, 1};
          VEC_PUSH(&c->arena, &touches, t);
        }
      }
    }
    const int str_kinds[] = {CL_SUM_FIELD_READS, CL_SUM_FIELD_WRITES,
                             CL_SUM_HELPER_MUT, CL_SUM_HELPER_REF,
                             CL_SUM_CONST_READS};
    for (int k = 0; k < 5; k++) {
      RefVec refs = refs_of_kind(c, s, n_s, str_kinds[k]);
      for (uint32_t i = 0; i < refs.n; i++) {
        const char *field = refs.v[i]->field;
        int seen = 0;
        for (uint32_t j = 0; j < touches.n; j++)
          if (streq(touches.v[j].field, field) && !touches.v[j].control)
            seen = 1;
        if (!seen) {
          TouchName t = {field, 0};
          VEC_PUSH(&c->arena, &touches, t);
        }
      }
    }
    for (uint32_t i = 0; i < touches.n; i++) {
      const char *field = touches.v[i].field;
      const ElabField *info = field_info(in, comp, field);
      if (!info) continue;
      if (info->handle) {
        errf(c,
             "%s: interface-only access (\xc2\xa7" "3): action touches "
             "subcomponent handle field `%s` of %s directly; a component "
             "reaches subcomponents only through a #[caller] interface "
             "(call/try_call/rdy) \xe2\x80\x94 for observability add a "
             "query #[callee] on the child and call it through a caller "
             "field, or read the child from testbench code via borrow()",
             ctx, field, in->comps[comp].name);
      }
      if (streq(info->cls, "probe")) {
        errf(c,
             "%s: probe layers (\xc2\xa7" "1): checked code touches "
             "#[probe] field `%s` of %s; probes are observation only and "
             "never feed design logic \xe2\x80\x94 read the sampled value "
             "from testbench code via Sim::probe::<T>(...) "
             "ProbeHandle::sample()",
             ctx, field, in->comps[comp].name);
      }
      if (streq(info->cls, "caller") && !touches.v[i].control) {
        errf(c,
             "%s: interface-only access (\xc2\xa7" "3): action touches "
             "#[caller] field `%s` of %s other than through "
             "call/try_call/rdy (or a caller-array shape read); the "
             "caller interface itself is construct-time wiring, not "
             "action data",
             ctx, field, in->comps[comp].name);
      }
    }
  }

#define EACH(kind)                                                     \
  for (RefVec refs_ = refs_of_kind(c, s, n_s, (kind)), *refs_p = &refs_; \
       refs_p; refs_p = NULL)                                          \
    for (uint32_t ri = 0; ri < refs_.n; ri++)                          \
      for (const ClSummaryRef *r = refs_.v[ri]; r; r = NULL)
#define KEY resolve_ref(comp, r, family_index, has_family)
#define CLS class_of(c, in, comp, r->field, ctx)

  EACH(CL_SUM_SET_WRITES) {
    const char *cls = CLS;
    if (streq(cls, "pending")) VEC_PUSH(&c->arena, &out.set_writes, KEY);
    else if (streq(cls, "next")) VEC_PUSH(&c->arena, &out.next_writes, KEY);
    else if (streq(cls, "state")) {
      CompField cf = {comp, r->field};
      VEC_PUSH(&c->arena, &out.state_writes, cf);
    } else
      errf(c, "%s: set() on %s field `%s`", ctx, class_display(cls),
           r->field);
  }
  EACH(CL_SUM_CONSUME_WRITES) {
    const char *cls = CLS;
    if (streq(cls, "pending"))
      VEC_PUSH(&c->arena, &out.consume_writes, KEY);
    else
      errf(c,
           "%s: consume() on %s field `%s` (only #[pending] slots are "
           "consumed)",
           ctx, class_display(cls), r->field);
  }
  EACH(CL_SUM_PAYLOAD_WRITES) {
    const char *cls = CLS;
    if (streq(cls, "pending"))
      VEC_PUSH(&c->arena, &out.payload_writes, KEY);
    else
      errf(c, "%s: peek_mut() on %s field `%s`", ctx, class_display(cls),
           r->field);
  }
  EACH(CL_SUM_VALID_TESTS) {
    const char *cls = CLS;
    if (streq(cls, "pending")) VEC_PUSH(&c->arena, &out.valid_tests, KEY);
    else if (streq(cls, "next")) VEC_PUSH(&c->arena, &out.next_reads, KEY);
    else
      errf(c, "%s: valid() on %s field `%s`", ctx, class_display(cls),
           r->field);
  }
  EACH(CL_SUM_PEEKS) {
    const char *cls = CLS;
    if (streq(cls, "pending")) VEC_PUSH(&c->arena, &out.peeks, KEY);
    else if (streq(cls, "next")) VEC_PUSH(&c->arena, &out.next_reads, KEY);
    else
      errf(c, "%s: peek() on %s field `%s`", ctx, class_display(cls),
           r->field);
  }
  EACH(CL_SUM_CONSUMED_TESTS) {
    const char *cls = CLS;
    if (streq(cls, "pending"))
      VEC_PUSH(&c->arena, &out.consumed_tests, KEY);
    else
      errf(c, "%s: consumed() on %s field `%s`", ctx, class_display(cls),
           r->field);
  }
  EACH(CL_SUM_CONTROL_TESTS) {
    const char *cls = CLS;
    if (streq(cls, "pending"))
      VEC_PUSH(&c->arena, &out.control_tests, KEY);
    else if (streq(cls, "next"))
      VEC_PUSH(&c->arena, &out.next_reads, KEY);
    else if (streq(cls, "state") || streq(cls, "latency")) {
      CompField cf = {comp, r->field};
      VEC_PUSH(&c->arena, &out.state_reads, cf);
    } else if (streq(cls, "caller") || streq(cls, "plain")) {
      /* shape */
    } else if (streq(cls, "probe")) {
      errf(c,
           "%s: probe layers (\xc2\xa7" "1): control read of #[probe] "
           "field `%s`; probes are observation only",
           ctx, r->field);
    } else if (streq(cls, "ghost")) {
      errf(c,
           "%s: Tier 2 ghost state: control read of #[ghost] field `%s` "
           "in model code; ghost state is formal-only history, readable "
           "in contracts/invariants/sva! and the test harness",
           ctx, r->field);
    }
  }
  EACH(CL_SUM_TAKES) {
    const char *cls = CLS;
    if (streq(cls, "next")) VEC_PUSH(&c->arena, &out.next_takes, KEY);
    else
      errf(c,
           "%s: take() on %s field `%s` (only #[next] fields are taken)",
           ctx, class_display(cls), r->field);
  }
  EACH(CL_SUM_GETS) {
    const char *cls = CLS;
    if (streq(cls, "state")) {
      CompField cf = {comp, r->field};
      VEC_PUSH(&c->arena, &out.state_reads, cf);
    } else if (streq(cls, "plain")) {
      /* const read */
    } else
      errf(c, "%s: get() on %s field `%s`", ctx, class_display(cls),
           r->field);
  }
  EACH(CL_SUM_CONST_READS) {
    const char *cls = CLS;
    if (!streq(cls, "plain")) {
      errf(c,
           "%s: const read `self.cfg_%s()` names %s field `%s`; "
           "Const<T> is minted only from plain (config) fields, const "
           "generics, and literals (spec \xc2\xa7" "1) \xe2\x80\x94 a %s "
           "field holds simulation-time data and cannot be an "
           "elaboration constant",
           ctx, r->field, class_display(cls), r->field,
           class_display(cls));
    }
  }
  /* wholeRead for field_reads and helper_ref */
  const int whole_kinds[] = {CL_SUM_FIELD_READS, CL_SUM_HELPER_REF};
  for (int wk = 0; wk < 2; wk++) {
    RefVec refs = refs_of_kind(c, s, n_s, whole_kinds[wk]);
    for (uint32_t i = 0; i < refs.n; i++) {
      const char *f = refs.v[i]->field;
      const char *cls = class_of(c, in, comp, f, ctx);
      if (streq(cls, "state") || streq(cls, "latency")) {
        CompField cf = {comp, f};
        VEC_PUSH(&c->arena, &out.state_reads, cf);
      } else if (streq(cls, "pending")) {
        SlotKey k = {comp, f, 0, 0};
        VEC_PUSH(&c->arena, &out.valid_tests, k);
        VEC_PUSH(&c->arena, &out.peeks, k);
        VEC_PUSH(&c->arena, &out.consumed_tests, k);
      } else if (streq(cls, "next")) {
        SlotKey k = {comp, f, 0, 0};
        VEC_PUSH(&c->arena, &out.next_reads, k);
      } else if (streq(cls, "caller") || streq(cls, "plain")) {
        /* non-touching */
      } else if (streq(cls, "probe")) {
        errf(c,
             "%s: probe layers (\xc2\xa7" "1): read of #[probe] field "
             "`%s` in checked code; probes are observation only and "
             "never feed design logic",
             ctx, f);
      } else if (streq(cls, "ghost")) {
        errf(c,
             "%s: Tier 2 ghost state: read of #[ghost] field `%s` in "
             "model code; ghost state is formal-only history and must "
             "not feed design logic (readable in contracts/invariants/"
             "sva! and the test harness)",
             ctx, f);
      }
    }
    if (wk == 0) {
      /* field_writes between field_reads and helper_ref,
       * matching elab.mjs order */
      RefVec wrefs = refs_of_kind(c, s, n_s, CL_SUM_FIELD_WRITES);
      for (uint32_t i = 0; i < wrefs.n; i++) {
        const char *f = wrefs.v[i]->field;
        const char *cls = class_of(c, in, comp, f, ctx);
        if (streq(cls, "state") || streq(cls, "latency")) {
          CompField cf = {comp, f};
          VEC_PUSH(&c->arena, &out.state_writes, cf);
        } else if (streq(cls, "next")) {
          SlotKey k = {comp, f, 0, 0};
          VEC_PUSH(&c->arena, &out.next_writes, k);
        } else if (streq(cls, "pending")) {
          errf(c, "%s: direct assignment to #[pending] field `%s`; use set()",
               ctx, f);
        } else if (streq(cls, "caller")) {
          errf(c,
               "%s: assignment to #[caller] field `%s` outside construct",
               ctx, f);
        } else if (streq(cls, "plain")) {
          CompField cf = {comp, f};
          VEC_PUSH(&c->arena, &out.plain_writes, cf);
        } else if (streq(cls, "probe")) {
          errf(c,
               "%s: probe layers (\xc2\xa7" "1): assignment to #[probe] "
               "field `%s`; probe values are computed by the declared "
               "expr, sampled end-of-tick",
               ctx, f);
        } else if (streq(cls, "ghost")) {
          errf(c,
               "%s: Tier 2 ghost state: direct assignment to #[ghost] "
               "field `%s`; ghost fields are written only through "
               "ghost!(self.%s = ..)",
               ctx, f, f);
        }
      }
    }
  }
  EACH(CL_SUM_HELPER_MUT) {
    const char *f = r->field;
    const char *cls = CLS;
    if (streq(cls, "state") || streq(cls, "latency")) {
      CompField cf = {comp, f};
      VEC_PUSH(&c->arena, &out.state_reads, cf);
      VEC_PUSH(&c->arena, &out.state_writes, cf);
    } else if (streq(cls, "pending")) {
      SlotKey k = {comp, f, 0, 0};
      VEC_PUSH(&c->arena, &out.valid_tests, k);
      VEC_PUSH(&c->arena, &out.peeks, k);
      VEC_PUSH(&c->arena, &out.consumed_tests, k);
      VEC_PUSH(&c->arena, &out.set_writes, k);
      VEC_PUSH(&c->arena, &out.consume_writes, k);
      VEC_PUSH(&c->arena, &out.payload_writes, k);
    } else if (streq(cls, "next")) {
      SlotKey k = {comp, f, 0, 0};
      VEC_PUSH(&c->arena, &out.next_reads, k);
      VEC_PUSH(&c->arena, &out.next_writes, k);
      VEC_PUSH(&c->arena, &out.next_takes, k);
    } else if (streq(cls, "caller") || streq(cls, "plain")) {
      CompField cf = {comp, f};
      VEC_PUSH(&c->arena, &out.plain_writes, cf);
    } else if (streq(cls, "probe")) {
      errf(c,
           "%s: probe layers (\xc2\xa7" "1): &mut helper reference to "
           "#[probe] field `%s` in checked code; probes are observation "
           "only",
           ctx, f);
    } else if (streq(cls, "ghost")) {
      errf(c,
           "%s: Tier 2 ghost state: &mut helper reference to #[ghost] "
           "field `%s` in model code; ghost fields are written only "
           "through ghost!(..)",
           ctx, f);
    }
  }
  EACH(CL_SUM_HELPER_WRITES) {
    const char *cls = CLS;
    if (streq(cls, "state") || streq(cls, "latency")) {
      CompField cf = {comp, r->field};
      VEC_PUSH(&c->arena, &out.state_reads, cf);
      VEC_PUSH(&c->arena, &out.state_writes, cf);
    } else if (streq(cls, "pending")) {
      VEC_PUSH(&c->arena, &out.set_writes, KEY);
      VEC_PUSH(&c->arena, &out.consume_writes, KEY);
    } else if (streq(cls, "next")) {
      VEC_PUSH(&c->arena, &out.next_writes, KEY);
    } else if (streq(cls, "caller")) {
      errf(c, "%s: &mut helper write to #[caller] field `%s`", ctx,
           r->field);
    } else if (streq(cls, "plain")) {
      CompField cf = {comp, r->field};
      VEC_PUSH(&c->arena, &out.plain_writes, cf);
    } else if (streq(cls, "probe")) {
      errf(c,
           "%s: probe layers (\xc2\xa7" "1): &mut helper write to "
           "#[probe] field `%s` in checked code; probes are observation "
           "only",
           ctx, r->field);
    } else if (streq(cls, "ghost")) {
      errf(c,
           "%s: Tier 2 ghost state: &mut helper write to #[ghost] field "
           "`%s` in model code; ghost fields are written only through "
           "ghost!(..)",
           ctx, r->field);
    }
  }
  EACH(CL_SUM_HELPER_MUT_FIELDS) {
    (void)CLS;
    VEC_PUSH(&c->arena, &out.helper_mut, KEY);
  }
  EACH(CL_SUM_HELPER_MUT) {
    SlotKey k = {comp, r->field, 0, 0};
    VEC_PUSH(&c->arena, &out.helper_mut, k);
  }
  EACH(CL_SUM_CONSUME_BEFORE_SET) {
    VEC_PUSH(&c->arena, &out.consume_before_set, KEY);
  }
#undef EACH
#undef KEY
#undef CLS
  return out;
}

enum { PHASE_CALLEE, PHASE_ONCE, PHASE_COMMIT };
static void phase_check(ElabCtx *c, const ElabInput *in, int phase,
                        const ClSummaryRef *s, uint32_t n_s,
                        const RSum *r, const char *ctx) {
  for (uint32_t i = 0; i < r->helper_mut.n; i++) {
    SlotKey k = r->helper_mut.v[i];
    const char *cls = field_class(in, k.comp, k.field);
    int writable = phase == PHASE_CALLEE
                       ? streq(cls, "pending")
                       : phase == PHASE_ONCE
                             ? (streq(cls, "pending") || streq(cls, "next"))
                             : (streq(cls, "state") || streq(cls, "pending"));
    if (!writable) {
      const char *phase_name = phase == PHASE_CALLEE ? "#[callee]"
                               : phase == PHASE_ONCE ? "#[once]"
                                                     : "#[commit]";
      errf(c,
           "%s: phase violation (\xc2\xa7" "2): &mut helper argument "
           "names a field not writable in the %s phase: `%s`",
           ctx, phase_name, k.field);
    }
  }
  uint32_t n_calls = count_kind(s, n_s, CL_SUM_CALL);
  if (phase == PHASE_CALLEE) {
    if (n_calls)
      errf(c,
           "%s: phase violation (\xc2\xa7" "2): #[callee] bodies make "
           "no interface calls",
           ctx);
    for (uint32_t i = 0; i < r->state_writes.n; i++) {
      CompField cf = r->state_writes.v[i];
      if (!streq(field_class(in, cf.comp, cf.field), "latency"))
        errf(c,
             "%s: phase violation (\xc2\xa7" "2): #[callee] may not "
             "write #[state] field `%s`",
             ctx, cf.field);
    }
    if (r->next_writes.n)
      errf(c,
           "%s: phase violation (\xc2\xa7" "2): #[callee] may not write "
           "#[next] field `%s`",
           ctx, r->next_writes.v[0].field);
    if (r->next_takes.n)
      errf(c,
           "%s: phase violation (\xc2\xa7" "2): #[callee] may not take "
           "#[next] field `%s`",
           ctx, r->next_takes.v[0].field);
    if (r->plain_writes.n)
      errf(c,
           "%s: phase violation (\xc2\xa7" "2): #[callee] may not write "
           "plain field `%s`",
           ctx, r->plain_writes.v[0].field);
  } else if (phase == PHASE_ONCE) {
    if (r->state_writes.n)
      errf(c,
           "%s: phase violation (\xc2\xa7" "2): #[once] may not write "
           "#[state] field (state changes in #[commit] / via #[next]) "
           "`%s`",
           ctx, r->state_writes.v[0].field);
    if (r->plain_writes.n)
      errf(c,
           "%s: phase violation (\xc2\xa7" "2): #[once] may not write "
           "plain field `%s`",
           ctx, r->plain_writes.v[0].field);
  } else {
    if (n_calls)
      errf(c,
           "%s: phase violation (\xc2\xa7" "2): #[commit] has no "
           "caller interfaces to call",
           ctx);
    if (r->set_writes.n)
      errf(c,
           "%s: phase violation (\xc2\xa7" "2): #[commit] may only "
           "consume #[pending] slots / drain batches, not set/push `%s`",
           ctx, r->set_writes.v[0].field);
    if (r->payload_writes.n)
      errf(c,
           "%s: phase violation (\xc2\xa7" "2): #[commit] may only "
           "consume #[pending] slots, not payload-write `%s`",
           ctx, r->payload_writes.v[0].field);
    if (r->next_writes.n)
      errf(c,
           "%s: phase violation (\xc2\xa7" "2): #[commit] may not write "
           "#[next] field `%s`",
           ctx, r->next_writes.v[0].field);
    if (r->next_takes.n)
      errf(c,
           "%s: phase violation (\xc2\xa7" "2): #[commit] may not take "
           "#[next] field `%s`",
           ctx, r->next_takes.v[0].field);
    if (r->plain_writes.n)
      errf(c,
           "%s: phase violation (\xc2\xa7" "2): #[commit] may not write "
           "plain field `%s`",
           ctx, r->plain_writes.v[0].field);
  }
}

/* ---- method instances ---- */
typedef struct {
  ElabTarget target;
  RSum rsum;
  RSum guard_rsum;
  const char *vis;
  char *display;
  int has_latency;
} Inst;
typedef VEC(Inst) InstVec;
typedef VEC(ElabTarget) TargetVec;

static int target_eq(ElabTarget a, ElabTarget b) {
  return a.sim == b.sim && a.comp == b.comp &&
         streq(a.method, b.method) && a.has_index == b.has_index &&
         (!a.has_index || a.index == b.index);
}
static Inst *inst_of(InstVec *insts, ElabTarget t) {
  for (uint32_t i = 0; i < insts->n; i++)
    if (target_eq(insts->v[i].target, t)) return &insts->v[i];
  return NULL;
}

static RSum rdy_reads(ElabCtx *c, const ElabInput *in, const Inst *inst) {
  RSum out;
  memset(&out, 0, sizeof(out));
  for (uint32_t i = 0; i < inst->guard_rsum.valid_tests.n; i++)
    VEC_PUSH(&c->arena, &out.valid_tests, inst->guard_rsum.valid_tests.v[i]);
  for (uint32_t i = 0; i < inst->guard_rsum.consumed_tests.n; i++)
    VEC_PUSH(&c->arena, &out.consumed_tests,
             inst->guard_rsum.consumed_tests.v[i]);
  for (uint32_t i = 0; i < inst->guard_rsum.control_tests.n; i++)
    VEC_PUSH(&c->arena, &out.control_tests,
             inst->guard_rsum.control_tests.v[i]);
  for (uint32_t i = 0; i < inst->guard_rsum.state_reads.n; i++)
    VEC_PUSH(&c->arena, &out.state_reads, inst->guard_rsum.state_reads.v[i]);
  for (uint32_t i = 0; i < inst->rsum.set_writes.n; i++) {
    SlotKey s = inst->rsum.set_writes.v[i];
    int skip = 0;
    for (uint32_t j = 0; j < inst->rsum.consume_before_set.n; j++)
      if (slot_overlaps(inst->rsum.consume_before_set.v[j], s)) skip = 1;
    if (skip) continue;
    if (field_is_batch(in, s.comp, s.field)) {
      VEC_PUSH(&c->arena, &out.control_tests, s);
    } else {
      VEC_PUSH(&c->arena, &out.valid_tests, s);
      VEC_PUSH(&c->arena, &out.consumed_tests, s);
    }
  }
  return out;
}

static char *action_display(ElabCtx *c, const ElabInput *in, uint32_t ai) {
  return arena_printf(&c->arena, "%s.%s",
                      in->comps[in->actions[ai].comp].name,
                      in->actions[ai].name);
}

static void declared_check(ElabCtx *c, const Inst *inst,
                           const ClDeclaredSummary *declared,
                           int with_reads) {
  const struct {
    const char *what;
    const SlotVec *derived;
    const char *const *decl;
    uint32_t n_decl;
  } parts[] = {
      {"set-write", &inst->rsum.set_writes, declared->set_writes,
       declared->n_set_writes},
      {"consume-write", &inst->rsum.consume_writes,
       declared->consume_writes, declared->n_consume_writes},
      {"payload-write", &inst->rsum.payload_writes,
       declared->payload_writes, declared->n_payload_writes},
  };
  for (int k = 0; k < 3; k++) {
    for (uint32_t i = 0; i < parts[k].derived->n; i++) {
      const char *field = parts[k].derived->v[i].field;
      int found = 0;
      for (uint32_t j = 0; j < parts[k].n_decl; j++)
        if (streq(parts[k].decl[j], field)) found = 1;
      if (!found)
        errf(c,
             "bind check failed: declared interface summary for %s does "
             "not cover derived %s of field `%s` (declared must be a "
             "superset of derived, \xc2\xa7" "3)",
             inst->display, parts[k].what, field);
    }
  }
  if (!with_reads) return;
  const SlotVec *reads[] = {&inst->rsum.valid_tests, &inst->rsum.peeks,
                            &inst->rsum.consumed_tests,
                            &inst->rsum.control_tests};
  for (int k = 0; k < 4; k++) {
    for (uint32_t i = 0; i < reads[k]->n; i++) {
      const char *field = reads[k]->v[i].field;
      int found = 0;
      for (uint32_t j = 0; j < declared->n_reads; j++)
        if (streq(declared->reads[j], field)) found = 1;
      if (!found)
        errf(c,
             "bind check failed: declared interface summary for %s does "
             "not cover derived read of field `%s` (declared must be a "
             "superset of derived, \xc2\xa7" "3)",
             inst->display, field);
    }
  }
}

int cl_elaborate(const ElabInput *in, ElabOutput *out, char *err,
                 size_t err_len) {
  ElabCtx ctx;
  memset(&ctx, 0, sizeof(ctx));
  ctx.err = err;
  ctx.err_len = err_len;
  if (err_len) err[0] = 0;
  ElabCtx *c = &ctx;
  if (setjmp(ctx.jb)) {
    arena_free(&ctx.arena);
    return 1;
  }

  /* registration identity */
  for (uint32_t ci = 0; ci < in->n_comps; ci++) {
    const ElabComp *comp = &in->comps[ci];
    for (uint32_t fi = 0; fi < comp->n_fields; fi++) {
      const ElabField *f = &comp->fields[fi];
      for (uint32_t ei = 0; ei < f->n_embedded; ei++) {
        const ElabEmbedded *e = &f->embedded[ei];
        if (e->kind == 1) {
          errf(c,
               "%s.%s embeds component `%s` by value: registration is "
               "explicit, so the embedded instance would never tick; "
               "add it with sim.add(...) and reach it through interfaces",
               comp->name, f->name, e->ty);
        } else if (e->sim != in->sim_id || e->comp < 0 ||
                   e->comp >= (int64_t)in->n_comps) {
          errf(c,
               "%s.%s holds a handle to a component registered in a "
               "different Sim (not registered in this Sim); add the "
               "component to this Sim and store that handle",
               comp->name, f->name);
        }
      }
    }
  }
  for (uint32_t i = 0; i < in->n_caller_fields; i++) {
    const ElabCallerField *cf = &in->caller_fields[i];
    if (!cf->has_target) continue;
    const ElabTarget *t = &cf->target;
    if (t->sim != in->sim_id) {
      errf(c,
           "#[caller] field %s.%s is bound to method `%s` on a "
           "component registered in a different Sim (not registered in "
           "this Sim); add the target component to this Sim and bind to "
           "its handle",
           in->comps[cf->comp].name, cf->name, t->method);
    }
    if (t->comp < 0 || t->comp >= (int64_t)in->n_comps) {
      errf(c,
           "#[caller] field %s.%s is bound to method `%s` on "
           "unregistered component id %lld",
           in->comps[cf->comp].name, cf->name, t->method,
           (long long)t->comp);
    }
  }

  /* synth closure */
  {
    char *child_of_synth = arena_alloc(&c->arena, in->n_comps ? in->n_comps : 1);
    for (uint32_t ci = 0; ci < in->n_comps; ci++) {
      const ElabComp *comp = &in->comps[ci];
      if (!streq(comp->synth, "synth")) continue;
      for (uint32_t fi = 0; fi < comp->n_fields; fi++)
        for (uint32_t ei = 0; ei < comp->fields[fi].n_embedded; ei++) {
          const ElabEmbedded *e = &comp->fields[fi].embedded[ei];
          if (e->kind == 0 && e->comp >= 0 && e->comp < (int64_t)in->n_comps)
            child_of_synth[e->comp] = 1;
        }
    }
    char *visited = arena_alloc(&c->arena, in->n_comps ? in->n_comps : 1);
    /* iterative DFS mirroring the recursive walk order:
     * error path strings only matter on failure. */
    typedef struct {
      int comp;
      char *path;
      uint32_t next_field, next_emb;
    } Frame;
    for (int pass = 0; pass < 2; pass++) {
      for (uint32_t root = 0; root < in->n_comps; root++) {
        if (!streq(in->comps[root].synth, "synth")) continue;
        if (pass == 0 && child_of_synth[root]) continue;
        if (pass == 1 && visited[root]) continue;
        VEC(Frame) stack = {0};
        Frame fr = {(int)root, arena_strdup(&c->arena, in->comps[root].name),
                    0, 0};
        VEC_PUSH(&c->arena, &stack, fr);
        visited[root] = 1;
        while (stack.n) {
          Frame *top = &stack.v[stack.n - 1];
          const ElabComp *comp = &in->comps[top->comp];
          int advanced = 0;
          while (top->next_field < comp->n_fields && !advanced) {
            const ElabField *f = &comp->fields[top->next_field];
            while (top->next_emb < f->n_embedded) {
              const ElabEmbedded *e = &f->embedded[top->next_emb++];
              if (e->kind != 0) continue;
              const ElabComp *child = &in->comps[e->comp];
              char *child_path = arena_printf(
                  &c->arena, "%s.%s -> %s", top->path, f->name, child->name);
              if (streq(child->synth, "synth")) {
                if (!visited[e->comp]) {
                  visited[e->comp] = 1;
                  Frame nf = {(int)e->comp, child_path, 0, 0};
                  VEC_PUSH(&c->arena, &stack, nf);
                  advanced = 1;
                }
              } else if (streq(child->synth, "blackbox")) {
                /* leaf */
              } else {
                errf(c,
                     "synth closure (D1): %s is not marked "
                     "#[cl_component(synth)] or "
                     "#[cl_component(blackbox)]; a synth component's "
                     "children must be in the synthesizable subset or "
                     "declared blackbox \xe2\x80\x94 mark %s synth, "
                     "declare it blackbox, or move it outside the synth "
                     "hierarchy (a caller interface bound to it would be "
                     "an external interface, not a child)",
                     child_path, child->name);
              }
              if (advanced) break;
            }
            if (top->next_emb >= f->n_embedded) {
              top->next_field++;
              top->next_emb = 0;
            }
          }
          if (!advanced && top->next_field >= comp->n_fields) stack.n--;
        }
      }
    }
  }

  /* bindings: caller_fields must all be bound */
  for (uint32_t i = 0; i < in->n_caller_fields; i++) {
    const ElabCallerField *cf = &in->caller_fields[i];
    if (!cf->has_target) {
      if (cf->has_elem)
        errf(c,
             "unbound #[caller] field %s.%s[%lld]: every caller "
             "interface must be bound before elaboration",
             in->comps[cf->comp].name, cf->name, (long long)cf->elem);
      else
        errf(c,
             "unbound #[caller] field %s.%s: every caller interface "
             "must be bound before elaboration",
             in->comps[cf->comp].name, cf->name);
    }
  }
  /* binding lookup helper data: caller_fields array itself */
  /* method instances */
  TargetVec inst_targets = {0};
  for (uint32_t i = 0; i < in->n_caller_fields; i++) {
    ElabTarget t = in->caller_fields[i].target;
    int seen = 0;
    for (uint32_t j = 0; j < inst_targets.n; j++)
      if (target_eq(inst_targets.v[j], t)) seen = 1;
    if (!seen) VEC_PUSH(&c->arena, &inst_targets, t);
  }
  for (uint32_t i = 0; i < in->n_externals; i++) {
    ElabTarget t = in->externals[i];
    int seen = 0;
    for (uint32_t j = 0; j < inst_targets.n; j++)
      if (target_eq(inst_targets.v[j], t)) seen = 1;
    if (!seen) VEC_PUSH(&c->arena, &inst_targets, t);
  }
  for (uint32_t i = 0; i < in->n_methods; i++) {
    const ElabMethod *m = &in->methods[i];
    if (m->family) continue;
    ElabTarget t = {in->sim_id, m->comp, m->name, 0, 0};
    int seen = 0;
    for (uint32_t j = 0; j < inst_targets.n; j++)
      if (target_eq(inst_targets.v[j], t)) seen = 1;
    if (!seen) VEC_PUSH(&c->arena, &inst_targets, t);
  }
  InstVec insts = {0};
  for (uint32_t ti = 0; ti < inst_targets.n; ti++) {
    ElabTarget t = inst_targets.v[ti];
    const ElabMethod *def = NULL;
    for (uint32_t i = 0; i < in->n_methods; i++)
      if (in->methods[i].comp == t.comp &&
          streq(in->methods[i].name, t.method))
        def = &in->methods[i];
    if (!def)
      errf(c,
           "bound target %s.%s is not a #[callee] method of that "
           "component",
           in->comps[t.comp].name, t.method);
    if (def->family && !t.has_index)
      errf(c,
           "indexed callee family %s.%s bound without a bind-time index",
           in->comps[t.comp].name, t.method);
    if (!def->family && t.has_index)
      errf(c,
           "%s.%s is not an indexed family but was bound with an index",
           in->comps[t.comp].name, t.method);
    char *display = t.has_index
                        ? arena_printf(&c->arena, "%s.%s[%lld]",
                                       in->comps[t.comp].name, t.method,
                                       (long long)t.index)
                        : arena_printf(&c->arena, "%s.%s",
                                       in->comps[t.comp].name, t.method);
    Inst inst;
    memset(&inst, 0, sizeof(inst));
    inst.target = t;
    inst.display = display;
    inst.vis = def->vis;
    inst.has_latency = def->has_latency;
    inst.rsum = resolve(c, in, (int)t.comp, def->summary, def->n_summary,
                        t.index, t.has_index, display);
    phase_check(c, in, PHASE_CALLEE, def->summary, def->n_summary,
                &inst.rsum, display);
    inst.guard_rsum = resolve(c, in, (int)t.comp, def->guard, def->n_guard,
                              t.index, t.has_index, display);
    if (inst.guard_rsum.peeks.n) {
      errf(c,
           "%s: explicit guard may test pending validity/consumed and "
           "batch occupancy (len()/is_empty()/is_full()) but never "
           "payload values or batch entries (\xc2\xa7" "3); guard "
           "peeks %s",
           display, slot_display(c, in, inst.guard_rsum.peeks.v[0]));
    }
    if (count_kind(def->guard, def->n_guard, CL_SUM_CALL)) {
      errf(c,
           "%s: explicit guard must be a pure test over #[state], "
           "pending validity/consumed, and batch occupancy (\xc2\xa7"
           "3); guards make no interface calls, not even rdy() through "
           "a #[caller] field",
           display);
    }
    if (inst.guard_rsum.set_writes.n ||
        inst.guard_rsum.consume_writes.n ||
        inst.guard_rsum.payload_writes.n ||
        inst.guard_rsum.next_writes.n || inst.guard_rsum.helper_mut.n) {
      errf(c,
           "%s: explicit guard must be a pure test over #[state], "
           "pending validity/consumed, and batch occupancy (\xc2\xa7"
           "3)",
           display);
    }
    VEC_PUSH(&c->arena, &insts, inst);
  }

  /* declared superset derived */
  for (uint32_t i = 0; i < in->n_caller_fields; i++) {
    const ElabCallerField *cf = &in->caller_fields[i];
    if (!cf->declared) continue;
    Inst *inst = inst_of(&insts, cf->target);
    declared_check(c, inst, cf->declared, 1);
  }
  /* interface contracts (bind-time) */
  for (uint32_t i = 0; i < in->n_caller_fields; i++) {
    const ElabCallerField *cf = &in->caller_fields[i];
    if (!cf->contract) continue;
    const ElabTarget *t = &cf->target;
    const ElabMethod *def = NULL;
    for (uint32_t j = 0; j < in->n_methods; j++)
      if (in->methods[j].comp == t->comp &&
          streq(in->methods[j].name, t->method))
        def = &in->methods[j];
    if (!streq(def->name, cf->contract->method)) {
      errf(c,
           "bind: contract caller %s.%s for %s.%s bound to method `%s` "
           "(contract method name must match) (\xc2\xa7" "3 API/impl)",
           in->comps[cf->comp].name, cf->name,
           cf->contract->interface_name, cf->contract->method, def->name);
    }
    char *display = arena_printf(&c->arena, "%s.%s",
                                 in->comps[t->comp].name, def->name);
    check_contract(c, cf->contract, display, def->summary, def->n_summary,
                   def->vis);
  }
  for (uint32_t ci = 0; ci < in->n_comps; ci++) {
    const ElabComp *comp = &in->comps[ci];
    for (uint32_t k = 0; k < comp->n_contracts; k++) {
      const ClContract *contract = &comp->contracts[k];
      const ElabMethod *def = NULL;
      for (uint32_t j = 0; j < in->n_methods; j++)
        if (in->methods[j].comp == (int)ci &&
            streq(in->methods[j].name, contract->method))
          def = &in->methods[j];
      if (!def)
        errf(c,
             "implements: %s.%s declares interface %s but has no "
             "#[callee] method `%s` (\xc2\xa7" "3 API/impl)",
             comp->name, contract->method, contract->interface_name,
             contract->method);
      char *display =
          arena_printf(&c->arena, "%s.%s", comp->name, def->name);
      check_contract(c, contract, display, def->summary, def->n_summary,
                     def->vis);
    }
  }
  for (uint32_t i = 0; i < in->n_externals; i++) {
    const ClDeclaredSummary *declared =
        in->external_declared ? in->external_declared[i] : NULL;
    if (!declared) continue;
    Inst *inst = inst_of(&insts, in->externals[i]);
    declared_check(c, inst, declared, 0);
  }

  /* resolve actions; unique call site */
  typedef struct {
    ElabTarget target;
    VEC(int) callers; /* action index, -1 = testbench */
  } Calling;
  VEC(Calling) calling = {0};
  /* calling_entry as inline search */
  for (uint32_t i = 0; i < in->n_externals; i++) {
    ElabTarget t = in->externals[i];
    Calling *e = NULL;
    for (uint32_t j = 0; j < calling.n; j++)
      if (target_eq(calling.v[j].target, t)) e = &calling.v[j];
    if (!e) {
      Calling nc;
      memset(&nc, 0, sizeof(nc));
      nc.target = t;
      VEC_PUSH(&c->arena, &calling, nc);
      e = &calling.v[calling.n - 1];
    }
    int tb = -1;
    VEC_PUSH(&c->arena, &e->callers, tb);
  }
  RSum *own_rsum = arena_alloc(&c->arena, sizeof(RSum) * (in->n_actions ? in->n_actions : 1));
  RSum *merged_rsum = arena_alloc(&c->arena, sizeof(RSum) * (in->n_actions ? in->n_actions : 1));
  typedef VEC(int) IntVec;
  IntVec *action_touch = arena_alloc(&c->arena, sizeof(IntVec) * (in->n_actions ? in->n_actions : 1));
  for (uint32_t ai = 0; ai < in->n_actions; ai++) {
    const ElabAction *a = &in->actions[ai];
    char *display = action_display(c, in, ai);
    RSum own = resolve(c, in, a->comp, a->summary, a->n_summary, 0, 0,
                       display);
    phase_check(c, in,
                streq(a->kind, "once") ? PHASE_ONCE : PHASE_COMMIT,
                a->summary, a->n_summary, &own, display);
    RSum merged;
    memset(&merged, 0, sizeof(merged));
    rsum_extend(c, &merged, &own);
    IntVec touch = {0};
    VEC_PUSH(&c->arena, &touch, a->comp);
    if (streq(a->kind, "once")) {
      RefVec calls = refs_of_kind(c, a->summary, a->n_summary, CL_SUM_CALL);
      for (uint32_t si = 0; si < calls.n; si++) {
        const ClSummaryRef *site = calls.v[si];
        const ElabField *info = field_info(in, a->comp, site->field);
        if (!info)
          errf(c, "%s: call through unknown field `%s`", display,
               site->field);
        if (!streq(info->cls, "caller"))
          errf(c,
               "%s: call/try_call/rdy through %s field `%s` (only "
               "#[caller] fields are interfaces)",
               display, class_display(info->cls), site->field);
        TargetVec targets = {0};
        if (site->elem_kind == CL_ELEM_INDEX) {
          const ElabTarget *found = NULL;
          for (uint32_t j = 0; j < in->n_caller_fields; j++) {
            const ElabCallerField *cf = &in->caller_fields[j];
            if (cf->comp == a->comp && streq(cf->name, site->field) &&
                cf->has_elem && cf->elem == site->elem)
              found = &cf->target;
          }
          if (!found)
            errf(c, "%s: unbound caller element %s.%s[%lld]", display,
                 in->comps[a->comp].name, site->field,
                 (long long)site->elem);
          VEC_PUSH(&c->arena, &targets, *found);
        } else if (info->single) {
          const ElabTarget *found = NULL;
          for (uint32_t j = 0; j < in->n_caller_fields; j++) {
            const ElabCallerField *cf = &in->caller_fields[j];
            if (cf->comp == a->comp && streq(cf->name, site->field) &&
                !cf->has_elem)
              found = &cf->target;
          }
          if (!found)
            errf(c, "%s: unbound #[caller] field %s.%s", display,
                 in->comps[a->comp].name, site->field);
          VEC_PUSH(&c->arena, &targets, *found);
        } else {
          for (uint64_t i2 = 0; i2 < info->shape_len; i2++) {
            for (uint32_t j = 0; j < in->n_caller_fields; j++) {
              const ElabCallerField *cf = &in->caller_fields[j];
              if (cf->comp == a->comp && streq(cf->name, site->field) &&
                  cf->has_elem && cf->elem == (int64_t)i2)
                VEC_PUSH(&c->arena, &targets, cf->target);
            }
          }
        }
        for (uint32_t ti = 0; ti < targets.n; ti++) {
          ElabTarget t = targets.v[ti];
          Inst *inst = inst_of(&insts, t);
          if (t.comp == a->comp && !inst->has_latency) {
            errf(c,
                 "%s: self-call through caller field `%s` bound to its "
                 "own component %s; the callee would re-borrow the "
                 "component already borrowed by the calling action "
                 "(combinational self-loop) \xe2\x80\x94 use a "
                 "pending/next boundary inside the component or a "
                 "separate component",
                 display, site->field, in->comps[a->comp].name);
          }
          int seen = 0;
          for (uint32_t j = 0; j < touch.n; j++)
            if (touch.v[j] == t.comp) seen = 1;
          if (!seen) {
            int tc = (int)t.comp;
            VEC_PUSH(&c->arena, &touch, tc);
          }
          RSum rr = rdy_reads(c, in, inst);
          rsum_extend(c, &merged, &rr);
          if (site->form == CL_CALL_RDY) {
            /* rdy reads only */
          } else if (site->form == CL_CALL_RESP_VALID ||
                     site->form == CL_CALL_RESP) {
            if (!inst->has_latency)
              errf(c,
                   "%s: resp_valid()/resp() through `%s` bound to %s, "
                   "which is not a #[latency(..)] unit",
                   display, site->field, inst->display);
            CompField cf = {(int)t.comp,
                            arena_printf(&c->arena, "__latency_%s",
                                         t.method)};
            VEC_PUSH(&c->arena, &merged.state_reads, cf);
            if (site->form == CL_CALL_RESP)
              VEC_PUSH(&c->arena, &merged.state_writes, cf);
          } else {
            rsum_extend(c, &merged, &inst->rsum);
            Calling *e = NULL;
            for (uint32_t j = 0; j < calling.n; j++)
              if (target_eq(calling.v[j].target, t)) e = &calling.v[j];
            if (!e) {
              Calling nc;
              memset(&nc, 0, sizeof(nc));
              nc.target = t;
              VEC_PUSH(&c->arena, &calling, nc);
              e = &calling.v[calling.n - 1];
            }
            int seen2 = 0;
            for (uint32_t j = 0; j < e->callers.n; j++)
              if (e->callers.v[j] == (int)ai) seen2 = 1;
            if (!seen2) {
              int aii = (int)ai;
              VEC_PUSH(&c->arena, &e->callers, aii);
            }
          }
        }
      }
    }
    own_rsum[ai] = own;
    merged_rsum[ai] = merged;
    action_touch[ai] = touch;
  }
  for (uint32_t i = 0; i < calling.n; i++) {
    Calling *e = &calling.v[i];
    if (e->callers.n > 1) {
      char *names = arena_strdup(&c->arena, "");
      for (uint32_t j = 0; j < e->callers.n; j++) {
        const char *nm = e->callers.v[j] < 0
                             ? "testbench"
                             : action_display(c, in, (uint32_t)e->callers.v[j]);
        names = arena_printf(&c->arena, "%s%s%s", names, j ? ", " : "", nm);
      }
      errf(c,
           "unique call site violated (\xc2\xa7" "3): callee method %s "
           "has %u calling actions (%s); each method has exactly one "
           "calling action \xe2\x80\x94 insert an explicit arbiter "
           "component",
           inst_of(&insts, e->target)->display, e->callers.n, names);
    }
  }

  /* unique consumer */
  typedef struct {
    char *display;
    SlotKey slot;
    int node; /* -1 none */
    int action; /* -1 none */
    int has_target;
    ElabTarget target;
  } Consumer;
  VEC(Consumer) consumers = {0};
  for (uint32_t ai = 0; ai < in->n_actions; ai++) {
    for (uint32_t i = 0; i < own_rsum[ai].consume_writes.n; i++) {
      Consumer cons = {action_display(c, in, ai),
                       own_rsum[ai].consume_writes.v[i], -1, (int)ai, 0,
                       {0, 0, NULL, 0, 0}};
      VEC_PUSH(&c->arena, &consumers, cons);
    }
  }
  for (uint32_t ii = 0; ii < insts.n; ii++) {
    for (uint32_t i = 0; i < insts.v[ii].rsum.consume_writes.n; i++) {
      Consumer cons = {insts.v[ii].display,
                       insts.v[ii].rsum.consume_writes.v[i], -1, -1, 1,
                       insts.v[ii].target};
      VEC_PUSH(&c->arena, &consumers, cons);
    }
  }
  for (uint32_t i = 0; i < consumers.n; i++) {
    for (uint32_t j = i + 1; j < consumers.n; j++) {
      Consumer *x = &consumers.v[i], *y = &consumers.v[j];
      if (!streq(x->display, y->display) &&
          slot_overlaps(x->slot, y->slot)) {
        errf(c,
             "unique consumer violated (\xc2\xa7" "1): slot %s is "
             "consumed by both %s and %s; at most one consume (or batch "
             "drain/clear) action per slot/batch per component "
             "\xe2\x80\x94 everyone else reads with peek()/as_slice()",
             slot_display(c, in, x->slot), x->display, y->display);
      }
    }
  }

  /* single next writer / take */
  typedef struct {
    SlotKey key;
    IntVec actions;
  } NextEntry;
  typedef VEC(NextEntry) NextVec;
  NextVec next_writers = {0}, next_takes = {0};
  for (uint32_t ai = 0; ai < in->n_actions; ai++) {
    if (!streq(in->actions[ai].kind, "once")) continue;
    const struct {
      NextVec *map;
      const SlotVec *vec;
    } parts[] = {{&next_writers, &merged_rsum[ai].next_writes},
                 {&next_takes, &merged_rsum[ai].next_takes}};
    for (int k = 0; k < 2; k++) {
      for (uint32_t i = 0; i < parts[k].vec->n; i++) {
        SlotKey key = parts[k].vec->v[i];
        NextEntry *e = NULL;
        for (uint32_t j = 0; j < parts[k].map->n; j++) {
          SlotKey ek = parts[k].map->v[j].key;
          if (ek.comp == key.comp && streq(ek.field, key.field) &&
              ek.has_elem == key.has_elem &&
              (!ek.has_elem || ek.elem == key.elem))
            e = &parts[k].map->v[j];
        }
        if (!e) {
          NextEntry ne;
          memset(&ne, 0, sizeof(ne));
          ne.key = key;
          VEC_PUSH(&c->arena, parts[k].map, ne);
          e = &parts[k].map->v[parts[k].map->n - 1];
        }
        int seen = 0;
        for (uint32_t j = 0; j < e->actions.n; j++)
          if (e->actions.v[j] == (int)ai) seen = 1;
        if (!seen) {
          int aii = (int)ai;
          VEC_PUSH(&c->arena, &e->actions, aii);
        }
      }
    }
  }
  for (uint32_t i = 0; i < next_writers.n; i++) {
    NextEntry *e = &next_writers.v[i];
    if (e->actions.n > 1) {
      char *names = arena_strdup(&c->arena, "");
      for (uint32_t j = 0; j < e->actions.n; j++)
        names = arena_printf(&c->arena, "%s%s%s", names, j ? ", " : "",
                             action_display(c, in, (uint32_t)e->actions.v[j]));
      errf(c,
           "single-writer #[next] violated (\xc2\xa7" "1): %s is "
           "written by %u #[once] blocks (%s); write the override as "
           "if/else inside one writer block",
           slot_display(c, in, e->key), e->actions.n, names);
    }
  }
  for (uint32_t i = 0; i < next_takes.n; i++) {
    NextEntry *e = &next_takes.v[i];
    if (e->actions.n > 1) {
      char *names = arena_strdup(&c->arena, "");
      for (uint32_t j = 0; j < e->actions.n; j++)
        names = arena_printf(&c->arena, "%s%s%s", names, j ? ", " : "",
                             action_display(c, in, (uint32_t)e->actions.v[j]));
      errf(c,
           "at most one take() per #[next] field per cycle (\xc2\xa7"
           "5): %s is taken by %u (%s)",
           slot_display(c, in, e->key), e->actions.n, names);
    }
  }

  /* commit discipline */
  for (uint32_t comp = 0; comp < in->n_comps; comp++) {
    IntVec commits = {0};
    for (uint32_t ai = 0; ai < in->n_actions; ai++)
      if (in->actions[ai].comp == (int)comp &&
          streq(in->actions[ai].kind, "commit")) {
        int aii = (int)ai;
        VEC_PUSH(&c->arena, &commits, aii);
      }
    for (uint32_t xi = 0; xi < commits.n; xi++) {
      for (uint32_t yi = 0; yi < commits.n; yi++) {
        int x = commits.v[xi], y = commits.v[yi];
        if (x == y) continue;
        for (uint32_t i = 0; i < own_rsum[x].state_writes.n; i++) {
          const char *f = own_rsum[x].state_writes.v[i].field;
          for (uint32_t j = 0; j < own_rsum[y].state_writes.n; j++)
            if (streq(own_rsum[y].state_writes.v[j].field, f))
              errf(c,
                   "commit discipline violated (\xc2\xa7" "6): "
                   "#[state] field %s.%s is written by both %s and %s; "
                   "commit blocks write disjoint state",
                   in->comps[comp].name, f, action_display(c, in, (uint32_t)x),
                   action_display(c, in, (uint32_t)y));
          for (uint32_t j = 0; j < own_rsum[y].state_reads.n; j++)
            if (streq(own_rsum[y].state_reads.v[j].field, f))
              errf(c,
                   "commit discipline violated (\xc2\xa7" "6): %s "
                   "reads #[state] field %s.%s written by %s; "
                   "declaration order must not decide old-vs-new",
                   action_display(c, in, (uint32_t)y),
                   in->comps[comp].name, f,
                   action_display(c, in, (uint32_t)x));
        }
      }
    }
  }

  /* vis resolution */
  typedef struct {
    int comp;
    const char *field;
    const char *vis;
  } SlotVis;
  VEC(SlotVis) slot_vis = {0};
  for (uint32_t ci = 0; ci < in->n_comps; ci++) {
    for (uint32_t fi = 0; fi < in->comps[ci].n_fields; fi++) {
      const ElabField *f = &in->comps[ci].fields[fi];
      if (f->vis) {
        SlotVis sv = {(int)ci, f->name, f->vis};
        VEC_PUSH(&c->arena, &slot_vis, sv);
      }
    }
  }
  for (uint32_t ii = 0; ii < insts.n; ii++) {
    Inst *inst = &insts.v[ii];
    if (!inst->vis) continue;
    for (uint32_t i = 0; i < inst->rsum.set_writes.n; i++) {
      SlotKey s = inst->rsum.set_writes.v[i];
      SlotVis *existing = NULL;
      for (uint32_t j = 0; j < slot_vis.n; j++)
        if (slot_vis.v[j].comp == s.comp &&
            streq(slot_vis.v[j].field, s.field))
          existing = &slot_vis.v[j];
      if (existing && !streq(existing->vis, inst->vis)) {
        errf(c,
             "conflicting vis classes for slot %s: %s vs %s (declared "
             "on field / setting method %s)",
             slot_display(c, in, s), existing->vis, inst->vis,
             inst->display);
      }
      if (existing)
        existing->vis = inst->vis;
      else {
        SlotVis sv = {s.comp, s.field, inst->vis};
        VEC_PUSH(&c->arena, &slot_vis, sv);
      }
    }
  }

  /* schedule graph */
  IntVec once_actions = {0};
  for (uint32_t ai = 0; ai < in->n_actions; ai++)
    if (streq(in->actions[ai].kind, "once")) {
      int aii = (int)ai;
      VEC_PUSH(&c->arena, &once_actions, aii);
    }
  uint32_t n_nodes = once_actions.n + in->n_externals;
  int *node_of_action = arena_alloc(&c->arena, sizeof(int) * (in->n_actions ? in->n_actions : 1));
  for (uint32_t i = 0; i < in->n_actions; i++) node_of_action[i] = -1;
  for (uint32_t n = 0; n < once_actions.n; n++)
    node_of_action[once_actions.v[n]] = (int)n;
  RSum *node_rsum = arena_alloc(&c->arena, sizeof(RSum) * (n_nodes ? n_nodes : 1));
  char **node_display = arena_alloc(&c->arena, sizeof(char *) * (n_nodes ? n_nodes : 1));
  for (uint32_t n = 0; n < once_actions.n; n++) {
    memset(&node_rsum[n], 0, sizeof(RSum));
    rsum_extend(c, &node_rsum[n], &merged_rsum[once_actions.v[n]]);
    node_display[n] = action_display(c, in, (uint32_t)once_actions.v[n]);
  }
  for (uint32_t i = 0; i < in->n_externals; i++) {
    uint32_t n = once_actions.n + i;
    Inst *inst = inst_of(&insts, in->externals[i]);
    memset(&node_rsum[n], 0, sizeof(RSum));
    rsum_extend(c, &node_rsum[n], &inst->rsum);
    RSum rr = rdy_reads(c, in, inst);
    rsum_extend(c, &node_rsum[n], &rr);
    if (inst->has_latency) {
      CompField cf = {(int)in->externals[i].comp,
                      arena_printf(&c->arena, "__latency_%s",
                                   in->externals[i].method)};
      VEC_PUSH(&c->arena, &node_rsum[n].state_reads, cf);
      VEC_PUSH(&c->arena, &node_rsum[n].state_writes, cf);
    }
    node_display[n] =
        arena_printf(&c->arena, "testbench(%s)", inst->display);
  }
  for (uint32_t i = 0; i < consumers.n; i++) {
    Consumer *cons = &consumers.v[i];
    if (cons->action >= 0) {
      cons->node = node_of_action[cons->action];
    } else if (cons->has_target) {
      Calling *e = NULL;
      for (uint32_t j = 0; j < calling.n; j++)
        if (target_eq(calling.v[j].target, cons->target)) e = &calling.v[j];
      if (e && e->callers.n) {
        int first = e->callers.v[0];
        if (first >= 0) {
          cons->node = node_of_action[first];
        } else {
          cons->node = -1;
          for (uint32_t j = 0; j < in->n_externals; j++)
            if (target_eq(in->externals[j], cons->target))
              cons->node = (int)(once_actions.n + j);
        }
      }
    }
  }

  /* edges as adjacency matrix (n_nodes is small) */
  char *edge = arena_alloc(&c->arena, (size_t)(n_nodes ? n_nodes : 1) * (n_nodes ? n_nodes : 1));
#define ADD_EDGE(a, b)                                                 \
  do {                                                                 \
    int ea_ = (a), eb_ = (b);                                          \
    if (ea_ >= 0 && eb_ >= 0 && ea_ != eb_)                            \
      edge[(size_t)ea_ * n_nodes + eb_] = 1;                           \
  } while (0)
  for (uint32_t i = 0; i < next_writers.n; i++) {
    int w = node_of_action[next_writers.v[i].actions.v[0]];
    for (uint32_t n = 0; n < n_nodes; n++) {
      for (uint32_t j = 0; j < node_rsum[n].next_reads.n; j++)
        if (slot_overlaps(node_rsum[n].next_reads.v[j],
                          next_writers.v[i].key))
          ADD_EDGE(w, (int)n);
      for (uint32_t j = 0; j < node_rsum[n].next_takes.n; j++)
        if (slot_overlaps(node_rsum[n].next_takes.v[j],
                          next_writers.v[i].key))
          ADD_EDGE(w, (int)n);
    }
  }
  for (uint32_t i = 0; i < next_takes.n; i++) {
    int t = node_of_action[next_takes.v[i].actions.v[0]];
    for (uint32_t n = 0; n < n_nodes; n++)
      for (uint32_t j = 0; j < node_rsum[n].next_reads.n; j++)
        if (slot_overlaps(node_rsum[n].next_reads.v[j],
                          next_takes.v[i].key))
          ADD_EDGE((int)n, t);
  }
  TouchVec *node_touches = arena_alloc(&c->arena, sizeof(TouchVec) * (n_nodes ? n_nodes : 1));
  for (uint32_t n = 0; n < n_nodes; n++)
    node_touches[n] = slot_touches(c, &node_rsum[n]);
  for (uint32_t vi = 0; vi < slot_vis.n; vi++) {
    int comp = slot_vis.v[vi].comp;
    const char *field = slot_vis.v[vi].field;
    const char *vis = slot_vis.v[vi].vis;
    for (uint32_t s_node = 0; s_node < n_nodes; s_node++) {
      SlotVec setter_refs = {0};
      for (uint32_t j = 0; j < node_rsum[s_node].set_writes.n; j++) {
        SlotKey kk = node_rsum[s_node].set_writes.v[j];
        if (kk.comp == comp && streq(kk.field, field))
          VEC_PUSH(&c->arena, &setter_refs, kk);
      }
      if (!setter_refs.n) continue;
      for (uint32_t o_node = 0; o_node < n_nodes; o_node++) {
        if (o_node == s_node) continue;
        int touches = 0;
        for (uint32_t j = 0; j < node_touches[o_node].n && !touches; j++) {
          SlotKey kk = node_touches[o_node].v[j].slot;
          if (kk.comp != comp || !streq(kk.field, field)) continue;
          for (uint32_t k2 = 0; k2 < setter_refs.n; k2++)
            if (slot_overlaps(setter_refs.v[k2], kk)) touches = 1;
        }
        if (touches) {
          if (streq(vis, "bypass"))
            ADD_EDGE((int)s_node, (int)o_node);
          else
            ADD_EDGE((int)o_node, (int)s_node);
        }
      }
    }
  }
  /* witnesses: none in the host input form */

  /* adjacency lists, sorted */
  IntVec *adj = arena_alloc(&c->arena, sizeof(IntVec) * (n_nodes ? n_nodes : 1));
  for (uint32_t a = 0; a < n_nodes; a++)
    for (uint32_t b = 0; b < n_nodes; b++)
      if (edge[(size_t)a * n_nodes + b]) {
        int bb = (int)b;
        VEC_PUSH(&c->arena, &adj[a], bb);
      }
  /* cycle detection, iterative DFS in JS order */
  {
    char *mark = arena_alloc(&c->arena, n_nodes ? n_nodes : 1);
    IntVec stack = {0};
    IntVec iter_idx = {0};
    for (uint32_t root = 0; root < n_nodes; root++) {
      if (mark[root]) continue;
      mark[root] = 1;
      int r = (int)root;
      VEC_PUSH(&c->arena, &stack, r);
      int zero = 0;
      VEC_PUSH(&c->arena, &iter_idx, zero);
      while (stack.n) {
        int u = stack.v[stack.n - 1];
        int *idx = &iter_idx.v[iter_idx.n - 1];
        if (*idx < (int)adj[u].n) {
          int v = adj[u].v[(*idx)++];
          if (mark[v] == 1) {
            char *names = arena_strdup(&c->arena, "");
            int pos = 0;
            for (uint32_t j = 0; j < stack.n; j++)
              if (stack.v[j] == v) pos = (int)j;
            for (uint32_t j = (uint32_t)pos; j < stack.n; j++)
              names = arena_printf(&c->arena, "%s%s%s", names,
                                   j > (uint32_t)pos ? " -> " : "",
                                   node_display[stack.v[j]]);
            names = arena_printf(&c->arena, "%s -> %s", names,
                                 node_display[v]);
            errf(c,
                 "schedule cycle (\xc2\xa7" "5): %s \xe2\x80\x94 a "
                 "combinational loop through #[once] blocks; break it "
                 "with a Pending/COMMIT boundary (a register)",
                 names);
          }
          if (mark[v] == 0) {
            mark[v] = 1;
            VEC_PUSH(&c->arena, &stack, v);
            int z = 0;
            VEC_PUSH(&c->arena, &iter_idx, z);
          }
        } else {
          mark[u] = 2;
          stack.n--;
          iter_idx.n--;
        }
      }
    }
  }

  /* reachability */
  char *reach = arena_alloc(&c->arena, (size_t)(n_nodes ? n_nodes : 1) * (n_nodes ? n_nodes : 1));
  memcpy(reach, edge, (size_t)n_nodes * n_nodes);
  for (uint32_t k = 0; k < n_nodes; k++)
    for (uint32_t i = 0; i < n_nodes; i++)
      if (reach[(size_t)i * n_nodes + k])
        for (uint32_t j = 0; j < n_nodes; j++)
          if (reach[(size_t)k * n_nodes + j])
            reach[(size_t)i * n_nodes + j] = 1;

  /* observable-pair ambiguity */
  for (uint32_t i = 0; i < n_nodes; i++) {
    for (uint32_t j = i + 1; j < n_nodes; j++) {
      if (reach[(size_t)i * n_nodes + j] ||
          reach[(size_t)j * n_nodes + i])
        continue;
      for (uint32_t a = 0; a < node_touches[i].n; a++) {
        for (uint32_t b = 0; b < node_touches[j].n; b++) {
          Touch ta = node_touches[i].v[a], tb = node_touches[j].v[b];
          if (slot_overlaps(ta.slot, tb.slot) &&
              observable(ta.op, tb.op,
                         field_is_batch(in, ta.slot.comp, ta.slot.field))) {
            errf(c,
                 "ambiguous ordering (\xc2\xa7" "5): slot %s "
                 "\xe2\x80\x94 %s performs %s and %s performs %s, and "
                 "nothing sequences them (no vis class on the "
                 "slot/setting method, no derived edge, no order "
                 "witness). Declare vis = bypass|pipe or add an order "
                 "witness; ambiguity is rejected, not scheduled",
                 slot_display(c, in, ta.slot), node_display[i],
                 op_name(ta.op), node_display[j], op_name(tb.op));
          }
        }
      }
    }
  }

  /* two sets with no consume sequenced between them */
  {
    typedef struct {
      int comp;
      const char *field;
      VEC(int) nodes;
      /* entries: (node, slot) pairs */
      IntVec entry_nodes;
      SlotVec entry_slots;
    } Setter;
    VEC(Setter) setters = {0};
    for (uint32_t n = 0; n < n_nodes; n++) {
      for (uint32_t i = 0; i < node_rsum[n].set_writes.n; i++) {
        SlotKey k = node_rsum[n].set_writes.v[i];
        Setter *e = NULL;
        for (uint32_t j = 0; j < setters.n; j++)
          if (setters.v[j].comp == k.comp &&
              streq(setters.v[j].field, k.field))
            e = &setters.v[j];
        if (!e) {
          Setter ns;
          memset(&ns, 0, sizeof(ns));
          ns.comp = k.comp;
          ns.field = k.field;
          VEC_PUSH(&c->arena, &setters, ns);
          e = &setters.v[setters.n - 1];
        }
        int nn = (int)n;
        VEC_PUSH(&c->arena, &e->entry_nodes, nn);
        VEC_PUSH(&c->arena, &e->entry_slots, k);
      }
    }
    for (uint32_t si = 0; si < setters.n; si++) {
      Setter *e = &setters.v[si];
      if (field_is_batch(in, e->comp, e->field)) continue;
      IntVec nodes = {0};
      for (uint32_t i = 0; i < e->entry_nodes.n; i++) {
        int n = e->entry_nodes.v[i], seen = 0;
        for (uint32_t j = 0; j < nodes.n; j++)
          if (nodes.v[j] == n) seen = 1;
        if (!seen) VEC_PUSH(&c->arena, &nodes, n);
      }
      if (nodes.n < 2) continue;
      /* overlapping pairs */
      typedef struct {
        int a, b;
      } Pair;
      VEC(Pair) overlapping = {0};
      for (uint32_t ai = 0; ai < nodes.n; ai++) {
        for (uint32_t bi = 0; bi < nodes.n; bi++) {
          int a = nodes.v[ai], b = nodes.v[bi];
          if (!(a < b)) continue;
          int ov = 0;
          for (uint32_t i = 0; i < e->entry_nodes.n && !ov; i++) {
            if (e->entry_nodes.v[i] != a) continue;
            for (uint32_t j = 0; j < e->entry_nodes.n; j++) {
              if (e->entry_nodes.v[j] != b) continue;
              if (slot_overlaps(e->entry_slots.v[i], e->entry_slots.v[j]))
                ov = 1;
            }
          }
          if (ov) {
            Pair p = {a, b};
            VEC_PUSH(&c->arena, &overlapping, p);
          }
        }
      }
      if (!overlapping.n) continue;
      /* ordered by reachability, then node id (insertion
       * sort with the JS comparator) */
      IntVec ordered = {0};
      for (uint32_t i = 0; i < nodes.n; i++)
        VEC_PUSH(&c->arena, &ordered, nodes.v[i]);
      for (uint32_t i = 1; i < ordered.n; i++) {
        int key = ordered.v[i];
        int j = (int)i - 1;
        while (j >= 0) {
          int a = ordered.v[j], b = key;
          int cmp;
          if (reach[(size_t)a * n_nodes + b])
            cmp = -1;
          else if (reach[(size_t)b * n_nodes + a])
            cmp = 1;
          else
            cmp = a - b;
          if (cmp <= 0) break;
          ordered.v[j + 1] = ordered.v[j];
          j--;
        }
        ordered.v[j + 1] = key;
      }
      int consumer_node = -1;
      for (uint32_t i = 0; i < consumers.n; i++)
        if (consumers.v[i].slot.comp == e->comp &&
            streq(consumers.v[i].slot.field, e->field)) {
          consumer_node = consumers.v[i].node;
          break;
        }
      for (uint32_t w = 0; w + 1 < ordered.n; w++) {
        int s1 = ordered.v[w], s2 = ordered.v[w + 1];
        int is_pair = 0;
        for (uint32_t i = 0; i < overlapping.n; i++)
          if ((overlapping.v[i].a == s1 && overlapping.v[i].b == s2) ||
              (overlapping.v[i].a == s2 && overlapping.v[i].b == s1))
            is_pair = 1;
        if (!is_pair) continue;
        int ok;
        if (consumer_node >= 0 && consumer_node == s2) {
          ok = 0;
          for (uint32_t i = 0; i < node_rsum[s2].consume_writes.n; i++) {
            SlotKey k = node_rsum[s2].consume_writes.v[i];
            if (k.comp == e->comp && streq(k.field, e->field)) ok = 1;
          }
        } else if (consumer_node >= 0) {
          int cn = consumer_node;
          ok = (cn == s1 || reach[(size_t)s1 * n_nodes + cn]) &&
               (cn == s2 || reach[(size_t)cn * n_nodes + s2]) && cn != s1;
        } else {
          ok = 0;
        }
        if (!ok) {
          errf(c,
               "ambiguous slot lifecycle (\xc2\xa7" "5): slot %s.%s is "
               "set by both %s and %s with no consume sequenced between "
               "them; the lifecycle machine has no set->set path",
               in->comps[e->comp].name, e->field, node_display[s1],
               node_display[s2]);
        }
      }
    }
  }

  /* topological order */
  IntVec order = {0};
  {
    int *indeg = arena_alloc(&c->arena, sizeof(int) * (n_nodes ? n_nodes : 1));
    for (uint32_t a = 0; a < n_nodes; a++)
      for (uint32_t b = 0; b < n_nodes; b++)
        if (edge[(size_t)a * n_nodes + b]) indeg[b]++;
    IntVec ready = {0};
    for (uint32_t n = 0; n < n_nodes; n++)
      if (indeg[n] == 0) {
        int nn = (int)n;
        VEC_PUSH(&c->arena, &ready, nn);
      }
    uint64_t rng_state = (in->seed + 0x9E3779B97F4A7C15ULL);
    while (ready.n) {
      uint32_t pick;
      if (in->has_seed) {
        uint64_t x = rng_state;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        rng_state = x;
        uint64_t r = x * 0x2545F4914F6CDD1DULL;
        pick = (uint32_t)(r % ready.n);
      } else {
        pick = 0;
        for (uint32_t i = 1; i < ready.n; i++)
          if (strcmp(node_display[ready.v[i]],
                     node_display[ready.v[pick]]) < 0)
            pick = i;
      }
      int n = ready.v[pick];
      memmove(&ready.v[pick], &ready.v[pick + 1],
              (ready.n - pick - 1) * sizeof(int));
      ready.n--;
      VEC_PUSH(&c->arena, &order, n);
      for (uint32_t i = 0; i < adj[n].n; i++) {
        int m = adj[n].v[i];
        if (--indeg[m] == 0) VEC_PUSH(&c->arena, &ready, m);
      }
    }
  }

  out->n_order = order.n;
  out->order = malloc(sizeof(ElabNode) * (order.n ? order.n : 1));
  out->node_names = malloc(sizeof(char *) * (order.n ? order.n : 1));
  for (uint32_t i = 0; i < order.n; i++) {
    int n = order.v[i];
    if ((uint32_t)n >= once_actions.n) {
      out->order[i].is_external = 1;
      out->order[i].index = (uint32_t)n - once_actions.n;
    } else {
      out->order[i].is_external = 0;
      out->order[i].index = (uint32_t)once_actions.v[n];
    }
    out->node_names[i] = strdup(node_display[n]);
  }
  arena_free(&ctx.arena);
  return 0;
#undef ADD_EDGE
}

void cl_elab_output_free(ElabOutput *out) {
  if (!out) return;
  for (uint32_t i = 0; i < out->n_order; i++) free(out->node_names[i]);
  free(out->node_names);
  free(out->order);
  out->order = NULL;
  out->node_names = NULL;
  out->n_order = 0;
}
