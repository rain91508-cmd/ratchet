/* C host driver for frontend-emitted native objects
 * (batch 13b): the native twin of ratchet-host.mjs.
 *
 * The frontend emit (RATCHET_FRONTEND_C_HOST=1) writes
 * descriptors.c next to the model_*.o objects: layout
 * word table, component descriptor tables (fields,
 * actions/methods with charged summary refs, caller
 * fields, hook/probe trampoline pointers, trace leaf
 * sections, latency geometry), format-shim definitions,
 * plain-method table, type-layout table and fault
 * table. This header is the ABI between that generated
 * data and the host runtime (ratchet-host.c, elab.c,
 * fst.c), which implements the fixed host import set
 * (__cl_alloc/__cl_realloc/__cl_free,
 * __cl_host_add_named/__cl_host_bind[/_latency]/
 * __cl_host_declare_external/__cl_host_elaborate/
 * __cl_host_trace_finish[/__cl_host_tick],
 * __cl_host_env_var, __cl_format_*, ratchet_caller_unbound_into,
 * ratchet_sim_new_into, ratchet_sim_set_sched_seed,
 * ratchet_sim_tick_reset, ratchet_sim_tick_with_ctx)
 * with no rustc in the loop: link model objects +
 * descriptors.c + host C with cc/ld only.
 *
 * Binding entries are the RawBinding word layout
 * (crates/ratchet/src/lib.rs): call/rdy words hold
 * native trampoline addresses (wasm holds table
 * indices), descriptor word holds the ClCompDesc*.
 */
#ifndef RATCHET_HOST_H
#define RATCHET_HOST_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* ---- trampoline ABIs (compiled objects) ---- */
/* exec/hook/probe trampolines: (instance, desc) -> fault */
typedef int32_t (*ClTrampFn)(void *instance, const uint64_t *desc);
/* call trampoline: (instance, index, args, out, desc, entry) */
typedef int32_t (*ClCallFn)(uint64_t instance, uint64_t index,
                            uint64_t args, uint64_t out,
                            uint64_t desc, uint64_t entry);
/* rdy trampoline: (instance, index, desc, entry) -> 0/1/<0 fault */
typedef int32_t (*ClRdyFn)(uint64_t instance, uint64_t index,
                           uint64_t desc, uint64_t entry);
/* latency advance/clear: (state, desc) -> fault */
typedef int32_t (*ClLatencyFn)(void *state, const uint64_t *desc);
/* plain method: (self?, args..., out?, desc) -> fault;
 * stored untyped, cast at the call site. */
typedef int32_t (*ClMethodFn)(void);

/* ---- summary refs (decoded by the frontend emit) ---- */
enum ClSummaryKind {
  CL_SUM_VALID_TESTS,
  CL_SUM_PEEKS,
  CL_SUM_CONSUMED_TESTS,
  CL_SUM_CONTROL_TESTS,
  CL_SUM_BATCH_PUSHES,
  CL_SUM_BATCH_CHECKS, /* dropped by elaboration, as typed */
  CL_SUM_SET_WRITES,
  CL_SUM_CONSUME_WRITES,
  CL_SUM_PAYLOAD_WRITES,
  CL_SUM_TAKES,
  CL_SUM_GETS,
  CL_SUM_FIELD_READS,
  CL_SUM_CONST_READS,
  CL_SUM_FIELD_WRITES,
  CL_SUM_HELPER_MUT,
  CL_SUM_HELPER_REF,
  CL_SUM_HELPER_MUT_FIELDS,
  CL_SUM_HELPER_WRITES,
  CL_SUM_HELPER_CALL, /* unresolved: elaboration error */
  CL_SUM_CALL,
  CL_SUM_CONSUME_BEFORE_SET,
  CL_SUM_GHOST_UPDATES
};
enum ClElemKind { CL_ELEM_WHOLE, CL_ELEM_FAMILY, CL_ELEM_INDEX };
enum ClCallForm {
  CL_CALL_CALL,
  CL_CALL_TRY_CALL,
  CL_CALL_RDY,
  CL_CALL_RESP_VALID,
  CL_CALL_RESP
};
typedef struct {
  int32_t kind;      /* enum ClSummaryKind */
  const char *field; /* slot/field name */
  int32_t elem_kind; /* enum ClElemKind */
  int64_t elem;      /* index when CL_ELEM_INDEX */
  int32_t form;      /* enum ClCallForm when CL_SUM_CALL */
} ClSummaryRef;

/* Definition site in model source for KDB source
 * locations; file NULL / line 0 = unknown (fallback
 * listing). Struct member leaves point at the member
 * definition, not the instance field. */
typedef struct {
  const char *file;
  uint32_t line;
} ClLoc;
/* Model source file carried for the KDB source table. */
typedef struct {
  const char *path;
  const char *content;
} ClSourceFile;

/* ---- trace leaves ---- */
typedef struct {
  uint64_t offset;
  uint64_t value;
  int32_t kind;
} ClLeafCond;
typedef struct {
  const char *path; /* may be NULL */
  uint32_t width;
  int32_t kind;
  const char *const *enum_names;
  uint32_t n_enum_names;
  uint64_t offset;
  uint64_t byte_len;
  int32_t mode;
  const ClLeafCond *conds;
  uint32_t n_conds;
  const int64_t *tag_map;
  uint32_t n_tag_map;
  ClLoc loc;
} ClTraceLeaf;
typedef struct {
  int64_t count; /* -1 = vec dimension, frozen at trace start */
  uint64_t stride;
} ClTraceRepeat;
typedef struct {
  const char *name;
  const char *cls;
  int32_t repeat_kind;
  uint64_t base_offset;
  uint64_t aux_offset;
  const ClTraceRepeat *repeats;
  uint32_t n_repeats;
  const ClTraceLeaf *leaves;
  uint32_t n_leaves;
} ClTraceSection;

/* ---- component descriptor ---- */
typedef struct {
  const char *name;
  const char *cls; /* state/pending/next/caller/probe/ghost/plain */
  const char *vis; /* NULL, "bypass", "pipe" */
  const char *shape; /* single/array/vec */
  uint64_t shape_len;
  int64_t offset; /* -1 unknown */
  uint64_t size;
  int32_t batch;
  const char *paired_state;
  const char *ty_key;
  ClLoc loc;
} ClFieldDesc;
typedef struct {
  const char *name;
  int64_t offset; /* -1 unknown */
  uint64_t elems; /* 0 = Vec<Caller>, 1 = single, n = array */
  uint64_t stride;
  ClLoc loc;
} ClCallerFieldDesc;
typedef struct {
  const char *name;
  const char *kind; /* once/commit */
  ClTrampFn exec_fn;
  int32_t exec_compiled;
  const ClSummaryRef *summary;
  uint32_t n_summary;
  ClLoc loc;
} ClActionDesc;
typedef struct {
  const char *name;
  int32_t family;
  const char *vis;
  int32_t latency; /* 0 none, else cycles+1 encoded below */
  uint64_t latency_cycles;
  const char *latency_kind; /* pipelined/blocking, NULL if none */
  ClCallFn call_fn;
  ClRdyFn rdy_fn;
  ClLatencyFn advance_fn;
  ClLatencyFn clear_fn;
  int32_t tramp_compiled;
  uint64_t resp_size, resp_align, entry_stride, payload_off;
  const ClTraceLeaf *arg_leaves;
  uint32_t n_arg_leaves;
  const ClTraceLeaf *ret_leaves;
  uint32_t n_ret_leaves;
  const ClTraceLeaf *resp_leaves;
  uint32_t n_resp_leaves;
  const ClSummaryRef *summary;
  uint32_t n_summary;
  const ClSummaryRef *guard_summary;
  uint32_t n_guard_summary;
  ClLoc loc;
} ClMethodDesc;
typedef struct {
  const char *op;
  const char *field;
  const char *shape;
  const char *paired;
} ClHookOp;
typedef struct {
  const char *name;
  const char *layer;
  int32_t rw;
  int32_t apply_at_end;
  const char *target; /* rw storage target as written, NULL if none */
  int32_t state;      /* stateful accumulator probe */
  ClTrampFn sample_fn;
  ClTrampFn apply_fn;
  ClTrampFn clear_force_fn;
  ClLoc loc;
} ClProbeDesc;
/* Declared interface summary (batch 13d): field-name
 * lists the derived summary must be covered by. */
typedef struct {
  const char *const *set_writes;
  uint32_t n_set_writes;
  const char *const *consume_writes;
  uint32_t n_consume_writes;
  const char *const *payload_writes;
  uint32_t n_payload_writes;
  const char *const *reads;
  uint32_t n_reads;
} ClDeclaredSummary;
/* Interface contract (batch 13d): bound key/value pairs. */
typedef struct {
  const char *interface_name;
  const char *method;
  const char *const *bound_keys;
  const char *const *bound_vals;
  uint32_t n_bound;
} ClContract;
typedef struct {
  const char *mangled;
  const char *name;
  const char *synth; /* none/synth/blackbox */
  uint64_t instance_size;
  uint64_t instance_align;
  int32_t generic_add_named;
  int32_t hook_compiled;
  int32_t complete;
  int32_t trace_covered;
  const ClFieldDesc *fields;
  uint32_t n_fields;
  const ClCallerFieldDesc *caller_fields;
  uint32_t n_caller_fields;
  const ClMethodDesc *methods;
  uint32_t n_methods;
  const ClActionDesc *actions;
  uint32_t n_actions;
  ClTrampFn reset_fn;
  ClTrampFn auto_commit_fn;
  ClTrampFn clear_fn;
  const ClProbeDesc *probes;
  uint32_t n_probes;
  const ClTraceSection *trace_fields;
  uint32_t n_trace_fields;
  const ClContract *contracts;
  uint32_t n_contracts;
  ClLoc loc;
} ClCompDesc;

/* ---- format shims / plain methods / types / faults ---- */
typedef struct {
  const char *name;
  const char *format;
  const char *const *arg_ty_keys;
  uint32_t n_args;
} ClFormatShim;
typedef struct {
  const char *comp;
  const char *name;
  const char *self_kind; /* None/Ref/MutRef/... */
  const char *const *arg_ty_keys;
  uint32_t n_args;
  const char *ret_key;
  ClMethodFn fn;
} ClPlainMethod;
typedef struct {
  const char *name;
  uint64_t offset;
} ClFieldOffset;
typedef struct {
  const char *key;
  uint64_t size;
  uint64_t align;
  const ClFieldOffset *field_offsets;
  uint32_t n_field_offsets;
} ClTypeLayout;
typedef struct {
  int32_t code;
  const char *message;
} ClFault;

/* ---- generated tables (descriptors.c) ---- */
extern const uint64_t cl_layout_table[];
extern const uint32_t cl_layout_table_len;
extern const ClCompDesc cl_descriptors[];
extern const uint32_t cl_n_descriptors;
extern const ClFormatShim cl_format_shims[];
extern const uint32_t cl_n_format_shims;
extern const ClPlainMethod cl_plain_methods[];
extern const uint32_t cl_n_plain_methods;
extern const ClTypeLayout cl_type_layouts[];
extern const uint32_t cl_n_type_layouts;
extern const ClFault cl_faults[];
extern const uint32_t cl_n_faults;
extern const ClSourceFile cl_source_files[];
extern const uint32_t cl_n_source_files;

/* ---- host runtime API (ratchet-host.c) ---- */
const ClCompDesc *cl_find_descriptor(const char *mangled);
const ClPlainMethod *cl_find_plain_method(const char *symbol_comp,
                                          const char *name);
const ClTypeLayout *cl_find_type_layout(const char *key);
uint64_t cl_type_field_offset(const ClTypeLayout *lay, const char *field);
const char *cl_fault_message(int32_t code);
void *cl_host_alloc(uint64_t size, uint64_t align);
void cl_host_free(void *ptr, uint64_t size, uint64_t align);
/* Call a plain method: self (may be NULL), arg value
 * pointers, out buffer (NULL for unit). Returns fault
 * code; on nonzero the caller reports cl_fault_message. */
int32_t cl_call_plain(const ClPlainMethod *m, void *self,
                      void *const *args, void *out);
/* Sim state access for drivers: sim value address ->
 * opaque state; trace start/finish, layers, ranges. */
typedef struct ClSim ClSim;
ClSim *cl_sim_at(void *sim_addr);
int32_t cl_sim_start_trace(ClSim *sim, const char *path,
                           char *err, size_t err_len);
void cl_sim_trace_enable(ClSim *sim, int on);
int32_t cl_sim_trace_set_ranges(ClSim *sim, const uint64_t *ranges,
                                uint32_t n_ranges, char *err,
                                size_t err_len);
void cl_sim_set_layer(const char *layer, int on);
uint64_t cl_sim_cycle(const ClSim *sim);
/* Write the KDB design database (hierarchy + driver
 * tracing, docs/KDB.md) for an elaborated Sim; call
 * after elaboration, before ticking. `project` names
 * the design (e.g. "soc_tb"). 0 on success. */
int32_t cl_sim_write_kdb(ClSim *sim, const char *project,
                         const char *path, char *err,
                         size_t err_len);
/* Format-shim entry called by generated descriptors.c
 * shim definitions: args are canonical value pointers,
 * out receives a canonical String header. */
void cl_host_format(uint32_t shim_index, void *const *args, void *out);
/* Fatal host error: prints and aborts (mirrors the JS
 * host throwing out of an import). */
void cl_host_fatal(const char *fmt, ...)
    __attribute__((format(printf, 1, 2), noreturn));

#ifdef __cplusplus
}
#endif
#endif /* RATCHET_HOST_H */
