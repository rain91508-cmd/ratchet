/* Elaboration core, C port (batch 13b): line-for-line
 * port of elab.mjs, itself a port of
 * crates/ratchet-derive/src/elab.rs. Input is built by
 * the host driver from descriptor tables + binding
 * entries; output is the serial schedule order. */
#ifndef RATCHET_HOST_ELAB_H
#define RATCHET_HOST_ELAB_H

#include "ratchet-host.h"

typedef struct {
  int kind; /* 0 handle, 1 component */
  uint64_t sim;
  int64_t comp;
  const char *ty; /* component kind */
} ElabEmbedded;

typedef struct {
  const char *name;
  const char *cls;
  const char *vis;
  uint64_t shape_len;
  int single;
  int batch;
  int handle;
  const ElabEmbedded *embedded;
  uint32_t n_embedded;
} ElabField;

typedef struct {
  const char *name;
  const char *synth;
  const ElabField *fields;
  uint32_t n_fields;
  const ClContract *contracts;
  uint32_t n_contracts;
} ElabComp;

typedef struct {
  int comp;
  const char *name;
  const char *kind; /* once/commit */
  const ClSummaryRef *summary;
  uint32_t n_summary;
} ElabAction;

typedef struct {
  int comp;
  const char *name;
  const ClSummaryRef *summary;
  uint32_t n_summary;
  const ClSummaryRef *guard;
  uint32_t n_guard;
  const char *vis;
  int family;
  int has_latency;
  uint64_t latency_cycles;
  const char *latency_kind;
} ElabMethod;

typedef struct {
  uint64_t sim;
  int64_t comp;
  const char *method;
  int64_t index;
  int has_index;
} ElabTarget;

typedef struct {
  int comp;
  const char *name;
  int64_t elem;
  int has_elem;
  int has_target;
  ElabTarget target;
  const ClDeclaredSummary *declared;
  const ClContract *contract;
} ElabCallerField;

typedef struct {
  uint64_t sim_id;
  const ElabComp *comps;
  uint32_t n_comps;
  const ElabAction *actions;
  uint32_t n_actions;
  const ElabMethod *methods;
  uint32_t n_methods;
  const ElabCallerField *caller_fields;
  uint32_t n_caller_fields;
  const ElabTarget *externals;
  uint32_t n_externals;
  const ClDeclaredSummary *const *external_declared;
  int has_seed;
  uint64_t seed;
} ElabInput;

typedef struct {
  int is_external;
  uint32_t index; /* action index or external index */
} ElabNode;

typedef struct {
  ElabNode *order;
  uint32_t n_order;
  char **node_names;
} ElabOutput;

/* Returns 0 on success; on elaboration error returns
 * nonzero and writes the (verbatim) message to err. */
int cl_elaborate(const ElabInput *input, ElabOutput *out, char *err,
                 size_t err_len);
void cl_elab_output_free(ElabOutput *out);

#endif
