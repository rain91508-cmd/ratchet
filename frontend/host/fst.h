/* FST trace support for the C host (batch 13b): C port
 * of fst.mjs. Leaf values are ASCII bits, MSB first,
 * exactly width chars of 0/1/x. */
#ifndef RATCHET_HOST_FST_H
#define RATCHET_HOST_FST_H

#include "ratchet-host.h"

typedef struct {
  char **path; /* segments */
  uint32_t n_path;
  uint32_t width;
  int32_t kind;
  const char *const *enum_names;
  uint32_t n_enum_names;
} ClTraceDef;

typedef struct ClFstWriter ClFstWriter;

/* scope_component: parallel arrays of dotted scope path
 * (segments joined with \0 in one string per entry is
 * not used; keys are segment arrays) — instead the
 * caller passes component names keyed by joined path
 * with '\x01' separators. */
ClFstWriter *cl_fst_create(const char *path, const ClTraceDef *defs,
                           uint32_t n_defs, uint64_t start_time,
                           const char *const *scope_keys,
                           const char *const *scope_components,
                           uint32_t n_scopes, char *err, size_t err_len);
/* values: n_defs ASCII bit strings (not NUL-terminated
 * requirement: each exactly def width chars). */
int cl_fst_sample(ClFstWriter *w, uint64_t cycle, char *const *values,
                  char *err, size_t err_len);
void cl_fst_finish(ClFstWriter *w);

/* Sample one leaf at value base into out (width chars,
 * no NUL). base NULL reads as zero bytes. */
void cl_leaf_value(const ClTraceLeaf *leaf, const uint8_t *base, char *out);
void cl_leaf_x(uint32_t width, char *out);

#endif
