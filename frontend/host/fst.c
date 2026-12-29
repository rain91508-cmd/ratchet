/* FST writer, C port of fst.mjs (batch 13b): faithful
 * port of fst-writer 0.3.2 as driven by the typed
 * trace path — header, scope-sorted hierarchy (LZ4 via
 * a port of lz4_flex 0.13.2 block compression),
 * geometry, SignalBuffer frame/dedup semantics,
 * per-signal LZ4 value-change sections, flush after
 * 1024 samples or >8 MiB buffered, header counts/end
 * time patched at finish. Time table zlib level 3 via
 * libz (the JS host uses Node zlib level 3; the typed
 * writer miniz_oxide level 3 — decompressed tables
 * identical, encoding may differ in length). */
#include "fst.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <zlib.h>

/* ---- leaf sampling ---- */
void cl_leaf_x(uint32_t width, char *out) { memset(out, 'x', width); }

static int cond_holds(const uint8_t *mem, const ClTraceLeaf *leaf) {
  for (uint32_t i = 0; i < leaf->n_conds; i++) {
    const ClLeafCond *cond = &leaf->conds[i];
    uint64_t off = cond->offset;
    if (cond->kind == 0) {
      if (mem[off] != cond->value) return 0;
    } else if (cond->kind == 1) {
      if (mem[off] == cond->value) return 0;
    } else if (cond->kind == 2) {
      uint32_t tag = (uint32_t)mem[off] | ((uint32_t)mem[off + 1] << 8) |
                     ((uint32_t)mem[off + 2] << 16) |
                     ((uint32_t)mem[off + 3] << 24);
      if (tag != cond->value) return 0;
    } else {
      uint64_t w;
      memcpy(&w, mem + off, 8);
      if (!(w > cond->value)) return 0;
    }
  }
  return 1;
}

void cl_leaf_value(const ClTraceLeaf *leaf, const uint8_t *base, char *out) {
  if (leaf->n_conds && !cond_holds(base, leaf)) {
    cl_leaf_x(leaf->width, out);
    return;
  }
  const uint8_t *a = base ? base + leaf->offset : NULL;
  switch (leaf->mode) {
    case 5:
      cl_leaf_x(leaf->width, out);
      return;
    case 3:
      out[0] = (base && a[0] == 1) ? '1' : '0';
      return;
    case 4:
      out[0] = (base && a[0] != 0) ? '1' : '0';
      return;
    case 2: {
      uint32_t tag = 0;
      if (base)
        tag = (uint32_t)a[0] | ((uint32_t)a[1] << 8) |
              ((uint32_t)a[2] << 16) | ((uint32_t)a[3] << 24);
      int64_t idx = -1;
      for (uint32_t i = 0; i < leaf->n_tag_map; i++)
        if (leaf->tag_map[i] == (int64_t)tag) idx = i;
      if (idx < 0) idx = 0;
      for (uint32_t i = 0; i < leaf->width; i++) {
        uint32_t bit = leaf->width - 1 - i;
        out[i] = (bit < 63 && (idx >> bit) & 1) ? '1' : '0';
      }
      return;
    }
    default: {
      /* Modes 1/7 (opaque image) and default
       * (little-endian integer): byte_len*8 bits MSB
       * byte first; mode 1/7 take the first width,
       * default takes the low width bits. */
      uint64_t total = leaf->byte_len * 8;
      for (uint32_t i = 0; i < leaf->width; i++) {
        uint64_t pos;
        if (leaf->mode == 1 || leaf->mode == 7) {
          pos = i;
          if (pos >= total) {
            out[i] = '0';
            continue;
          }
        } else {
          if (total > leaf->width)
            pos = total - leaf->width + i;
          else
            pos = i - (leaf->width - (uint32_t)total);
          if (total <= leaf->width && i < leaf->width - total) {
            out[i] = '0';
            continue;
          }
        }
        uint64_t byte_idx = leaf->byte_len - 1 - pos / 8;
        int bit = 7 - (int)(pos % 8);
        out[i] = (base && (a[byte_idx] >> bit) & 1) ? '1' : '0';
      }
      return;
    }
  }
}

/* ---- byte writer ---- */
typedef struct {
  uint8_t *v;
  size_t n, cap;
} Buf;
static void buf_push(Buf *b, const void *data, size_t n) {
  if (b->n + n > b->cap) {
    size_t cap = b->cap ? b->cap : 256;
    while (cap < b->n + n) cap *= 2;
    b->v = realloc(b->v, cap);
    if (!b->v) abort();
    b->cap = cap;
  }
  memcpy(b->v + b->n, data, n);
  b->n += n;
}
static void buf_u8(Buf *b, uint8_t v) { buf_push(b, &v, 1); }
static void buf_u64be(Buf *b, uint64_t v) {
  uint8_t bytes[8];
  for (int i = 0; i < 8; i++) bytes[i] = (uint8_t)(v >> (56 - 8 * i));
  buf_push(b, bytes, 8);
}
static void buf_cstr(Buf *b, const char *s) {
  buf_push(b, s, strlen(s) + 1);
}
static void buf_cstr_fixed(Buf *b, const char *s, size_t max_len) {
  size_t n = strlen(s);
  buf_push(b, s, n);
  static const uint8_t zeros[128] = {0};
  buf_push(b, zeros, max_len - n);
}
static void buf_var_u64(Buf *b, uint64_t v) {
  do {
    uint8_t byte = v & 0x7f;
    v >>= 7;
    if (v) byte |= 0x80;
    buf_u8(b, byte);
  } while (v);
}
static void buf_var_i64(Buf *b, int64_t v) {
  if (v >= -64 && v <= 63) {
    buf_u8(b, (uint8_t)(v & 0x7f));
    return;
  }
  uint64_t uv = (uint64_t)v;
  int bits = 0;
  uint64_t t = v >= 0 ? uv : ~uv;
  while (t) {
    bits++;
    t >>= 1;
  }
  bits += 1;
  int num_bytes = (bits + 6) / 7;
  for (int i = 0; i < num_bytes; i++) {
    uint8_t byte = uv & 0x7f;
    uv >>= 7;
    if (i != num_bytes - 1) byte |= 0x80;
    buf_u8(b, byte);
  }
}
static uint32_t var_u64_len(uint64_t v) {
  uint32_t n = 1;
  while (v >= 0x80) {
    v >>= 7;
    n++;
  }
  return n;
}

static uint32_t load32(const uint8_t *p) {
  uint32_t v;
  memcpy(&v, p, 4);
  return v;
}
static uint64_t load64(const uint8_t *p) {
  uint64_t v;
  memcpy(&v, p, 8);
  return v;
}

/* ---- LZ4 block compression (lz4_flex 0.13.2 port) ---- */
static Buf lz4_compress(const uint8_t *input, size_t len) {
  Buf out = {0};
  const size_t MFLIMIT = 12, END_OFFSET = 6, MINMATCH = 4;
  const size_t MAX_DISTANCE = 65535;
  /* last literals helper inline via goto-free lambda
   * emulation: a flag + function-like block */
  if (len < MFLIMIT + 1) {
    size_t lit = len;
    buf_u8(&out, lit < 0xf ? (uint8_t)(lit << 4) : 0xf0);
    if (lit >= 0xf) {
      size_t n = lit - 0xf;
      while (n >= 0xff) {
        n -= 0xff;
        buf_u8(&out, 0xff);
      }
      buf_u8(&out, (uint8_t)n);
    }
    buf_push(&out, input, len);
    return out;
  }
  int use_u16 = len < 65535;
  uint32_t *table = calloc(4096, sizeof(uint32_t));
  if (!table) abort();
  /* hashAt */
#define HASH_AT(pos)                                                   \
  (use_u16                                                             \
       ? (uint32_t)((((uint32_t)load32(input + (pos)) * 2654435761u) >> \
                      16) >>                                           \
                     4) &                                              \
             4095                                                      \
       : (uint32_t)((((load64(input + (pos)) << 24) *                   \
                      889523592379ULL) >>                              \
                     48) >>                                            \
                    4) &                                               \
             4095)
  size_t end_pos_check = len - MFLIMIT;
  size_t literal_start = 0;
  size_t cur = 0;
  table[HASH_AT(0)] = 0;
  cur = 1;
  for (;;) {
    size_t candidate = 0, offset = 0;
    size_t non_match = 1 << 5;
    size_t next_cur = cur;
    for (;;) {
      size_t step = non_match >> 5;
      non_match += 1;
      cur = next_cur;
      next_cur += step;
      if (cur > end_pos_check) {
        size_t lit = len - literal_start;
        buf_u8(&out, lit < 0xf ? (uint8_t)(lit << 4) : 0xf0);
        if (lit >= 0xf) {
          size_t n = lit - 0xf;
          while (n >= 0xff) {
            n -= 0xff;
            buf_u8(&out, 0xff);
          }
          buf_u8(&out, (uint8_t)n);
        }
        buf_push(&out, input + literal_start, lit);
        free(table);
        return out;
      }
      uint32_t hash = HASH_AT(cur);
      candidate = table[hash];
      table[hash] = use_u16 ? (uint32_t)(cur & 0xffff) : (uint32_t)cur;
      if (cur - candidate > MAX_DISTANCE) continue;
      offset = cur - candidate;
      if (load32(input + candidate) == load32(input + cur)) break;
    }
    while (candidate > 0 && cur > literal_start &&
           input[cur - 1] == input[candidate - 1]) {
      cur--;
      candidate--;
    }
    size_t lit_len = cur - literal_start;
    cur += MINMATCH;
    candidate += MINMATCH;
    size_t max_match = len - (cur + END_OFFSET);
    if (len - candidate < max_match) max_match = len - candidate;
    size_t dup_len = 0;
    while (dup_len < max_match &&
           input[cur + dup_len] == input[candidate + dup_len])
      dup_len++;
    cur += dup_len;
    table[HASH_AT(cur - 2)] =
        use_u16 ? (uint32_t)((cur - 2) & 0xffff) : (uint32_t)(cur - 2);
    uint8_t token = lit_len < 0xf ? (uint8_t)(lit_len << 4) : 0xf0;
    token |= dup_len < 0xf ? (uint8_t)dup_len : 0xf;
    buf_u8(&out, token);
    if (lit_len >= 0xf) {
      size_t n = lit_len - 0xf;
      while (n >= 0xff) {
        n -= 0xff;
        buf_u8(&out, 0xff);
      }
      buf_u8(&out, (uint8_t)n);
    }
    buf_push(&out, input + literal_start, lit_len);
    buf_u8(&out, (uint8_t)(offset & 0xff));
    buf_u8(&out, (uint8_t)((offset >> 8) & 0xff));
    if (dup_len >= 0xf) {
      size_t n = dup_len - 0xf;
      while (n >= 0xff) {
        n -= 0xff;
        buf_u8(&out, 0xff);
      }
      buf_u8(&out, (uint8_t)n);
    }
    literal_start = cur;
  }
#undef HASH_AT
}

/* ---- writer ---- */
struct ClFstWriter {
  FILE *fp;
  long pos;
  const ClTraceDef *defs;
  uint32_t n_defs;
  int64_t *ids; /* per def, 1-based or -1 */
  uint32_t *signals; /* widths in id order */
  uint32_t n_signals;
  uint64_t scope_count, var_count, num_sections;
  uint32_t samples_since_flush;
  int finished;
  uint64_t buf_start_time, buf_end_time;
  uint64_t *offsets;
  uint8_t *frame, *values;
  size_t frame_len;
  uint32_t *prev_index;
  Buf *changes; /* per signal concatenated chunks */
  size_t changes_size;
  Buf time_table;
  uint32_t time_table_index;
  int first_buffer;
  size_t last_write_buf_len;
};

static void wr(ClFstWriter *w, const void *data, size_t n) {
  if (n && fwrite(data, 1, n, w->fp) != n) abort();
  w->pos += (long)n;
}
static void wr_buf(ClFstWriter *w, const Buf *b) { wr(w, b->v, b->n); }
static void wr_at(ClFstWriter *w, const void *data, size_t n, long pos) {
  if (fseek(w->fp, pos, SEEK_SET) != 0) abort();
  if (n && fwrite(data, 1, n, w->fp) != n) abort();
  if (fseek(w->fp, w->pos, SEEK_SET) != 0) abort();
}

static int compare_path(const ClTraceDef *a, const ClTraceDef *b) {
  uint32_t n = a->n_path < b->n_path ? a->n_path : b->n_path;
  for (uint32_t i = 0; i < n; i++) {
    int cmp = strcmp(a->path[i], b->path[i]);
    if (cmp) return cmp;
  }
  return (int)a->n_path - (int)b->n_path;
}
static const ClTraceDef *sort_defs;
static int cmp_def_index(const void *pa, const void *pb) {
  uint32_t a = *(const uint32_t *)pa, b = *(const uint32_t *)pb;
  return compare_path(&sort_defs[a], &sort_defs[b]);
}

static int var_type_of(int32_t kind) {
  if (kind == 3) return 28;
  if (kind == 1) return 22;
  return 22; /* twoStateNonEnum */
}

ClFstWriter *cl_fst_create(const char *path, const ClTraceDef *defs,
                           uint32_t n_defs, uint64_t start_time,
                           const char *const *scope_keys,
                           const char *const *scope_components,
                           uint32_t n_scopes, char *err, size_t err_len) {
  ClFstWriter *w = calloc(1, sizeof(*w));
  if (!w) abort();
  w->defs = defs;
  w->n_defs = n_defs;
  w->fp = fopen(path, "wb");
  if (!w->fp) {
    snprintf(err, err_len, "trace_fst: cannot open %s", path);
    free(w);
    return NULL;
  }
  w->ids = malloc(sizeof(int64_t) * (n_defs ? n_defs : 1));
  for (uint32_t i = 0; i < n_defs; i++) w->ids[i] = -1;

  char date[64];
  snprintf(date, sizeof(date), "%llds since epoch",
           (long long)time(NULL));
  Buf head = {0};
  buf_u8(&head, 0);
  buf_u64be(&head, 329);
  buf_u64be(&head, 0);
  buf_u64be(&head, 0);
  double e = 2.718281828459045;
  uint64_t ebits;
  memcpy(&ebits, &e, 8);
  for (int i = 0; i < 8; i++) buf_u8(&head, (uint8_t)(ebits >> (8 * i)));
  buf_u64be(&head, 0);
  buf_u64be(&head, 0);
  buf_u64be(&head, 0);
  buf_u64be(&head, 0);
  buf_u64be(&head, 0);
  buf_u8(&head, (uint8_t)-9);
  buf_cstr_fixed(&head, "ratchet 0.1.0", 128);
  buf_cstr_fixed(&head, date, 119);
  buf_u8(&head, 0);
  buf_u64be(&head, start_time);
  wr_buf(w, &head);
  free(head.v);

  uint32_t *selected = malloc(sizeof(uint32_t) * (n_defs ? n_defs : 1));
  for (uint32_t i = 0; i < n_defs; i++) selected[i] = i;
  sort_defs = defs;
  qsort(selected, n_defs, sizeof(uint32_t), cmp_def_index);

  Buf hier = {0};
  char **scope_stack = NULL;
  uint32_t scope_depth = 0, scope_cap = 0;
  uint32_t *signals = NULL;
  uint32_t n_signals = 0, signals_cap = 0;
  for (uint32_t si = 0; si < n_defs; si++) {
    uint32_t i = selected[si];
    const ClTraceDef *def = &defs[i];
    const char *var_name = def->path[def->n_path - 1];
    uint32_t scope_len = def->n_path - 1;
    uint32_t common = 0;
    while (common < scope_depth && common < scope_len &&
           strcmp(scope_stack[common], def->path[common]) == 0)
      common++;
    while (scope_depth > common) {
      buf_u8(&hier, 255);
      scope_depth--;
    }
    while (scope_depth < scope_len) {
      const char *seg = def->path[scope_depth];
      if (scope_depth == scope_cap) {
        scope_cap = scope_cap ? scope_cap * 2 : 16;
        scope_stack = realloc(scope_stack, scope_cap * sizeof(char *));
        if (!scope_stack) abort();
      }
      scope_stack[scope_depth++] = (char *)seg;
      /* scope key: segments joined with \x01 */
      Buf key = {0};
      for (uint32_t k = 0; k < scope_depth; k++) {
        if (k) buf_u8(&key, 1);
        buf_push(&key, scope_stack[k], strlen(scope_stack[k]));
      }
      buf_u8(&key, 0);
      const char *component = "";
      for (uint32_t k = 0; k < n_scopes; k++)
        if (strcmp(scope_keys[k], (char *)key.v) == 0)
          component = scope_components[k];
      free(key.v);
      buf_u8(&hier, 254);
      buf_u8(&hier, component[0] ? 0 : 6);
      buf_cstr(&hier, seg);
      buf_cstr(&hier, component);
      w->scope_count++;
    }
    char fst_name[1024];
    if (def->width > 1)
      snprintf(fst_name, sizeof(fst_name), "%s[%u:0]", var_name,
               def->width - 1);
    else
      snprintf(fst_name, sizeof(fst_name), "%s", var_name);
    buf_u8(&hier, (uint8_t)var_type_of(def->kind));
    buf_u8(&hier, 0);
    buf_cstr(&hier, fst_name);
    buf_var_u64(&hier, def->width);
    buf_var_u64(&hier, 0);
    w->var_count++;
    if (n_signals == signals_cap) {
      signals_cap = signals_cap ? signals_cap * 2 : 1024;
      signals = realloc(signals, signals_cap * sizeof(uint32_t));
      if (!signals) abort();
    }
    signals[n_signals++] = def->width;
    w->ids[i] = n_signals;
  }
  while (scope_depth) {
    buf_u8(&hier, 255);
    scope_depth--;
  }
  free(scope_stack);
  free(selected);
  w->signals = signals;
  w->n_signals = n_signals;

  Buf compressed = lz4_compress(hier.v, hier.n);
  Buf hb = {0};
  buf_u8(&hb, 6);
  long hier_start = w->pos + 1;
  buf_u64be(&hb, 0);
  buf_u64be(&hb, hier.n);
  wr_buf(w, &hb);
  free(hb.v);
  wr_buf(w, &compressed);
  free(compressed.v);
  Buf len_buf = {0};
  buf_u64be(&len_buf, (uint64_t)(w->pos - hier_start));
  wr_at(w, len_buf.v, len_buf.n, hier_start);
  free(len_buf.v);
  free(hier.v);

  Buf geo = {0};
  buf_u8(&geo, 3);
  long geo_start = w->pos + 1;
  buf_u64be(&geo, 0);
  buf_u64be(&geo, 0);
  buf_u64be(&geo, n_signals);
  for (uint32_t i = 0; i < n_signals; i++)
    buf_var_u64(&geo, signals[i] == 0 ? 0xffffffffULL : signals[i]);
  wr_buf(w, &geo);
  free(geo.v);
  long geo_len = w->pos - geo_start;
  Buf geo_fix = {0};
  buf_u64be(&geo_fix, (uint64_t)geo_len);
  buf_u64be(&geo_fix, (uint64_t)(geo_len - 24));
  wr_at(w, geo_fix.v, geo_fix.n, geo_start);
  free(geo_fix.v);

  w->offsets = malloc(sizeof(uint64_t) * (n_signals ? n_signals : 1));
  uint64_t off = 0;
  for (uint32_t i = 0; i < n_signals; i++) {
    w->offsets[i] = off;
    off += signals[i];
  }
  w->frame_len = (size_t)off;
  w->frame = malloc(off ? (size_t)off : 1);
  w->values = malloc(off ? (size_t)off : 1);
  memset(w->frame, 'x', (size_t)off);
  memset(w->values, 'x', (size_t)off);
  w->prev_index = calloc(n_signals ? n_signals : 1, sizeof(uint32_t));
  w->changes = calloc(n_signals ? n_signals : 1, sizeof(Buf));
  if (!w->offsets || !w->frame || !w->values || !w->prev_index ||
      !w->changes)
    abort();
  w->first_buffer = 1;
  return w;
}

static size_t buffer_size(ClFstWriter *w) {
  return w->time_table.n + w->last_write_buf_len +
         (size_t)w->n_signals * 4 + w->changes_size;
}

static void write_one_bit(Buf *out, uint32_t delta, uint8_t value) {
  if (value == '0' || value == '1') {
    buf_var_u64(out, ((uint64_t)delta << 2) | ((uint64_t)(value - '0') << 1));
    return;
  }
  int enc;
  switch (value) {
    case 'x': case 'X': enc = 0; break;
    case 'z': case 'Z': enc = 1; break;
    case 'h': case 'H': enc = 2; break;
    case 'u': case 'U': enc = 3; break;
    case 'w': case 'W': enc = 4; break;
    case 'l': case 'L': enc = 5; break;
    case '-': enc = 6; break;
    default: abort();
  }
  buf_var_u64(out, ((uint64_t)delta << 4) | ((uint64_t)enc << 1) | 1);
}
static void write_multi_bit(Buf *out, uint32_t delta, const char *values,
                            uint32_t len) {
  int digital = 1;
  for (uint32_t i = 0; i < len; i++)
    if (values[i] != '0' && values[i] != '1') digital = 0;
  buf_var_u64(out, ((uint64_t)delta << 1) | (digital ? 0 : 1));
  if (digital) {
    uint8_t wip = 0;
    for (uint32_t i = 0; i < len; i++) {
      int bit = values[i] - '0';
      int bit_id = 7 - (int)(i & 7);
      wip |= (uint8_t)(bit << bit_id);
      if (bit_id == 0) {
        buf_u8(out, wip);
        wip = 0;
      }
    }
    if (len % 8) buf_u8(out, wip);
  } else {
    buf_push(out, values, len);
  }
}

static uint64_t flush_section(ClFstWriter *w) {
  long start = w->pos + 1;
  Buf head = {0};
  buf_u8(&head, 8);
  buf_u64be(&head, 0);
  buf_u64be(&head, w->buf_start_time);
  buf_u64be(&head, w->buf_end_time);
  buf_u64be(&head, 0);
  wr_buf(w, &head);
  free(head.v);
  Buf frame_head = {0};
  buf_var_u64(&frame_head, w->frame_len);
  buf_var_u64(&frame_head, w->frame_len);
  buf_var_u64(&frame_head, w->n_signals);
  wr_buf(w, &frame_head);
  free(frame_head.v);
  wr(w, w->frame, w->frame_len);
  uint64_t memory_required = 0;
  Buf vc_head = {0};
  buf_var_u64(&vc_head, w->n_signals);
  buf_u8(&vc_head, 0x34);
  wr_buf(w, &vc_head);
  free(vc_head.v);
  Buf offsets = {0};
  uint64_t zero_count = 0;
  long prev_offset = w->pos - 1;
  for (uint32_t idx = 0; idx < w->n_signals; idx++) {
    Buf *data = &w->changes[idx];
    if (!data->n) {
      zero_count++;
      continue;
    }
    if (zero_count) {
      buf_var_u64(&offsets, zero_count << 1);
      zero_count = 0;
    }
    long data_start = w->pos;
    memory_required += data->n;
    if (data->n < 32) {
      Buf b = {0};
      buf_var_u64(&b, 0);
      wr_buf(w, &b);
      free(b.v);
      wr_buf(w, data);
    } else {
      Buf compressed = lz4_compress(data->v, data->n);
      if (compressed.n < data->n) {
        Buf b = {0};
        buf_var_u64(&b, data->n);
        wr_buf(w, &b);
        free(b.v);
        wr_buf(w, &compressed);
      } else {
        Buf b = {0};
        buf_var_u64(&b, 0);
        wr_buf(w, &b);
        free(b.v);
        wr_buf(w, data);
      }
      free(compressed.v);
    }
    int64_t offset_delta = data_start - prev_offset;
    buf_var_i64(&offsets, (offset_delta << 1) | 1);
    prev_offset = data_start;
  }
  if (zero_count) buf_var_u64(&offsets, zero_count << 1);
  wr_buf(w, &offsets);
  Buf tail = {0};
  buf_u64be(&tail, offsets.n);
  wr_buf(w, &tail);
  free(tail.v);
  free(offsets.v);
  /* time table */
  Buf *tt = &w->time_table;
  uLongf bound = compressBound((uLong)tt->n);
  uint8_t *compressed = malloc(bound ? bound : 1);
  if (!compressed) abort();
  uLongf compressed_len = bound;
  int zrc = compress2(compressed, &compressed_len, tt->v, (uLong)tt->n, 3);
  Buf tt_tail = {0};
  if (zrc != Z_OK || compressed_len >= tt->n) {
    wr_buf(w, tt);
    buf_u64be(&tt_tail, tt->n);
    buf_u64be(&tt_tail, tt->n);
  } else {
    wr(w, compressed, compressed_len);
    buf_u64be(&tt_tail, tt->n);
    buf_u64be(&tt_tail, compressed_len);
  }
  free(compressed);
  buf_u64be(&tt_tail, tt->n == 0 ? 0 : w->time_table_index + 1);
  wr_buf(w, &tt_tail);
  free(tt_tail.v);
  Buf fix = {0};
  buf_u64be(&fix, (uint64_t)(w->pos - start));
  wr_at(w, fix.v, fix.n, start);
  free(fix.v);
  Buf mem_fix = {0};
  buf_u64be(&mem_fix, memory_required);
  wr_at(w, mem_fix.v, mem_fix.n, start + 24);
  free(mem_fix.v);
  w->num_sections++;
  w->time_table_index = 0;
  memset(w->prev_index, 0, sizeof(uint32_t) * w->n_signals);
  w->buf_start_time = w->buf_end_time;
  w->time_table.n = 0;
  for (uint32_t i = 0; i < w->n_signals; i++) w->changes[i].n = 0;
  w->changes_size = 0;
  w->first_buffer = 0;
  return w->buf_end_time;
}

int cl_fst_sample(ClFstWriter *w, uint64_t cycle, char *const *values,
                  char *err, size_t err_len) {
  /* time change */
  if (cycle < w->buf_end_time) {
    snprintf(err, err_len, "time decreased from %llu to %llu",
             (unsigned long long)w->buf_end_time,
             (unsigned long long)cycle);
    return 1;
  }
  if (cycle != w->buf_end_time) {
    int first_step = w->time_table.n == 0;
    if (first_step)
      memcpy(w->frame, w->values, w->frame_len);
    else
      w->time_table_index++;
    uint64_t delta_to = first_step ? 0 : w->buf_end_time;
    buf_var_u64(&w->time_table, cycle - delta_to);
    w->buf_end_time = cycle;
  }
  for (uint32_t i = 0; i < w->n_defs; i++) {
    int64_t id = w->ids[i];
    if (id < 0) continue;
    uint32_t idx = (uint32_t)id - 1;
    uint32_t len = w->signals[idx];
    uint64_t start = w->offsets[idx];
    const char *value = values[i];
    int first_step = w->time_table.n == 0;
    if (first_step && w->first_buffer) {
      memcpy(w->values + start, value, len);
      continue;
    }
    if (memcmp(w->values + start, value, len) == 0) continue;
    memcpy(w->values + start, value, len);
    uint32_t delta = w->time_table_index - w->prev_index[idx];
    Buf enc = {0};
    if (len == 1)
      write_one_bit(&enc, delta, (uint8_t)value[0]);
    else
      write_multi_bit(&enc, delta, value, len);
    buf_push(&w->changes[idx], enc.v, enc.n);
    w->changes_size += 4 + var_u64_len(enc.n) + enc.n;
    w->last_write_buf_len = enc.n;
    free(enc.v);
    w->prev_index[idx] = w->time_table_index;
  }
  w->samples_since_flush++;
  if (w->samples_since_flush >= 1024 ||
      buffer_size(w) > 8 * 1024 * 1024) {
    flush_section(w);
    w->samples_since_flush = 0;
  }
  return 0;
}

void cl_fst_finish(ClFstWriter *w) {
  if (w->finished) return;
  w->finished = 1;
  uint64_t end_time = flush_section(w);
  Buf fix = {0};
  buf_u64be(&fix, end_time);
  wr_at(w, fix.v, fix.n, 17);
  free(fix.v);
  Buf counts = {0};
  buf_u64be(&counts, w->scope_count);
  buf_u64be(&counts, w->var_count);
  buf_u64be(&counts, w->n_signals);
  buf_u64be(&counts, w->num_sections);
  wr_at(w, counts.v, counts.n, 41);
  free(counts.v);
  fclose(w->fp);
  free(w->ids);
  free(w->signals);
  free(w->offsets);
  free(w->frame);
  free(w->values);
  free(w->prev_index);
  for (uint32_t i = 0; i < w->n_signals; i++) free(w->changes[i].v);
  free(w->changes);
  free(w->time_table.v);
  free(w);
}
