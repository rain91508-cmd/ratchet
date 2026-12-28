---
name: ratchet-wellen
description: Query FST waveforms and Ratchet KDB design databases with wellen-cli: scopes, signal matching, time/range values, KDB metadata, drivers, fanout, types, modules, waveform/KDB mapping, driver cones, trace paths, JSON summaries, and stdio MCP server mode. Use when inspecting generated KDB/FST files or validating Ratchet KDB output.
---

# Ratchet Wellen CLI

`wellen-cli` reads FST waveforms and Ratchet KDB files. It supports one file or both:
with both files it builds a waveform/KDB mapping and lets either name resolve to the other.
Every `--json` query returns a standard `summary` envelope, and `--mcp` exposes the same
queries as a stdio MCP server.

## Quick start

Generate the pipeline KDB/FST pair from the ratchet repo:

```sh
cargo run -p ratchet-kdb --example pipeline_kdb -- /tmp/kdb
```

Build and run `wellen-cli` (binary is `target/debug/wellen-cli`):

```sh
cd /data/home/wellen-cli && cargo build
WELLEN=/data/home/wellen-cli/target/debug/wellen-cli
```

Basic queries (`--help` / `-h` prints the full flag list):

```sh
$WELLEN /tmp/kdb/pipeline.fst --list-scopes --json
$WELLEN /tmp/kdb/pipeline.kdb --signal TOP.fetch.pc --json
$WELLEN --fst /tmp/kdb/pipeline.fst --kdb /tmp/kdb/pipeline.kdb \
  --wave-hier '' --kdb-hier TOP --map --json
```

The pipeline FST has no `TOP.` prefix; the KDB has a synthetic `TOP.` root. Use
`--wave-hier '' --kdb-hier TOP` for this pair. KDB query paths accept either
`TOP.fetch.pc` or `fetch.pc`; mapping roots handle prefix differences.

## File selection

| Form | Meaning |
|---|---|
| `<file>` | Positional FST or KDB; auto-detected by `CWDK` magic |
| `--fst <path>` | FST waveform file |
| `--kdb <path>` | KDB design database |
| both `--fst` and `--kdb` | Mapping integration: waveform queries resolve KDB names; KDB queries resolve waveform names |

`--wave-hier <path>` and `--kdb-hier <path>` must be supplied together and require both
files. They strip hierarchy roots before matching; trailing `[msb:lsb]` suffixes are
stripped for base-name matching.

## FST waveform queries

| Flag | Meaning |
|---|---|
| `--list-scopes` | List scopes |
| `--match <substr>` | Substring filter; repeatable; omit to match all |
| `--max-vars <N>` | Max vars/signals listed (default `512`) |
| `--at-time <idx>` | Values at one time-table index |
| `--range <s> <e> <step>` | Values across a time range |
| `--changes-only` | Only ticks where a matched var changed |
| `--non-zero-only` | Only non-zero/non-X values |
| `--group-by-time` | Text output: one line per tick (JSON stays structured) |

Examples:

```sh
$WELLEN pipeline.fst --match de_queue.count --at-time 0 --json
$WELLEN pipeline.fst --match de_queue --range 0 10 1 --changes-only --json
```

With both files, `--match` accepts FST or KDB names. KDB-only value queries report
no waveform mapping and a `no waveform mapping` warning.

## KDB queries

| Flag | Meaning |
|---|---|
| `--list-scopes` | List instance scopes and definition modules |
| `--match <substr>` | Match instance signals; repeatable; omit to match all |
| `--signal <path>` | Full signal metadata, drivers, fanout, enum literals; with `--at-time`/`--range` also waveform values if mapped |
| `--drivers <path>` | Effective driver records |
| `--fanout <path>` | Signals driven by this signal |
| `--cone <path>` / `--driver-cone <path>` | Recursive driver cone |
| `--cone-depth <N>` | Max cone depth (default `64`) |
| `--cone-max-nodes <N>` | Max cone nodes (default `4096`) |
| `--cone-comb` | Stop cone expansion at sequential edges |
| `--trace-path <from> <to>` | Data-flow paths between two signals |
| `--trace-from <path>` / `--trace-to <path>` | Alternative to `--trace-path`; both required |
| `--trace-stages <N>` | Max flop stages (default `1`) |
| `--trace-mode shortest\|all` | Path search mode (default `all`) |
| `--trace-max-paths <N>` | Max paths in `all` mode (default `100`) |
| `--trace-max-hops <N>` | Max hops in `all` mode (default `64`) |
| `--trace-max-loops <N>` | Max loops reported (default `8`) |
| `--trace-max-flop-leaves <N>` | Max flop leaves (default `1000`) |
| `--trace-max-edge-visits <N>` | Max edge visits in `all` mode (default `2000000`) |
| `--trace-max-explored <N>` | Max nodes explored per stage (default `4000000`) |
| `--types` | Type definitions and enum literals |
| `--modules` | Module definitions/instances and hierarchy metadata |

Examples:

```sh
$WELLEN pipeline.kdb --signal TOP.fetch.pc --json
$WELLEN pipeline.kdb --drivers TOP.fetch.pc --json
$WELLEN pipeline.kdb --fanout TOP.fetch.pc --json
$WELLEN pipeline.kdb --cone TOP.fetch.pc --cone-depth 8 --json
$WELLEN pipeline.kdb --trace-path TOP.fetch.pc TOP.fetch.pc_next.valid --trace-mode shortest --json
$WELLEN pipeline.kdb --types --json
$WELLEN pipeline.kdb --modules --json
```

Notes:

- `--trace-path` is structural and rejects `--at-time`/`--range`.
- `--trace-stages 1` does not cross sequential edges; use `--trace-stages 2` to cross one flop.
- `--trace-mode all` is the default and can hit caps; use `shortest` for a quick path.
- `--cone` with `--at-time`/`--range` includes values for mapped cone signals; unmapped
  signals report `no waveform mapping` and a warning.
- `--signal` with `--at-time`/`--range` includes `waveform_values` when mapped.
- KDB definition modules and global signal `0` are excluded from mapping; `--modules` and
  `--list-scopes` show them.

## Mapping

`--map` prints the waveform/KDB mapping report. It requires both files and both roots,
and cannot be combined with query flags.

| Flag | Meaning |
|---|---|
| `--map` | Print mapping report |
| `--wave-hier <path>` | Waveform hierarchy root |
| `--kdb-hier <path>` | KDB hierarchy root |
| `--min-match-ratio <f>` | Minimum match ratio (default `1.0`) |
| `--max-unmatched <N>` | Max entries listed per section (default `50`) |
| `--ignore <substr>` | Ignore signals whose full path contains substring; repeatable |

Report fields: `matched`, `width_mismatch`, `kdb_only`, `waveform_only`, `ignored`,
`ratio_waveform`, `ratio_kdb`, `match_ratio`, `min_match_ratio`, `passed`, plus signal
lists. Threshold is `matched / max(waveform_total, kdb_total)`. Exit code is nonzero when
`passed` is false; JSON is still emitted with `summary.status = "failed"`.

Without `--map`, supplying both files builds the mapping silently for query integration.

## JSON output and summary

`--json` works for every query and error path. Existing data fields are preserved and a
top-level `summary` is added:

```json
"summary": {
  "schema": "wellen-cli.query.v1",
  "query": "kdb.cone",
  "status": "success",
  "ok": true,
  "result_count": 295,
  "result_unit": "signals",
  "reason": null,
  "warnings": ["cycles truncated"],
  "truncated": true
}
```

- `status` / `ok`: `success` or `failed`.
- `result_count` / `result_unit`: total matches for match queries even when listing is
  capped; values/ticks for time queries; paths for trace; drivers/fanout/types/modules/
  scopes for their queries; `matched_signals` for mapping.
- `reason`: failure reason, otherwise `null`.
- `warnings`: truncation, unmapped signals, `no path found`, mapping counts.
- `truncated`: true when caps or truncation apply.
- `query`: stable id such as `fst.match`, `both.at_time`, `kdb.signal`, `kdb.cone`,
  `kdb.trace_path`, `map`, `cli`, or `mcp.<tool>`. Combined KDB flags join with `+` and
  use `items`.

Query/file/parse errors with `--json` emit one JSON object with a failed `summary` and
`error`; CLI argument errors also emit JSON when `--json` is present.

## MCP server mode

Start a stdio MCP server with fixed server defaults:

```sh
$WELLEN --mcp --fst /tmp/kdb/pipeline.fst --kdb /tmp/kdb/pipeline.kdb \
  --wave-hier '' --kdb-hier TOP
```

- Transport: stdio, newline-delimited JSON-RPC 2.0.
- Methods: `initialize`, `notifications/initialized`, `ping`, `tools/list`, `tools/call`.
- `--mcp` requires `--fst` and/or `--kdb`; it cannot be combined with query flags.
- Server defaults only: files and mapping roots are fixed at startup. Mapping defaults
  (`--min-match-ratio`, `--max-unmatched`, `--ignore`) may also be supplied at startup.
- Each tool call runs the existing CLI query path with `--json`; results include
  `content[0].text` (JSON string) and `structuredContent` (parsed JSON object).
- Tool/query failures return `isError: true` with a failed summary; unknown tools and
  malformed JSON return JSON-RPC errors.

### MCP tools

| Tool | Arguments |
|---|---|
| `wellen_list_scopes` | none |
| `wellen_match` | `patterns?` (string array), `max_vars?` |
| `wellen_at_time` | `time` (required), `patterns?`, `max_vars?`, `non_zero_only?` |
| `wellen_range` | `start`, `end` (required), `step?`, `patterns?`, `max_vars?`, `changes_only?`, `non_zero_only?`, `group_by_time?` |
| `wellen_signal` | `signal` (required), `at_time?`, `range?` |
| `wellen_drivers` | `signal` (required) |
| `wellen_fanout` | `signal` (required) |
| `wellen_cone` | `signal` (required), `depth?`, `max_nodes?`, `comb?`, `at_time?`, `range?` |
| `wellen_trace_path` | `from`, `to` (required), `stages?`, `mode?` (`shortest`/`all`), `max_paths?`, `max_hops?`, `max_loops?`, `max_flop_leaves?`, `max_edge_visits?`, `max_explored?` |
| `wellen_types` | none |
| `wellen_modules` | none |
| `wellen_map` | `min_match_ratio?`, `max_unmatched?`, `ignore?` (string array) |

`range` is an object `{ "start": 0, "end": 10, "step": 1 }`; `step` defaults to `1`.
`patterns` and `ignore` accept a string array (a single string is also accepted).

Example JSON-RPC exchange:

```json
{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2024-11-05"}}
{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"wellen_signal","arguments":{"signal":"TOP.fetch.pc","at_time":0}}}
```

## Agent recipes

- **Find a signal, then inspect it:** `--match <substr> --json` → `--signal <path> --json`.
- **Trace a chain:** `--signal`/`--drivers` on each hop, or `--trace-path <from> <to> --trace-mode shortest --trace-stages 2 --json`.
- **Inspect fanin:** `--cone <path> --json`; add `--at-time`/`--range` for values.
- **Check waveform/KDB alignment:** `--map --wave-hier ... --kdb-hier ... --json`; inspect `summary.status`, `matched`, `kdb_only`, `waveform_only`, `width_mismatch`.
- **Check enum types:** `--types --json` and `--signal <enum-signal> --json`; type definition width should match signal width.
- **Use from an MCP client:** start `--mcp` with fixed files; call `tools/list`, then `tools/call` with the tool names above.

## Build and tests

```sh
cd /data/home/wellen-cli
cargo test
cargo build
```

If the ratchet repo's pinned toolchain is unavailable, use `RUSTUP_TOOLCHAIN=1.99.0` for
ratchet commands. KDB generator tests live in `crates/ratchet-kdb/tests/`; the pipeline
example is `crates/ratchet-kdb/examples/pipeline_kdb.rs`.
