//! Counterexample -> FST waveform export.
//!
//! A solver SAT verdict carries a model: assignments to
//! `name@cycle` variables. [`TransitionSystem::counterexample_trace`]
//! replays that witness concretely (witness inputs through
//! `eval_tick`, starting from the model's cycle-0 boundary
//! state when present, else the encoded init), so the trace
//! shows the state/inputs/outputs/leaves the transition
//! system itself computes — not raw solver assignments, which
//! may omit don't-cares. [`CexTrace::write_fst`] writes the
//! trace as an FST waveform openable in WHAT/GTKWave: one
//! scope per signal class under the component scope, a `clk`
//! toggling at half-cycle times (1 ns timescale, posedge at
//! odd times), and a `violation` marker asserted for the
//! whole first violating cycle. Per-obligation-class flags
//! and a `legal` flag ride along so the viewer shows *which*
//! obligation fired and whether the tick was legal stimulus.
//!
//! The final row (cycle = depth) is the boundary state after
//! the last tick; inputs/outputs/leaves hold their last-cycle
//! values there (waveform hold convention), and `violation`
//! is deasserted.

use crate::smt::{Expr, Sort};
use crate::ts::TransitionSystem;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

/// One waveform signal: hierarchy path (last segment is the
/// variable name) and width in bits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CexSignal {
    pub path: Vec<String>,
    pub width: u32,
}

impl CexSignal {
    pub fn dotted(&self) -> String {
        self.path.join(".")
    }
}

/// A replayed counterexample trace: `cycles[t][i]` is signal
/// `i`'s value during cycle `t`, for `t` in `0..=depth`.
#[derive(Clone, Debug)]
pub struct CexTrace {
    pub name: String,
    pub signals: Vec<CexSignal>,
    pub cycles: Vec<Vec<u128>>,
    /// First cycle where `bad` (or any obligation class, when
    /// no explicit `bad` was given) fired, if any.
    pub violation_cycle: Option<usize>,
    /// Obligation classes violated per cycle (`violated[t]`,
    /// empty for the final boundary row).
    pub violated: Vec<Vec<String>>,
    /// Whether each tick's stimulus was legal (`legal[t]`,
    /// `true` for the final boundary row).
    pub legal: Vec<bool>,
}

impl CexTrace {
    pub fn depth(&self) -> usize {
        self.cycles.len().saturating_sub(1)
    }

    pub fn signal_index(&self, dotted: &str) -> Option<usize> {
        self.signals.iter().position(|s| s.dotted() == dotted)
    }

    pub fn value(&self, dotted: &str, cycle: usize) -> Option<u128> {
        let i = self.signal_index(dotted)?;
        self.cycles.get(cycle).map(|row| row[i])
    }

    /// Write the trace as FST. Times are half-cycles at a
    /// 1 ns timescale: cycle `t` spans times `2t` (clk low)
    /// to `2t+1` (clk high, the posedge), matching the
    /// simulator trace convention so WHAT/GTKWave show the
    /// same clocking. Width > 1 variables carry the
    /// `[msb:0]` range in their FST name (WHAT/KDB contract,
    /// same as `Sim::trace_fst`).
    pub fn write_fst(&self, path: impl AsRef<Path>) -> std::io::Result<()> {
        use fst_writer::{
            FstFileType, FstInfo, FstScopeType, FstSignalType, FstVarDirection, FstVarType,
        };
        let to_io = |e: fst_writer::FstWriteError| {
            std::io::Error::new(std::io::ErrorKind::Other, e.to_string())
        };
        let date = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| format!("{}s since epoch", d.as_secs()))
            .unwrap_or_default();
        let info = FstInfo {
            start_time: 0,
            timescale_exponent: -9,
            version: concat!("ratchet-formal ", env!("CARGO_PKG_VERSION")).to_string(),
            date,
            file_type: FstFileType::Verilog,
        };
        let mut header = fst_writer::open_fst(path.as_ref(), &info).map_err(to_io)?;
        // Signals are already in scope-sorted order by
        // construction; sort defensively so scopes nest.
        let mut order: Vec<usize> = (0..self.signals.len()).collect();
        order.sort_by(|&a, &b| self.signals[a].path.cmp(&self.signals[b].path));
        let mut ids: Vec<Option<fst_writer::FstSignalId>> = vec![None; self.signals.len()];
        let mut scope_stack: Vec<String> = Vec::new();
        for &i in &order {
            let def = &self.signals[i];
            let (var_name, scope_path) =
                def.path.split_last().expect("signal path non-empty");
            let mut common = 0;
            while common < scope_stack.len()
                && common < scope_path.len()
                && scope_stack[common] == scope_path[common]
            {
                common += 1;
            }
            while scope_stack.len() > common {
                header.up_scope().map_err(to_io)?;
                scope_stack.pop();
            }
            while scope_stack.len() < scope_path.len() {
                let seg = scope_path[scope_stack.len()].clone();
                scope_stack.push(seg.clone());
                let scope_type = if scope_stack.len() == 1 {
                    FstScopeType::Module
                } else {
                    FstScopeType::Struct
                };
                header.scope(&seg, "", scope_type).map_err(to_io)?;
            }
            let fst_name = if def.width > 1 {
                format!("{var_name}[{}:0]", def.width - 1)
            } else {
                var_name.clone()
            };
            let id = header
                .var(
                    &fst_name,
                    FstSignalType::bit_vec(def.width),
                    FstVarType::Bit,
                    FstVarDirection::Implicit,
                    None,
                )
                .map_err(to_io)?;
            ids[i] = Some(id);
        }
        while !scope_stack.is_empty() {
            header.up_scope().map_err(to_io)?;
            scope_stack.pop();
        }
        let mut writer = header.finish().map_err(to_io)?;
        let clk = self.signal_index(&format!("{}.clk", sanitize(&self.name)));
        for (t, row) in self.cycles.iter().enumerate() {
            for half in 0..2u64 {
                writer.time_change(2 * t as u64 + half).map_err(to_io)?;
                for (i, def) in self.signals.iter().enumerate() {
                    let v = if Some(i) == clk { half as u128 } else { row[i] };
                    let leaf: Vec<u8> = (0..def.width)
                        .map(|k| {
                            let bit = def.width - 1 - k;
                            if bit < 128 && (v >> bit) & 1 == 1 {
                                b'1'
                            } else {
                                b'0'
                            }
                        })
                        .collect();
                    writer
                        .signal_change(ids[i].expect("declared"), &leaf)
                        .map_err(to_io)?;
                }
            }
        }
        let mut out = writer.finish().map_err(to_io)?;
        use std::io::Write;
        out.flush()
    }
}

fn sanitize(name: &str) -> String {
    let s: String = name
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect();
    if s.is_empty() || s.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        format!("_{s}")
    } else {
        s
    }
}

/// Split a census name into scope segments on `.`, sanitizing
/// each segment for FST.
fn path_segments(name: &str) -> Vec<String> {
    name.split('.').map(sanitize).collect()
}

fn sort_width(sort: Sort, values: &[u128]) -> u32 {
    match sort {
        Sort::Bool => 1,
        Sort::Bv(w) => w.max(1),
        Sort::Int => {
            // Count-like projections: nonnegative and small in
            // practice. A negative model value arrives as
            // two's-complement u128; show the full width then.
            if values.iter().any(|&v| v >= (1u128 << 127)) {
                128
            } else {
                let bits = values
                    .iter()
                    .map(|&v| 128 - v.leading_zeros())
                    .max()
                    .unwrap_or(0);
                bits.max(32)
            }
        }
    }
}

impl TransitionSystem {
    /// Replay a solver model as a counterexample trace.
    ///
    /// `depth` is the unroll depth the model came from.
    /// `bad`, when given, is the one-tick bad expression whose
    /// first firing cycle the `violation` marker shows; when
    /// `None`, the marker shows the first cycle any safety
    /// obligation class fires. Replay starts from the model's
    /// cycle-0 boundary state where present (induction-step
    /// models), else the encoded init (BMC models).
    pub fn counterexample_trace(
        &self,
        model: &BTreeMap<String, u128>,
        depth: usize,
        bad: Option<&Expr>,
    ) -> CexTrace {
        let top = sanitize(&self.name);
        let init = self.initial_state();
        let mut state: BTreeMap<String, u128> = self
            .state
            .iter()
            .map(|v| {
                let val = model
                    .get(&format!("{}@0", v.name))
                    .copied()
                    .unwrap_or_else(|| init.get(&v.name).copied().unwrap_or(0));
                (v.name.clone(), val)
            })
            .collect();
        let witness = self.witness_inputs(model, depth);

        // Per-cycle raw values keyed by signal slot, filled
        // class by class below. Slot order = signal order.
        struct Slot {
            path: Vec<String>,
            sort: Sort,
        }
        let mut slots: Vec<Slot> = Vec::new();
        let mut seen: BTreeSet<Vec<String>> = BTreeSet::new();
        let mut add_slot = |slots: &mut Vec<Slot>, path: Vec<String>, sort: Sort| {
            let mut p = path;
            if !seen.insert(p.clone()) {
                let mut n = 2;
                loop {
                    let mut q = p.clone();
                    let last = q.last_mut().expect("path");
                    *last = format!("{last}_{n}");
                    if seen.insert(q.clone()) {
                        p = q;
                        break;
                    }
                    n += 1;
                }
            }
            slots.push(Slot { path: p, sort });
        };
        add_slot(&mut slots, vec![top.clone(), "clk".into()], Sort::Bool);
        add_slot(&mut slots, vec![top.clone(), "violation".into()], Sort::Bool);
        add_slot(&mut slots, vec![top.clone(), "legal".into()], Sort::Bool);
        let state_base = slots.len();
        for v in &self.state {
            let mut p = vec![top.clone(), "state".into()];
            p.extend(path_segments(&v.name));
            add_slot(&mut slots, p, v.sort);
        }
        let input_base = slots.len();
        for v in &self.inputs {
            let mut p = vec![top.clone(), "inputs".into()];
            p.extend(path_segments(&v.name));
            add_slot(&mut slots, p, v.sort);
        }
        let output_base = slots.len();
        for (n, e) in &self.outputs {
            let mut p = vec![top.clone(), "outputs".into()];
            p.extend(path_segments(n));
            add_slot(&mut slots, p, e.sort());
        }
        let leaf_base = slots.len();
        for (n, e) in &self.leaves {
            let mut p = vec![top.clone(), "leaves".into()];
            p.extend(path_segments(n));
            add_slot(&mut slots, p, e.sort());
        }
        let obligation_base = slots.len();
        for (n, _) in &self.obligations {
            let mut p = vec![top.clone(), "obligations".into()];
            p.extend(path_segments(n));
            add_slot(&mut slots, p, Sort::Bool);
        }

        let mut cycles: Vec<Vec<u128>> = Vec::with_capacity(depth + 1);
        let mut violated: Vec<Vec<String>> = Vec::with_capacity(depth + 1);
        let mut legal: Vec<bool> = Vec::with_capacity(depth + 1);
        let mut violation_cycle: Option<usize> = None;
        let mut held: Vec<u128> = vec![0; slots.len()];
        for t in 0..depth {
            let inputs = &witness[t];
            let (env, next, outputs, tick_legal, tick_violated) =
                self.eval_tick(&state, inputs);
            let fired = match bad {
                Some(b) => b.eval(&env) != 0,
                None => !tick_violated.is_empty(),
            };
            if fired && violation_cycle.is_none() {
                violation_cycle = Some(t);
            }
            let mut row = vec![0u128; slots.len()];
            row[1] = u128::from(violation_cycle == Some(t));
            row[2] = u128::from(tick_legal);
            for (i, v) in self.state.iter().enumerate() {
                row[state_base + i] = state.get(&v.name).copied().unwrap_or(0);
            }
            for (i, v) in self.inputs.iter().enumerate() {
                row[input_base + i] = inputs.get(&v.name).copied().unwrap_or(0);
            }
            for (i, (n, _)) in self.outputs.iter().enumerate() {
                row[output_base + i] = outputs.get(n).copied().unwrap_or(0);
            }
            for (i, (_, e)) in self.leaves.iter().enumerate() {
                row[leaf_base + i] = e.eval(&env);
            }
            for (i, (n, _)) in self.obligations.iter().enumerate() {
                row[obligation_base + i] = u128::from(tick_violated.contains(n));
            }
            held = row.clone();
            cycles.push(row);
            violated.push(tick_violated);
            legal.push(tick_legal);
            state = next;
        }
        // Final boundary row: state after the last tick,
        // inputs/outputs/leaves held, marker deasserted.
        let mut row = held;
        row[1] = 0;
        row[2] = 1;
        for (i, v) in self.state.iter().enumerate() {
            row[state_base + i] = state.get(&v.name).copied().unwrap_or(0);
        }
        for i in obligation_base..slots.len() {
            row[i] = 0;
        }
        cycles.push(row);
        violated.push(Vec::new());
        legal.push(true);

        let signals: Vec<CexSignal> = slots
            .iter()
            .enumerate()
            .map(|(i, s)| {
                let values: Vec<u128> = cycles.iter().map(|r| r[i]).collect();
                CexSignal {
                    path: s.path.clone(),
                    width: sort_width(s.sort, &values),
                }
            })
            .collect();
        CexTrace {
            name: self.name.clone(),
            signals,
            cycles,
            violation_cycle,
            violated,
            legal,
        }
    }

    /// Replay `model` and write it as an FST waveform at
    /// `path`, returning the trace for inspection. See
    /// [`TransitionSystem::counterexample_trace`].
    pub fn write_counterexample_fst(
        &self,
        model: &BTreeMap<String, u128>,
        depth: usize,
        bad: Option<&Expr>,
        path: impl AsRef<Path>,
    ) -> std::io::Result<CexTrace> {
        let trace = self.counterexample_trace(model, depth, bad);
        trace.write_fst(path)?;
        Ok(trace)
    }

    /// Differential replay check: every boundary-state and
    /// input value the model actually assigns must equal the
    /// replayed trace. Returns mismatch descriptions (empty =
    /// replay agrees with the solver witness). A mismatch
    /// means the model is not a trace of this transition
    /// system (wrong depth, stale encoding, or solver model
    /// for a different query) — the FST would mislead.
    pub fn counterexample_replay_mismatches(
        &self,
        model: &BTreeMap<String, u128>,
        trace: &CexTrace,
    ) -> Vec<String> {
        let top = sanitize(&self.name);
        let mut out = Vec::new();
        let mut check = |class: &str, name: &str, t: usize| {
            if let Some(&want) = model.get(&format!("{name}@{t}")) {
                let dotted = format!(
                    "{top}.{class}.{}",
                    path_segments(name).join(".")
                );
                match trace.value(&dotted, t) {
                    Some(got) if got == want => {}
                    Some(got) => out.push(format!(
                        "{name}@{t}: model {want} != replay {got}"
                    )),
                    None => out.push(format!("{name}@{t}: no trace signal {dotted}")),
                }
            }
        };
        for t in 0..=trace.depth() {
            for v in &self.state {
                check("state", &v.name, t);
            }
            if t < trace.depth() {
                for v in &self.inputs {
                    check("inputs", &v.name, t);
                }
            }
        }
        out
    }
}
