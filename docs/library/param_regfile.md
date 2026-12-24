# param_regfile — const-generic register file example

`ParamRegFileCL` (`src/param_regfile.rs`): entry width/depth are
const generic parameters `WIDTH`/`DEPTH` passed individually
(spec §1); a runtime value dispatches over a declared set with
`ratchet::specialize!`. No cfg record (retired v0.22). E-class
(registered ready): write commits, read is a query callee.
Authored for Ratchet; dual MIT OR Apache-2.0. Equivalence:
directed stimulus at WIDTH 8/13 through dispatch
(`tests/param_regfile.rs`).
