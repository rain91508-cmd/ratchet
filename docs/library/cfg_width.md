# cfg_width — cfg-width specialization example

`CfgRegFileCL` (`src/cfg_width.rs`): entry width/depth are plain
config fields used in type position (`Bits<{cfg.width}>`,
`[Bits<{cfg.width}>; cfg.depth]`), lifted to const generic
parameters `WIDTH`/`DEPTH` (spec §1). E-class (registered ready):
write commits, read is a query callee. Authored for Ratchet;
dual MIT OR Apache-2.0. Equivalence: directed stimulus at
WIDTH 8/13 through `ratchet::specialize!` dispatch
(`tests/cfg_width.rs`), specialization recording asserted.
