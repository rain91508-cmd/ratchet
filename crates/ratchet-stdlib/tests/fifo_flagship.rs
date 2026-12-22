//! Tests for `ratchet_stdlib::fifo_flagship` (tranche item 7:
//! PULP `cc_fifo`/`cc_stream_fifo`, OpenTitan `prim_fifo_sync`).
//!
//! Equivalence judge: stimulus replay against the unmodified
//! original SystemVerilog under Verilator 5.020
//! (`--binary --timing`), 220 cycles per configuration
//! (directed fill / push-when-full-with-pop / drain /
//! flush / clr phases, then seeded-random phases). Each
//! embedded vector packs one cycle.
//!
//! `cc_*` vectors: bit0 push/valid_i, bit1 pop/ready_i,
//! bit2 flush_i, bit3 clr_i, bits[11:4] data_i, bit12
//! full_o/ready_o, bit13 empty_o/valid_o, bits[17:14] usage_o,
//! bits[25:18] data_o, bit26 data_o known (always 1 under
//! Verilator 2-state). `data_o` is compared through `peek`
//! only when not empty (masked otherwise).
//!
//! `prim_*` vectors: bit0 wvalid_i, bit1 rready_i, bit2 clr_i,
//! bits[10:3] wdata_i, bit11 wready_o, bit12 rvalid_o, bit13
//! full_o, bits[17:14] depth_o, bits[25:18] rdata_o, bit26
//! err_o, bit27 rdata_o known. Cycle 0 is the first cycle
//! after reset deassertion, so the `Depth >= 2` under-reset
//! cycle is in the trace. The Depth 0 trace is replayed
//! against the P-class passthrough type with only the
//! expressible checks (no `wready_o`).
//!
//! Golden-model runs (independent `VecDeque` / pointer models
//! below, from the RTL equations) cover further depths,
//! payload types, and parameter combinations; replay under
//! several sched seeds checks schedule invariance.

use ratchet::{bind, Bits, Caller, Sim};
use ratchet_stdlib::fifo_flagship::{
    CcFifoCL, CcFifoFallThroughCL, CcStreamFifoCL, CcStreamFifoFallThroughCL,
    PrimFifoPassthroughCL, PrimFifoSyncCL,
};
use std::collections::VecDeque;

const PRIM_D4_PASS_OZ: &[u32] = &[
    0x8400081, 0x8441889, 0x8445891, 0x8449899, 0x844d8a1, 0x84530a9, 0x84530b1, 0x84530b9,
    0x84534cb, 0x848dcc3, 0x84cd802, 0x8509802, 0xa605802, 0x8000802, 0x8000802, 0x8000802,
    0x8000802, 0x8000802, 0x8000802, 0x8000802, 0xa801d03, 0xa841d09, 0xa845d13, 0xa885802,
    0x8000802, 0xac01d81, 0xac05d89, 0xac09d93, 0xac49802, 0xac85d9b, 0xacc5802, 0xb001e01,
    0xb005e09, 0xb009e17, 0x8000802, 0xb0c1e19, 0xb0c5802, 0x9b81b71, 0x9b85bc0, 0x9b85a54,
    0x8000e82, 0x80009da, 0x8b4196b, 0x8000d7a, 0x8000bc2, 0x8000922, 0x8000a52, 0x8000e2a,
    0x8000a8a, 0x8000b8a, 0x8000aba, 0x8000ce2, 0x8000eda, 0x8000bd8, 0x8000d8a, 0x8000a98,
    0x80008ea, 0x8000eb2, 0x8000a52, 0x8000faa, 0x8000a72, 0x8000fa2, 0x800082a, 0x8000d32,
    0x8000e7a, 0xb2c1e5b, 0x80009e6, 0x8000fe2, 0x8000b38, 0x87418eb, 0x8000ace, 0x80008aa,
    0x8000fd0, 0x8000d2a, 0x8000b0a, 0x8000d12, 0x8000f2a, 0x8000f8a, 0x80008c2, 0x8000e7a,
    0xbe41fcb, 0x8000ac2, 0x8000c30, 0x80c1819, 0x80c5970, 0x80c5f61, 0x80c9d5b, 0xbb09873,
    0xaac9b32, 0x8385e4a, 0x8000aca, 0x9b81b71, 0x9b85848, 0x9b85f33, 0xb985cf6, 0xb741eeb,
    0x9f41beb, 0x8000848, 0x9801b01, 0x9805fd8, 0x9805da3, 0xad05911, 0xad09da2, 0x8885e61,
    0x8889e88, 0x8889d32, 0xb305acb, 0x9645f13, 0xb8859ca, 0x8000dd8, 0x8301861, 0x8305e99,
    0x8309dc8, 0x8309dca, 0xb4c5868, 0xb4c5dea, 0xb641ecb, 0x9b01b63, 0xa1c1c3b, 0xab01d61,
    0xab05a88, 0xab05cb9, 0xab09fbb, 0xa5c9d56, 0x8901921, 0x8905f53, 0xba85939, 0xba89c39,
    0xba8da21, 0xba93559, 0xba93489, 0xba93053, 0x89cddf8, 0x89cde6e, 0x9c81b91, 0x9c85b88,
    0x9c85a7a, 0x9b81b73, 0x9401a83, 0x8ec19d9, 0x8ec5b51, 0x8ec9989, 0x8ecd820, 0x8ecdea8,
    0x8ecdfb0, 0x8ecdf89, 0x8ed37db, 0x9a8dc9a, 0x8c49a62, 0xbc45bb1, 0xbc499b0, 0xbc49b29,
    0xbc4d849, 0xbc53563, 0x9d8df30, 0x9d8dae2, 0x9949a51, 0x994d940, 0x994de12, 0x8249c5a,
    0x9285bb0, 0x9285b08, 0x9285ee0, 0x92858c2, 0xbc81f97, 0xa5c1cbb, 0x8ec19d9, 0x8ec5c1c,
    0x8000d92, 0x8000a92, 0x8000d72, 0x80008aa, 0x8000a0a, 0x8c41989, 0x8c45e52, 0x85418a9,
    0x8545b03, 0x9805f58, 0x9805f01, 0x9809fca, 0xb805820, 0xb805803, 0x8005f08, 0x8005f08,
    0x8005b9a, 0xa801d01, 0xa805de0, 0xa805bdb, 0x9ec5f92, 0x8000fba, 0x8000c38, 0x8000aa0,
    0xb601ec1, 0xb6059da, 0x95c1ab9, 0x95c5bc8, 0x95c5e58, 0x95c5caa, 0x8000c28, 0x8000bb2,
    0xb6c1ed9, 0xb6c5af9, 0xb6c9ac0, 0xb6c9888, 0xb6c9ae9, 0xb6cd8a9, 0xb6d3728, 0xb6d3343,
    0x97cd8a1, 0x97d37a1, 0x97d3402, 0x974df49, 0x97530e9, 0x9753439, 0x97533b9, 0x9753579,
    0x9753489, 0x9753171, 0x9753781, 0x9753421,
];
const PRIM_D4_NOPASS_NOOZ: &[u32] = &[
    0x8000081, 0x8000889, 0x8445891, 0x8449899, 0x844d8a1, 0x84530a9, 0x84530b1, 0x84530b9,
    0x84534cb, 0x848dcc3, 0x84cd802, 0x8509802, 0xa605802, 0x8480802, 0x8480802, 0x8480802,
    0x8480802, 0x8480802, 0x8480802, 0x8480802, 0x8480d03, 0xa805d09, 0xa809d13, 0xa849802,
    0xa885802, 0xa600d81, 0xac05d89, 0xac09d93, 0xac49802, 0xac85d9b, 0xacc5802, 0xac00e01,
    0xb005e09, 0xb009e17, 0xb000802, 0xb000e19, 0xb0c5802, 0xb040af1, 0x9785940, 0x9785ee1,
    0x9789cfa, 0xb7058fb, 0x87c5cf8, 0x87c5c7a, 0xb0c0882, 0xb0c0e58, 0xb0c0862, 0xb0c0ed2,
    0xb0c0e72, 0xb0c081a, 0xb0c0d92, 0xb0c0902, 0xb0c099a, 0xb0c0f58, 0xb0c0c8a, 0xb0c0daa,
    0xb0c09ea, 0xb0c0d72, 0xb0c0ad2, 0xb0c0b72, 0xb0c098b, 0x8c45ae2, 0x9780b42, 0x9780eb3,
    0xb58590a, 0xb700d18, 0xb700fca, 0xb700f3a, 0xb700d7a, 0xb7009b2, 0xb700dca, 0xb700a8a,
    0xb700a2a, 0xb700938, 0xb7008ca, 0xb700a73, 0x9385d22, 0x87c090e, 0x8c40d02, 0x8c40d52,
    0x8c40bba, 0x8c40bd3, 0x9e85d09, 0x9e89a88, 0x9e89ce9, 0x9e8d8a0, 0x9e8dbd2, 0xa849be3,
    0xa749e01, 0xa74df51, 0xa75370b, 0x9f0da7b, 0xb00dc41, 0xb0134dc, 0xb000e59, 0xb2c5f38,
    0xb2c5be9, 0xb2c9bd0, 0xb2c99f9, 0xb2cda33, 0x9f4da01, 0x9f531a2, 0x8fcdf13, 0x918da93,
    0x900d95b, 0xb88dd30, 0xb88d8cb, 0x948de99, 0x94933b1, 0x9493459, 0x9493078, 0x9493031,
    0x94937b1, 0x94932b0, 0x949333b, 0x8acd84b, 0x864dfc9, 0x86535e0, 0x86536c2, 0xb4cddca,
    0x8249fa4, 0x8640872, 0x8640ba3, 0x9d05bdb, 0x9ec5d82, 0x8240da8, 0x8240e49, 0xb245d1b,
    0xa8c58ca, 0x9d0097b, 0x8bc5fcc, 0x8bc0bd0, 0x8bc0f13, 0xb885a0b, 0x9045902, 0xb240e0d,
    0xb880dd9, 0xaec5bf0, 0xaec5e22, 0x9040c5b, 0xa2c5c79, 0xa2c9ac0, 0xa2c9ac1, 0xa2cdfc1,
    0xa2d37b9, 0xa2d370b, 0xa3cde51, 0xa3d31f9, 0xa3d35d8, 0xa3d3091, 0xa3d33fa, 0x960db5b,
    0xbe0d869, 0xbe13210, 0xbe131e9, 0xbe1317a, 0xb28db20, 0xb28d989, 0xb2930c9, 0xb293661,
    0xb29349a, 0x9acda10, 0x9acd97a, 0x8349b6a, 0x8c45bb2, 0xb280c48, 0xb280f0a, 0xb280c11,
    0xa085ffa, 0x9ac0cd8, 0x9ac0b5a, 0x9ac0ed2, 0x9ac09f2, 0x9ac0f22, 0x9ac0bb0, 0x9ac0ef2,
    0x9ac0878, 0x9ac0bd2, 0x9ac0e73, 0xb385b5a, 0x8340bf3, 0x9f858a0, 0x9f8594b, 0x8a45d91,
    0x8a49a8a, 0xac85d20, 0xac85820, 0xac8599a, 0xb380b48, 0xb380a83, 0x9405df2, 0x9f80f79,
    0xbbc5c1a, 0x8a40913, 0x8885ad8, 0x8885d28, 0x8885820, 0x8885813, 0x808584a, 0x94008ba,
    0x9400d31, 0xa985a11, 0xa989d91, 0xa98dfb8, 0xa98db71, 0xa9933b9, 0xa993019, 0xa99327b,
    0x908dc18, 0x908d859, 0x9093459, 0x9093289, 0x9093451, 0x9093141, 0x90932b5, 0xac80fe5,
    0xbf00bf1, 0x9f85df9, 0x9f899d3, 0xafc9f05,
];
const PRIM_D1_PASS_OZ_SEC: &[u32] = &[
    0x8401881, 0x8407089, 0x8407091, 0x8407099, 0x84070a1, 0x84070a9, 0x84070b1, 0x84070b9,
    0x84074cb, 0xa601cc3, 0x8000802, 0x8000802, 0x8000802, 0x8000802, 0x8000802, 0x8000802,
    0x8000802, 0x8000802, 0x8000802, 0x8000802, 0xa801d03, 0xa841d09, 0xa847513, 0x8000802,
    0x8000802, 0xac01d81, 0xac07589, 0xac07593, 0x8000802, 0xacc1d9b, 0x8000802, 0xb001e01,
    0xb007609, 0xb007617, 0x8000802, 0xb0c1e19, 0xb0c7002, 0x8000cea, 0xb8c1f19, 0xb8c71b1,
    0xb8c76e2, 0x8000ac2, 0x8000de2, 0x8000f92, 0x8000a9a, 0x8000b22, 0x8000c7a, 0x8000ce2,
    0x80009ea, 0x800099a, 0x8000eaa, 0x8000b8a, 0x8000978, 0x8000932, 0x8000cba, 0x8000bd2,
    0x8000d7a, 0x8000e9a, 0x8000cba, 0x80008d2, 0x8000ee2, 0x8e819d3, 0x8000c5a, 0x8000a42,
    0x8000f32, 0x8000ad2, 0x80008fa, 0x8000e92, 0x8000d72, 0x8000c12, 0x8000a50, 0x8000f12,
    0x8e019c3, 0x8000942, 0x8b81973, 0x8000942, 0x80009ea, 0x91c1a3b, 0x80008c2, 0x8000a22,
    0xa881d11, 0xa8875c8, 0xa887748, 0xa887612, 0x8000d9a, 0x8000e82, 0x8000a92, 0xa5c1cbb,
    0x8000840, 0xb841f09, 0xb84700b, 0xb1c1e3b, 0x8000c58, 0x8000f68, 0x9281a53, 0x9a81b53,
    0xa241c49, 0xa2474b8, 0xa247271, 0xa2474f1, 0xa24714a, 0x8481891, 0x8487018, 0x8487120,
    0x8487242, 0x80008ba, 0x8000a38, 0x8000ea4, 0xa481c93, 0x80009d2, 0x8000ed8, 0x9a41b49,
    0x9a47208, 0x9a47609, 0x9a475eb, 0x9f81bf1, 0x9f87212, 0x8000890, 0x8000b4a, 0xb6c1edb,
    0xb041e09, 0xb047111, 0xb047258, 0xb047558, 0xb0474c2, 0xb341e69, 0xb347271, 0xb3477c0,
    0xb347141, 0xb3475d3, 0xa141c2b, 0x8000a58, 0x8000de8, 0x8000e02, 0x8000a0a, 0xad41da9,
    0xad4774b, 0xb2c1e59, 0xb2c7299, 0xb2c70b0, 0xb2c7705, 0x84c1899, 0x84c77c3, 0x8000fb2,
    0x8ec19d9, 0x8ec71e8, 0x8ec7399, 0x8ec76a4, 0x85418a9, 0x85472e3, 0xa981d31, 0xa987390,
    0xa98731b, 0x8000f08, 0x85c18b9, 0x85c779b, 0x8401887, 0x96c1ad9, 0x96c7508, 0x96c7392,
    0xa9c1d3b, 0x8000b80, 0x8e019c3, 0x8000932, 0x8000880, 0x8000c22, 0x9401a83, 0x8000fa8,
    0xb6c1edb, 0x800087a, 0x8000f32, 0xb581eb3, 0x8000cc0, 0xba81f53, 0x8481893, 0x8000922,
    0x8000d1a, 0x8000bf2, 0xa841d0b, 0xb741eeb, 0xb341e69, 0xb3472da, 0x8000968, 0x8000eea,
    0xac01d83, 0x8000e4a, 0x8ec19db, 0x8000e20, 0x9481a91, 0x948705f, 0x9dc1bbb, 0x8000ea0,
    0x8000dc0, 0x9241a49, 0x92471d0, 0x92471d8, 0x9247323, 0x8000a00, 0x8000bba, 0x8000b94,
    0xb901f21, 0xb90766b, 0xab41d69, 0xab47609, 0xab471a1, 0xab470f9, 0xab475d1, 0xab47099,
    0xab47121, 0xab470b8, 0xab47251, 0xab470b1, 0xab47008, 0xab470d9, 0xab473f9, 0xab47759,
    0xab47548, 0xab47513, 0x8000e4a, 0xb441e89,
];
const PRIM_D1_NOPASS_NOOZ: &[u32] = &[
    0x8000881, 0x8407089, 0x8407091, 0x8407099, 0x84070a1, 0x84070a9, 0x84070b1, 0x84070b9,
    0x84074cb, 0x8400cc3, 0xa607002, 0xa600802, 0xa600802, 0xa600802, 0xa600802, 0xa600802,
    0xa600802, 0xa600802, 0xa600802, 0xa600802, 0xa600d03, 0xa807509, 0xa807513, 0xa800802,
    0xa800802, 0xa800d81, 0xac07589, 0xac07593, 0xac00802, 0xac00d9b, 0xacc7002, 0xacc0e01,
    0xb007609, 0xb007617, 0xb000802, 0xb000e19, 0xb0c7002, 0xb0c0b19, 0x98c7489, 0x98c71d9,
    0x98c771a, 0x98c0c12, 0x98c0dda, 0x98c091a, 0x98c0fd2, 0x98c0978, 0x98c0b2a, 0x98c0b9b,
    0x9cc73aa, 0x9cc0d32, 0x9cc0bfa, 0x9cc0f02, 0x9cc0e89, 0xb447652, 0xb440902, 0xb44083b,
    0x81c7440, 0x81c7020, 0x81c73b6, 0x81c0f22, 0x81c0bc3, 0x9e07552, 0x9e00942, 0x9e00f42,
    0x9e00a7a, 0x9e00d72, 0x9e00bfa, 0x9e00bca, 0x9e00f9a, 0x9e008b8, 0x9e00832, 0x9e00bd2,
    0x9e00c82, 0x9e00b82, 0x9e00e48, 0x9e00db0, 0x9e00a9a, 0x9e0091a, 0x9e00b6a, 0x9e00b6a,
    0x9e00f2a, 0x9e00e19, 0xb0c7013, 0xb0c0a38, 0xb0c098a, 0xb0c0ba1, 0x9d07413, 0x9d00dd2,
    0x9d00be8, 0x9d00c78, 0x9d00be9, 0x9f47310, 0x9f470b0, 0x9f47302, 0x9f40cb9, 0xa5c744b,
    0xa5c09d8, 0xa5c0e99, 0xb4c74a6, 0xb4c099a, 0xb4c098b, 0x8c47293, 0x8c40c6b, 0xa347480,
    0xa34728a, 0xa340f82, 0xa340f12, 0xa340c91, 0xa487400, 0xa4875a0, 0xa4873c9, 0xa487620,
    0xa4870cb, 0xa480c6b, 0xa347280, 0xa347513, 0xa340bb1, 0x9d87709, 0x9d874b3, 0x9d80e70,
    0x9d80b02, 0x9d80cdb, 0xa6c721b, 0xa6c0d01, 0xa8074bb, 0xa8009a8, 0xa8009b9, 0x8dc733b,
    0x8dc0e82, 0x8dc09f1, 0x8f87771, 0x8f875f1, 0x8f87771, 0x8f8702b, 0x8f80af9, 0x97c7232,
    0x97c096b, 0x8b47089, 0x8b47018, 0x8b471c1, 0x8b473ca, 0x8b40d31, 0xa987318, 0xa987632,
    0xa980e11, 0xb087422, 0xb080a83, 0x94074b1, 0x9407250, 0x940752b, 0x9400a51, 0x92875f9,
    0x92872a8, 0x9287113, 0x9280b41, 0x9a07509, 0x9a0756b, 0x9a00cc9, 0xa647449, 0xa647328,
    0xa647182, 0xa640e60, 0xa640c30, 0xa640c38, 0xa640ea9, 0xb54772a, 0xb540ffa, 0xb540c91,
    0xa4870ea, 0xa480edb, 0xb6c74b0, 0xb6c70c2, 0xb6c0f98, 0xb6c0e8b, 0xb447213, 0xb440fe8,
    0xb440b08, 0xb440d1b, 0xa8c7752, 0xa8c0dfa, 0xa8c0f1b, 0xb8c77ca, 0xb8c089b, 0x84c765a,
    0x84c0b12, 0x84c0ef8, 0x84c0aa9, 0x9547448, 0x9547050, 0x9547020, 0x95477c2, 0x9540bc2,
    0x9540f99, 0xbcc7772, 0xbcc084b, 0x82475c2, 0x8240cda, 0x8240fd2, 0x8240a98, 0x8240952,
    0x8240f79, 0xbbc7431, 0xbbc7433, 0xbbc09d1, 0x8e876f3, 0x8e80de9, 0xaf47248, 0xaf47381,
    0xaf47031, 0xaf47051, 0xaf47142, 0xaf40cd1, 0xa687521, 0xa68737b, 0xa680a30, 0xa680c10,
    0xa6809a0, 0xa680d59, 0xaac7391, 0xaac77e0,
];
const PRIM_D2_PASS_NOOZ_SEC: &[u32] = &[
    0x8400081, 0x8441889, 0x8445891, 0x844b099, 0x844b0a1, 0x844b0a9, 0x844b0b1, 0x844b0b9,
    0x844b4cb, 0x8485cc3, 0xa605802, 0x8480802, 0x8480802, 0x8480802, 0x8480802, 0x8480802,
    0x8480802, 0x8480802, 0x8480802, 0x8480802, 0xa801d03, 0xa841d09, 0xa845d13, 0xa885802,
    0xa840802, 0xac01d81, 0xac05d89, 0xac0b593, 0xac45802, 0xacc1d9b, 0xac40802, 0xb001e01,
    0xb005e09, 0xb00b617, 0xb040802, 0xb0c1e19, 0xb0c5802, 0xa701ce1, 0xa705ce0, 0xa705b20,
    0xa705ae2, 0xb0c0990, 0xb0c0f5a, 0x85018a3, 0xa700f22, 0xa7008ea, 0xa700e00, 0xa700d9a,
    0x97c1afb, 0x8500dfa, 0x8500f3a, 0x8500ec2, 0x8500c32, 0x8500baa, 0x8500c2a, 0x8500882,
    0x8500e8a, 0x8500a02, 0x8500b7a, 0x850092a, 0x8500baa, 0x8500f62, 0x85008e2, 0x850080a,
    0x8500fa2, 0x85008ca, 0x8500dc2, 0x8500e48, 0x8500d02, 0x8500932, 0x8401881, 0x840592a,
    0xb281e51, 0xb285a92, 0xa741ce9, 0xa745932, 0xb280b8a, 0xb280c82, 0xb280f62, 0xb280a90,
    0x9ac1b59, 0x9ac5f20, 0x9ac58c1, 0x9acb253, 0x8605ec2, 0xbf01fe1, 0xbf05822, 0x8081813,
    0xbf00c5a, 0x90c1a1b, 0x8401881, 0x8405de9, 0x840b572, 0xaf45f0d, 0xb8408f0, 0xb840b92,
    0xb840888, 0xb840c70, 0x9a41b4b, 0xaf40ea2, 0x8f019e1, 0x8f059a0, 0x8f05918, 0x8f05b20,
    0x8f05868, 0x8f05dea, 0xb881f13, 0x8b01961, 0x8b05c93, 0xa485d70, 0xa485e50, 0xa485938,
    0xa485f89, 0xa48b3da, 0xbc45ae8, 0xbc45bbb, 0x9dc5939, 0x9dcb7b3, 0x89c5c8a, 0x82c1859,
    0x82c5a50, 0x82c5e31, 0x82cb3b1, 0x82cb329, 0x82cb1d9, 0x82cb518, 0x82cb669, 0x82cb249,
    0x82cb319, 0x82cb403, 0xb18584b, 0x82458a1, 0x824b3cb, 0x8505801, 0x850b469, 0x850b2c9,
    0x850b4e1, 0x850b7e9, 0x850b622, 0x8005903, 0x8805911, 0x880b793, 0x8885810, 0x8885cda,
    0xa3c1c79, 0xa3c5c51, 0xa3cb599, 0xa3cb131, 0xa3cb501, 0xa3cb2c0, 0xa3cb571, 0xa3cb21b,
    0xa285e2a, 0x824184d, 0x9f81bf1, 0x9f85d21, 0x9f8b5c1, 0x9f8b6e3, 0xa905ec9, 0xa90b6e1,
    0xa90b2e2, 0xb645e8b, 0xb445c4b, 0xa245ab3, 0x9585a1e, 0xa240ca0, 0xa240cd2, 0xa240838,
    0xa3c1c79, 0xa3c5d78, 0xa3c5b4a, 0x9d41bab, 0xa3c0ac2, 0xbb01f63, 0xad41dab, 0xbb00f5a,
    0x9341a6b, 0xb781ef3, 0x93409ea, 0x9340c1a, 0xbb81f71, 0xbb85a63, 0x9305a52, 0xbb808a2,
    0xbb80c5a, 0x85418ab, 0x9741ae9, 0x9745a42, 0x8540d7a, 0xad01da1, 0xad05eb3, 0xb585940,
    0xb585f2a, 0xad00c62, 0xad00dea, 0xbe81fd3, 0xb580f72, 0xb580d98, 0xb580b80, 0xb580e92,
    0x87818f1, 0x8785ec9, 0x878b459, 0x878b0f1, 0x878b081, 0x878b349, 0x878b709, 0x878b6a9,
    0x878b309, 0x878b119, 0x878b0c9, 0x878b192, 0xb645a53, 0x9285a71, 0x928b529, 0x928b5f1,
    0x928b181, 0x928b143, 0x9385909, 0x938b3f1,
];
const PRIM_D0_PASS: &[u32] = &[
    0x8403081, 0x8443089, 0x8483091, 0x84c3099, 0x85030a1, 0x85430a9, 0x85830b1, 0x85c30b9,
    0xa643ccb, 0xa603cc3, 0x8002802, 0x8002802, 0x8002802, 0x8002802, 0x8002802, 0x8002802,
    0x8002802, 0x8002802, 0x8002802, 0x8002802, 0xa803d03, 0xa843509, 0xa883d13, 0x8002802,
    0x8002802, 0xac03581, 0xac43589, 0xac83d93, 0x8002802, 0xacc3d9b, 0x8002802, 0xb003601,
    0xb043609, 0xb083e17, 0x8002802, 0xb0c3619, 0x8002802, 0x87430e9, 0x95c32b9, 0x99c2338,
    0x9c43389, 0xb1c2e3a, 0xa5834b1, 0xbb42f6a, 0xb6026c0, 0x9943329, 0x87828f2, 0x86028c2,
    0x8b82170, 0xb5c2eba, 0x9e83bd3, 0xb7c2efa, 0x85828b2, 0xbcc379d, 0xb6c2eda, 0x8c82992,
    0xb602ec2, 0xa902d22, 0x9a42b4a, 0xb143e2b, 0x884290a, 0x9f03be3, 0xbfc2ffa, 0x82c285a,
    0x84c389b, 0x9502aa2, 0x8ec39db, 0x81c283a, 0xbf02fe2, 0xa542caa, 0xa182c32, 0xa7424e8,
    0xb582eb2, 0xbbc2f7e, 0x8002802, 0x8902922, 0xad42daa, 0x9842b0a, 0xbec2fda, 0x8dc29ba,
    0xacc2598, 0xbbc2778, 0xb883711, 0x98c3319, 0xbac2758, 0xb603ec3, 0x90c2218, 0x8402882,
    0xaec25d8, 0x8203843, 0x8142028, 0x91c3a3b, 0x8a02942, 0xbc03781, 0xb002e02, 0xbf037e1,
    0x9f43beb, 0xad42daa, 0xaa83d53, 0xb503ea3, 0xa303461, 0xa4c3c9b, 0xa1c2c3a, 0xbd027a0,
    0x98c2318, 0xa082410, 0x8483091, 0xabc2d7a, 0x8a4394b, 0xbb43769, 0xa0c2c1a, 0xb8c3f1b,
    0xa2c2c5a, 0x884290a, 0xb083e13, 0xb402e82, 0xa582cb2, 0x95c32b9, 0x92c3a5f, 0xa6024c0,
    0x86838d3, 0x9c83391, 0x8f839f3, 0xb6c36d9, 0xb202e42, 0x8143029, 0x9b43b6b, 0xae435c9,
    0x8803105, 0x9243a4b, 0x8b02962, 0xb383671, 0xabc3d7b, 0xaec35d9, 0x8983131, 0x9883311,
    0xb903f23, 0xa482490, 0xb003601, 0xb142e2a, 0x8bc297a, 0xbe027c4, 0x9e833d1, 0x99c2338,
    0xb002e02, 0xb5436a9, 0x9b83371, 0x9102220, 0x97422e8, 0x8f429ea, 0xac83591, 0xb7c26f8,
    0x9203241, 0xba43f4b, 0x9ac2b5a, 0xa2c2458, 0x9d023a0, 0x93c3279, 0xb083e13, 0x8c83191,
    0x8182832, 0xac03581, 0xa0c3c1b, 0xaa02d42, 0xb103621, 0xbb02f62, 0xb7c3efb, 0x8b82170,
    0xb342e6a, 0xae42dca, 0x9cc2b9a, 0x9c42388, 0x9882b12, 0xa202c42, 0x93c2a7a, 0xbe82fd2,
    0xb8c3719, 0x94c2a9a, 0x98c2b1a, 0xa002c02, 0x93c2278, 0x9042208, 0x844288a, 0x8482892,
    0x9a82350, 0x8202842, 0x9782af2, 0x9043a0b, 0xae03dc3, 0xafc3dfb, 0x8982932, 0xbc83791,
    0xbb83f73, 0x9d033a1, 0xb6c2eda, 0x9482290, 0x9602ac2, 0x8283857, 0xb903f23, 0x8383873,
    0xa243449, 0x90c3219, 0xb303661, 0xb7436e9, 0xbc83791, 0x9f033e1, 0x8ac3159, 0x80c3019,
    0xba43749, 0xb843709, 0x8a03141, 0x8e821d0, 0xb5436a9, 0x9043209, 0xb483691, 0x9a83351,
    0xb083611, 0x9703ae3, 0xadc35b9, 0xa203c43,
];
const CC_FIFO_FT0_D4: &[u32] = &[
    0x4002101, 0x4404111, 0x4408121, 0x440c131, 0x4411141, 0x4411151, 0x4411161, 0x4411171,
    0x4411993, 0x444c983, 0x448c002, 0x44c8002, 0x6604002, 0x4442002, 0x4442002, 0x4442002,
    0x4442002, 0x4442002, 0x4442002, 0x4442002, 0x4442a03, 0x6804a11, 0x6808a23, 0x6848002,
    0x6884002, 0x6602b01, 0x6c04b11, 0x6c08b27, 0x6c02002, 0x6c02b33, 0x6cc4002, 0x6c42c01,
    0x7004c11, 0x7008c2b, 0x4002002, 0x4002c31, 0x70c4002, 0x4002610, 0x4002301, 0x4c04151,
    0x4c08502, 0x45447b3, 0x5ec4642, 0x70c2ea2, 0x70c22a0, 0x70c2232, 0x70c2223, 0x48841a3,
    0x4684652, 0x4542d13, 0x74441e2, 0x5ec2612, 0x5ec2ca2, 0x5ec29b0, 0x5ec2338, 0x4002a82,
    0x40027c3, 0x5f04416, 0x5f025d0, 0x5f02612, 0x5f02c62, 0x5f02132, 0x5f02d72, 0x5f02232,
    0x5f02252, 0x5f02892, 0x5f02433, 0x50c4472, 0x40029f2, 0x40029fa, 0x4002163, 0x4584ae2,
    0x4002d50, 0x4002c32, 0x40023bb, 0x4002ea2, 0x40020f3, 0x43c4391, 0x43c8052, 0x4e44af2,
    0x4002802, 0x40026d0, 0x4002fe3, 0x7f848d3, 0x6344d31, 0x6348e70, 0x63488f1, 0x634c452,
    0x74c8482, 0x63c4bc3, 0x6f045b3, 0x56c4732, 0x74c2510, 0x74c2c62, 0x74c2c00, 0x74c2af0,
    0x74c23f1, 0x4fc4a40, 0x4fc4131, 0x4fc80e2, 0x44c4ab3, 0x6ac4e11, 0x6ac8712, 0x7844540,
    0x7844c32, 0x4fc2482, 0x4fc23a2, 0x4fc2cd1, 0x7344553, 0x5544ce1, 0x5548f33, 0x7388853,
    0x7cc8743, 0x61487d5, 0x6142802, 0x6142d32, 0x61426f0, 0x6142770, 0x6142a13, 0x6844312,
    0x5d02312, 0x5d02661, 0x5984b73, 0x6dc4af1, 0x6dc8363, 0x6bc8f64, 0x4d82901, 0x6404ec1,
    0x6408b51, 0x640c661, 0x6411630, 0x64112b2, 0x7b0ccf0, 0x7b0c843, 0x6d4ccf2, 0x5988dd1,
    0x598cae2, 0x6108190, 0x6108cf2, 0x77446d1, 0x7748372, 0x5b44643, 0x5904aeb, 0x4002330,
    0x4002171, 0x45c4fd1, 0x45c8911, 0x45cc8a3, 0x7f4c072, 0x6448c71, 0x644ca31, 0x64517c1,
    0x6451490, 0x6451d53, 0x628c3f1, 0x6291d61, 0x6291942, 0x71ccb71, 0x71d1610, 0x71d1643,
    0x68ccd93, 0x4fcc8e7, 0x7642bf2, 0x7642443, 0x51046d1, 0x51084e2, 0x5b445e3, 0x5784281,
    0x5788ed0, 0x5788293, 0x4a08492, 0x4a44a51, 0x4a488e0, 0x4a48cc3, 0x6948bb2, 0x7304636,
    0x4a425a2, 0x4a420b2, 0x4a420b3, 0x42c42b3, 0x4ac40d3, 0x43447d2, 0x4a02eb2, 0x4a02fc0,
    0x4a02173, 0x45c4c10, 0x45c4b92, 0x42c24a2, 0x42c2a40, 0x42c21e1, 0x47845b3, 0x56c4123,
    0x4484f12, 0x45c2583, 0x5604f50, 0x56042f0, 0x5604c51, 0x56081d0, 0x5608be3, 0x7148d40,
    0x7148431, 0x714c4d1, 0x71514c1, 0x7151311, 0x71519b1, 0x71512e5, 0x7142fd1, 0x7f44261,
    0x7f48263, 0x49883e1, 0x498c799, 0x4002691, 0x5a44981, 0x5a48603, 0x6608f01, 0x660c483,
    0x580c621, 0x5811743, 0x7c0cae1, 0x7c114b1,
];
const CC_FIFO_FT1_D4: &[u32] = &[
    0x4400101, 0x4404111, 0x4408121, 0x440c131, 0x4411141, 0x4411151, 0x4411161, 0x4411171,
    0x4411993, 0x444c983, 0x448c002, 0x44c8002, 0x6604002, 0x4442002, 0x4442002, 0x4442002,
    0x4442002, 0x4442002, 0x4442002, 0x4442002, 0x6800a03, 0x6840a11, 0x6844a23, 0x6884002,
    0x44c2002, 0x6c00b01, 0x6c04b11, 0x6c08b27, 0x6c42002, 0x6cc0b33, 0x6cc2002, 0x7000c01,
    0x7004c11, 0x7008c2b, 0x4002002, 0x70c0c31, 0x70c4002, 0x4140053, 0x5d00741, 0x5d04531,
    0x5d08ac2, 0x54c4721, 0x54c8d82, 0x5c841a2, 0x7c00f03, 0x5880623, 0x5882c52, 0x58825b2,
    0x58820d6, 0x5882342, 0x7740dd3, 0x7742eb2, 0x7742f62, 0x77425d2, 0x7742892, 0x7742142,
    0x77424f2, 0x77428f6, 0x7742b52, 0x7742952, 0x7742e30, 0x7742012, 0x77427b2, 0x6100843,
    0x6102650, 0x6102522, 0x6102134, 0x6102c22, 0x6102fb2, 0x6102c92, 0x6102aa2, 0x6102df2,
    0x61025ba, 0x4002310, 0x400267a, 0x4002aa2, 0x40027f2, 0x7400d03, 0x74021a2, 0x7402082,
    0x5140453, 0x76c0db3, 0x76c2c70, 0x76c2842, 0x76c2d30, 0x7f00fc1, 0x7f04692, 0x6dc0b71,
    0x6dc49f0, 0x6dc49d2, 0x65c0973, 0x65c20b0, 0x65c2e50, 0x7e40f9b, 0x4002d42, 0x40024fa,
    0x4002da0, 0x5080423, 0x4100041, 0x41040e0, 0x4104eb0, 0x41047b2, 0x6e40b93, 0x63808e3,
    0x6b80ae7, 0x7e00f83, 0x7e02200, 0x7e02e12, 0x7f00fc3, 0x7f02c10, 0x7f02eb0, 0x7f02bb0,
    0x72c0cb3, 0x72c2330, 0x67c09f3, 0x5dc0771, 0x5dc45d3, 0x5744c81, 0x5748641, 0x574cad0,
    0x574c951, 0x5751d72, 0x720c481, 0x72113e3, 0x590c2f3, 0x654c831, 0x65516a3, 0x520ce32,
    0x4bc81d1, 0x4bcccc9, 0x4002cc0, 0x43000c1, 0x43049f2, 0x4002290, 0x4002ba0, 0x40023a0,
    0x5540553, 0x5542720, 0x7a40e99, 0x4002920, 0x6d40b51, 0x6d44a61, 0x6d48040, 0x6d481d1,
    0x6d4c681, 0x6d51dc0, 0x6d51173, 0x698ca13, 0x474c223, 0x5a0c531, 0x5a11ac1, 0x5a11560,
    0x5a11d22, 0x684ce61, 0x68515b3, 0x488ca63, 0x54ccf81, 0x54d1eb0, 0x54d1fd3, 0x798c7e0,
    0x798c8b3, 0x698c152, 0x7e085d2, 0x62c4483, 0x52042c1, 0x5208cf3, 0x4b084d5, 0x4b029ba,
    0x4002312, 0x40028f2, 0x6980a63, 0x6982022, 0x7fc0ff3, 0x7fc2c52, 0x7fc2e42, 0x7fc2982,
    0x7f00fc3, 0x7f02452, 0x70c0c33, 0x70c29e6, 0x58c063b, 0x4002050, 0x5240491, 0x5244bc4,
    0x5242292, 0x52425b2, 0x67009c1, 0x67041a3, 0x46849f3, 0x67c43f2, 0x40021e0, 0x40029e0,
    0x4002f32, 0x4002a80, 0x4002252, 0x4002fc2, 0x4002d22, 0x4002fe0, 0x4002342, 0x4002d20,
    0x4840211, 0x48443c9, 0x47c01f1, 0x47c4e05, 0x7100c49, 0x6240891, 0x6244c81, 0x6248fa0,
    0x6248510, 0x6248dd1, 0x624cfe1, 0x6251f73, 0x720c681, 0x72112c1, 0x72118c1, 0x7211e41,
    0x7211051, 0x7211fb1, 0x7211121, 0x7211cb1,
];
const CC_STREAM_FT0_D2: &[u32] = &[
    0x4001101, 0x4407111, 0x440a121, 0x440a131, 0x440a141, 0x440a151, 0x440a161, 0x440a171,
    0x440a993, 0x4447983, 0x6607002, 0x4441002, 0x4441002, 0x4441002, 0x4441002, 0x4441002,
    0x4441002, 0x4441002, 0x4441002, 0x4441002, 0x4441a03, 0x6807a11, 0x680aa23, 0x6847002,
    0x6801002, 0x6801b01, 0x6c07b11, 0x6c0ab27, 0x6c41002, 0x6c41b33, 0x6cc7002, 0x6c01c01,
    0x7007c11, 0x700ac2b, 0x4001002, 0x4001c31, 0x70c7002, 0x40015f1, 0x57c75f0, 0x57c7dc1,
    0x57ca4b0, 0x57cae62, 0x7707772, 0x57c1ba2, 0x57c1862, 0x57c1e32, 0x57c1be2, 0x57c1fb2,
    0x57c1432, 0x57c1d92, 0x57c1e33, 0x78c7b30, 0x78c7462, 0x7701152, 0x7701ae2, 0x7701732,
    0x7701132, 0x7701402, 0x7701272, 0x7701a32, 0x7701f22, 0x7701502, 0x7701842, 0x7701db2,
    0x77012c3, 0x4b079c2, 0x78c1942, 0x78c1bc3, 0x6f07112, 0x4b01de2, 0x4b01a53, 0x69477f0,
    0x6947241, 0x694a7a2, 0x49071b2, 0x6941bd3, 0x6f472c2, 0x49018a2, 0x4901942, 0x4901c63,
    0x7187012, 0x6f417e3, 0x5f87f73, 0x7dc7ed0, 0x7dc7113, 0x4447443, 0x51071c1, 0x510a0b2,
    0x47071b1, 0x470a0b2, 0x46c7e62, 0x4701da0, 0x47014b3, 0x52c7740, 0x52c75b3, 0x56c70d0,
    0x56c7ff1, 0x56ca8f1, 0x56cac00, 0x56ca0d2, 0x7fc71f1, 0x7fca993, 0x47c7051, 0x47ca413,
    0x4147082, 0x47c15b3, 0x56c74f0, 0x56c7591, 0x56ca863, 0x56478f0, 0x5647182, 0x56c1701,
    0x5c07171, 0x5c0a771, 0x5c0afa1, 0x5c0ae50, 0x5c0a474, 0x45c1b92, 0x45c1513, 0x5447dd0,
    0x5447c01, 0x544acc1, 0x544a191, 0x544ae71, 0x544a601, 0x544a8b6, 0x5441ea1, 0x7a87c93,
    0x7247d80, 0x7247c91, 0x724a2c1, 0x724a063, 0x72473a3, 0x4e87684, 0x7241ff2, 0x7241081,
    0x4207631, 0x420aef3, 0x58c75b1, 0x58ca690, 0x58ca490, 0x58ca7b0, 0x58ca270, 0x58cad30,
    0x58ca361, 0x58ca5e0, 0x58ca8d3, 0x56c7410, 0x56c78a1, 0x56ca263, 0x62875a1, 0x628a001,
    0x628ab02, 0x56872a1, 0x568a261, 0x568ad51, 0x568a9a1, 0x568a180, 0x568a3e3, 0x4a87f13,
    0x7c47957, 0x7c41440, 0x7c41ba2, 0x7c41f51, 0x7d47702, 0x6541922, 0x6541846, 0x7d41352,
    0x7d41822, 0x7d413e0, 0x7d416f3, 0x5bc7612, 0x6541d23, 0x7487d32, 0x5bc1222, 0x5bc1061,
    0x4187c62, 0x7481cb1, 0x72c73f1, 0x72ca690, 0x72ca031, 0x72ca5c1, 0x72ca861, 0x72ca760,
    0x72cabb0, 0x72caed7, 0x4fc15a1, 0x5687362, 0x72c15f1, 0x57c7282, 0x56811b0, 0x5681822,
    0x5681122, 0x5681652, 0x5681a22, 0x5681103, 0x4407950, 0x4407193, 0x4647052, 0x4401270,
    0x44016b1, 0x5ac76b1, 0x5aca135, 0x5ac1e41, 0x7907121, 0x790a5e1, 0x790a0d1, 0x790ac41,
    0x790a271, 0x790aef1, 0x790a243, 0x4487b01, 0x448aa71, 0x448ad61, 0x448aef1, 0x448a4a1,
    0x448ae61, 0x448ad61, 0x448a1a1, 0x448a1d1,
];
const CC_STREAM_FT1_D4: &[u32] = &[
    0x4403101, 0x4407111, 0x440b121, 0x440f131, 0x4412141, 0x4412151, 0x4412161, 0x4412171,
    0x4412993, 0x444f983, 0x448f002, 0x44cb002, 0x6607002, 0x4441002, 0x4441002, 0x4441002,
    0x4441002, 0x4441002, 0x4441002, 0x4441002, 0x6803a03, 0x6843a11, 0x6847a23, 0x6887002,
    0x44c1002, 0x6c03b01, 0x6c07b11, 0x6c0bb27, 0x6c41002, 0x6cc3b33, 0x6cc1002, 0x7003c01,
    0x7007c11, 0x700bc2b, 0x4001002, 0x70c3c31, 0x70c7002, 0x62838a1, 0x6287ee1, 0x628b723,
    0x7b8b4c2, 0x5c87232, 0x70c3c33, 0x70c1392, 0x70c1f90, 0x70c1902, 0x70c18f2, 0x70c12f2,
    0x70c19e2, 0x70c1f22, 0x70c1492, 0x70c1cf2, 0x70c1f12, 0x70c1f02, 0x43030c3, 0x4301b70,
    0x4301002, 0x4301a92, 0x4301512, 0x4301c62, 0x4301100, 0x4301862, 0x5b036c1, 0x5b07362,
    0x6281712, 0x6281712, 0x6281170, 0x6281272, 0x6281310, 0x62811a2, 0x67039c3, 0x6701e62,
    0x6701292, 0x6701002, 0x6701b72, 0x6701b12, 0x67019f2, 0x6701232, 0x6701802, 0x67010f2,
    0x4f433d1, 0x4f47261, 0x4f4b0e0, 0x4f4bd92, 0x49875e3, 0x5787ba3, 0x6e879f3, 0x67c78c1,
    0x67cb0f3, 0x630b592, 0x43c7431, 0x43cbf30, 0x43cbb43, 0x50cb142, 0x6d07663, 0x5987e23,
    0x7887271, 0x788b692, 0x49c7292, 0x6d01290, 0x6d01730, 0x7143c53, 0x71413e0, 0x4c83323,
    0x47c31f3, 0x47c1542, 0x7603d81, 0x7607df1, 0x760b9a0, 0x760b3d1, 0x760fc93, 0x77cf9e1,
    0x77d2453, 0x4f4fd72, 0x724b191, 0x724f851, 0x72529c0, 0x7252a63, 0x678f230, 0x678f60b,
    0x4001c40, 0x49c3275, 0x7d83f61, 0x7d87e80, 0x7d87871, 0x7d8b941, 0x7d8ff90, 0x7d8fd32,
    0x61cb5a3, 0x650ba71, 0x650f361, 0x6512d10, 0x6512d61, 0x65120a1, 0x6512620, 0x6512a5b,
    0x7bc3ef7, 0x7cc3f31, 0x7cc75f0, 0x7cc7151, 0x7ccbdc3, 0x454baf0, 0x454b7e5, 0x4983267,
    0x7e03f83, 0x4f833e1, 0x4f87640, 0x4f879e0, 0x4f87e40, 0x4f87380, 0x4f87aa3, 0x6a876e1,
    0x6a8b1c0, 0x6a8b431, 0x6a8ff52, 0x5b8b992, 0x50c7483, 0x5207551, 0x520bcd1, 0x520ff52,
    0x554be50, 0x554b800, 0x554bdc2, 0x7347ca2, 0x7083c23, 0x7081142, 0x7081112, 0x70813ea,
    0x4001f82, 0x4001f32, 0x74c3d31, 0x74c7673, 0x59c7871, 0x59cb962, 0x61c7260, 0x61c70a2,
    0x4001ef0, 0x4001640, 0x4001400, 0x4001dd2, 0x7883e23, 0x78818a2, 0x4d83363, 0x5443511,
    0x5447060, 0x5447910, 0x544719a, 0x40014e2, 0x4001232, 0x40017b2, 0x5c43711, 0x5c47f73,
    0x7dc7351, 0x7dcb3d0, 0x7dcb791, 0x7dcfa32, 0x4d4b8f7, 0x5cc3733, 0x6903a43, 0x6901e02,
    0x6b83ae3, 0x43430d1, 0x4347021, 0x434b811, 0x434f821, 0x4352321, 0x4352643, 0x408f6f1,
    0x4092051, 0x4092370, 0x4092503, 0x604f2e1, 0x60525d5, 0x46c31b1, 0x46c7561, 0x46cb211,
    0x46cff01, 0x46d2f91, 0x46d2411, 0x46d2c71,
];

struct CcHandles<T: Copy> {
    enq: Caller<T, ()>,
    deq: Caller<(), T>,
    peek: Caller<(), T>,
    flush: Caller<(), ()>,
    clr: Caller<(), ()>,
    usage: Caller<(), u32>,
    a: Caller<(), bool>, // full_o (fifo) / ready_o (stream)
    b: Caller<(), bool>, // empty_o (fifo) / valid_o (stream)
}

macro_rules! cc_handles {
    ($sim:expr, $q:expr, $ty:ty, $qa:ident, $qb:ident) => {{
        let mut h = CcHandles {
            enq: Caller::unbound(),
            deq: Caller::unbound(),
            peek: Caller::unbound(),
            flush: Caller::unbound(),
            clr: Caller::unbound(),
            usage: Caller::unbound(),
            a: Caller::unbound(),
            b: Caller::unbound(),
        };
        bind(&mut h.enq, $q, <$ty>::enq_ref());
        bind(&mut h.deq, $q, <$ty>::deq_ref());
        bind(&mut h.peek, $q, <$ty>::peek_ref());
        bind(&mut h.flush, $q, <$ty>::flush_ref());
        bind(&mut h.clr, $q, <$ty>::clr_ref());
        bind(&mut h.usage, $q, <$ty>::usage_ref());
        bind(&mut h.a, $q, <$ty>::$qa());
        bind(&mut h.b, $q, <$ty>::$qb());
        $sim.declare_external(&h.enq);
        $sim.declare_external(&h.deq);
        $sim.declare_external(&h.peek);
        $sim.declare_external(&h.flush);
        $sim.declare_external(&h.clr);
        $sim.declare_external(&h.usage);
        $sim.declare_external(&h.a);
        $sim.declare_external(&h.b);
        h
    }};
}

/// Replay one cc trace. `stream` selects the ready/valid
/// interpretation of bits 12/13.
fn replay_cc<T: Copy + PartialEq + std::fmt::Debug>(
    sim: &mut Sim,
    h: &CcHandles<T>,
    vectors: &[u32],
    stream: bool,
    ctx: &str,
    conv: impl Fn(u8) -> T,
) {
    for (cycle, &v) in vectors.iter().enumerate() {
        let push = v & 1 != 0;
        let pop = v & 2 != 0;
        let flush = v & 4 != 0;
        let clr = v & 8 != 0;
        let data = conv(((v >> 4) & 0xff) as u8);
        let a_o = v & (1 << 12) != 0;
        let b_o = v & (1 << 13) != 0;
        let usage_o = (v >> 14) & 0xf;
        let data_o = conv(((v >> 18) & 0xff) as u8);
        let (full_o, empty_o) = if stream { (!a_o, !b_o) } else { (a_o, b_o) };
        let c = format!("{ctx} cycle={cycle}");
        sim.tick_with(|| {
            // Producer attempt first (fall-through observations
            // are downstream-position), then status/peek, then
            // the consumer attempt.
            let enq_acc = if push {
                Some(h.enq.try_call(data).is_some())
            } else {
                None
            };
            if flush {
                assert!(h.flush.try_call(()).is_some(), "flush ready {c}");
            }
            if clr {
                assert!(h.clr.try_call(()).is_some(), "clr ready {c}");
            }
            assert_eq!(h.a.try_call(()), Some(a_o), "full/ready {c}");
            assert_eq!(h.b.try_call(()), Some(b_o), "empty/valid {c}");
            assert_eq!(h.usage.try_call(()), Some(usage_o), "usage {c}");
            assert_eq!(
                h.peek.try_call(()),
                if empty_o { None } else { Some(data_o) },
                "peek/data_o {c}"
            );
            if let Some(acc) = enq_acc {
                assert_eq!(acc, !full_o, "push accept {c}");
            }
            if pop {
                assert_eq!(
                    h.deq.try_call(()),
                    if empty_o { None } else { Some(data_o) },
                    "pop/data_o {c}"
                );
            }
        });
    }
}

macro_rules! cc_replay_test {
    ($name:ident, $ty:ty, $qa:ident, $qb:ident, $vec:expr, $stream:expr) => {
        #[test]
        fn $name() {
            for seed in [None, Some(0), Some(1), Some(7)] {
                let mut sim = Sim::new();
                if let Some(s) = seed {
                    sim.set_sched_seed(s);
                }
                let q = sim.add(<$ty>::construct());
                let h = cc_handles!(sim, &q, $ty, $qa, $qb);
                sim.elaborate().expect("elaborate");
                replay_cc(&mut sim, &h, $vec, $stream, stringify!($name), |b| {
                    Bits::<8>::from_u64(b as u64)
                });
            }
        }
    };
}

cc_replay_test!(replay_cc_fifo_ft0_d4, CcFifoCL<Bits<8>, 4>, full_ref, empty_ref, CC_FIFO_FT0_D4, false);
cc_replay_test!(replay_cc_fifo_ft1_d4, CcFifoFallThroughCL<Bits<8>, 4>, full_ref, empty_ref, CC_FIFO_FT1_D4, false);
cc_replay_test!(replay_cc_stream_ft0_d2, CcStreamFifoCL<Bits<8>, 2>, ready_ref, valid_ref, CC_STREAM_FT0_D2, true);
cc_replay_test!(replay_cc_stream_ft1_d4, CcStreamFifoFallThroughCL<Bits<8>, 4>, ready_ref, valid_ref, CC_STREAM_FT1_D4, true);

struct PrimHandles {
    enq: Caller<Bits<8>, ()>,
    deq: Caller<(), Bits<8>>,
    peek: Caller<(), Bits<8>>,
    clr: Caller<(), ()>,
    wready: Caller<(), bool>,
    rvalid: Caller<(), bool>,
    rdata: Caller<(), Bits<8>>,
    full: Caller<(), bool>,
    depth: Caller<(), u32>,
    err: Caller<(), bool>,
}

macro_rules! prim_handles {
    ($sim:expr, $q:expr, $ty:ty) => {{
        let mut h = PrimHandles {
            enq: Caller::unbound(),
            deq: Caller::unbound(),
            peek: Caller::unbound(),
            clr: Caller::unbound(),
            wready: Caller::unbound(),
            rvalid: Caller::unbound(),
            rdata: Caller::unbound(),
            full: Caller::unbound(),
            depth: Caller::unbound(),
            err: Caller::unbound(),
        };
        bind(&mut h.enq, $q, <$ty>::enq_ref());
        bind(&mut h.deq, $q, <$ty>::deq_ref());
        bind(&mut h.peek, $q, <$ty>::peek_ref());
        bind(&mut h.clr, $q, <$ty>::clr_ref());
        bind(&mut h.wready, $q, <$ty>::wready_ref());
        bind(&mut h.rvalid, $q, <$ty>::rvalid_ref());
        bind(&mut h.rdata, $q, <$ty>::rdata_ref());
        bind(&mut h.full, $q, <$ty>::full_ref());
        bind(&mut h.depth, $q, <$ty>::depth_ref());
        bind(&mut h.err, $q, <$ty>::err_ref());
        $sim.declare_external(&h.enq);
        $sim.declare_external(&h.deq);
        $sim.declare_external(&h.peek);
        $sim.declare_external(&h.clr);
        $sim.declare_external(&h.wready);
        $sim.declare_external(&h.rvalid);
        $sim.declare_external(&h.rdata);
        $sim.declare_external(&h.full);
        $sim.declare_external(&h.depth);
        $sim.declare_external(&h.err);
        h
    }};
}

fn replay_prim(sim: &mut Sim, h: &PrimHandles, vectors: &[u32], ctx: &str, under_rst_first: bool) {
    for (cycle, &v) in vectors.iter().enumerate() {
        let wvalid = v & 1 != 0;
        let rready = v & 2 != 0;
        let clr = v & 4 != 0;
        let wdata = Bits::<8>::from_u64(((v >> 3) & 0xff) as u64);
        let wready_o = v & (1 << 11) != 0;
        let rvalid_o = v & (1 << 12) != 0;
        let full_o = v & (1 << 13) != 0;
        let depth_o = (v >> 14) & 0xf;
        let rdata_o = Bits::<8>::from_u64(((v >> 18) & 0xff) as u64);
        let err_o = v & (1 << 26) != 0;
        let rdata_known = v & (1 << 27) != 0;
        let c = format!("{ctx} cycle={cycle}");
        sim.tick_with(|| {
            let enq_acc = if wvalid {
                Some(h.enq.try_call(wdata).is_some())
            } else {
                None
            };
            if clr {
                assert!(h.clr.try_call(()).is_some(), "clr ready {c}");
            }
            assert_eq!(h.wready.try_call(()), Some(wready_o), "wready {c}");
            assert_eq!(h.rvalid.try_call(()), Some(rvalid_o), "rvalid {c}");
            assert_eq!(h.full.try_call(()), Some(full_o), "full {c}");
            assert_eq!(h.depth.try_call(()), Some(depth_o), "depth {c}");
            assert_eq!(h.err.try_call(()), Some(err_o), "err {c}");
            // rdata in the under-reset cycle is the documented
            // masked exception (rejected enq carries no data).
            if rdata_known && !(under_rst_first && cycle == 0) {
                assert_eq!(h.rdata.try_call(()), Some(rdata_o), "rdata {c}");
            }
            assert_eq!(
                h.peek.try_call(()),
                if rvalid_o { Some(rdata_o) } else { None },
                "peek {c}"
            );
            if let Some(acc) = enq_acc {
                assert_eq!(acc, wready_o, "write accept {c}");
            }
            if rready {
                assert_eq!(
                    h.deq.try_call(()),
                    if rvalid_o { Some(rdata_o) } else { None },
                    "read accept {c}"
                );
            }
        });
    }
}

macro_rules! prim_replay_test {
    ($name:ident, $ty:ty, $vec:expr, $urst:expr) => {
        #[test]
        fn $name() {
            for seed in [None, Some(0), Some(3), Some(11)] {
                let mut sim = Sim::new();
                if let Some(s) = seed {
                    sim.set_sched_seed(s);
                }
                let q = sim.add(<$ty>::construct());
                let h = prim_handles!(sim, &q, $ty);
                sim.elaborate().expect("elaborate");
                replay_prim(&mut sim, &h, $vec, stringify!($name), $urst);
            }
        }
    };
}

prim_replay_test!(replay_prim_d4_pass_oz, PrimFifoSyncCL<8, 4, true, true, false>, PRIM_D4_PASS_OZ, true);
prim_replay_test!(replay_prim_d4_nopass_nooz, PrimFifoSyncCL<8, 4, false, false, false>, PRIM_D4_NOPASS_NOOZ, true);
prim_replay_test!(replay_prim_d1_pass_oz_sec, PrimFifoSyncCL<8, 1, true, true, true>, PRIM_D1_PASS_OZ_SEC, false);
prim_replay_test!(replay_prim_d1_nopass_nooz, PrimFifoSyncCL<8, 1, false, false, false>, PRIM_D1_NOPASS_NOOZ, false);
prim_replay_test!(replay_prim_d2_pass_nooz_sec, PrimFifoSyncCL<8, 2, true, false, true>, PRIM_D2_PASS_NOOZ_SEC, true);

/// Depth 0 wire trace against the P-class passthrough type:
/// only the expressible checks (rvalid/peek/deq when a beat is
/// presented and popped the same cycle, full/depth/err).
/// `wready_o = rready_i` is not checked — it is the documented
/// P-class gap.
#[test]
fn replay_prim_d0_passthrough_pclass() {
    let mut sim = Sim::new();
    let q = sim.add(PrimFifoPassthroughCL::<8>::construct());
    let mut enq = Caller::unbound();
    let mut deq = Caller::unbound();
    let mut peek = Caller::unbound();
    let mut rvalid = Caller::unbound();
    let mut full = Caller::unbound();
    let mut depth = Caller::unbound();
    let mut err = Caller::unbound();
    bind(&mut enq, &q, PrimFifoPassthroughCL::<8>::enq_ref());
    bind(&mut deq, &q, PrimFifoPassthroughCL::<8>::deq_ref());
    bind(&mut peek, &q, PrimFifoPassthroughCL::<8>::peek_ref());
    bind(&mut rvalid, &q, PrimFifoPassthroughCL::<8>::rvalid_ref());
    bind(&mut full, &q, PrimFifoPassthroughCL::<8>::full_ref());
    bind(&mut depth, &q, PrimFifoPassthroughCL::<8>::depth_ref());
    bind(&mut err, &q, PrimFifoPassthroughCL::<8>::err_ref());
    sim.declare_external(&enq);
    sim.declare_external(&deq);
    sim.declare_external(&peek);
    sim.declare_external(&rvalid);
    sim.declare_external(&full);
    sim.declare_external(&depth);
    sim.declare_external(&err);
    sim.elaborate().expect("elaborate");
    for (cycle, &v) in PRIM_D0_PASS.iter().enumerate() {
        let wvalid = v & 1 != 0;
        let rready = v & 2 != 0;
        let wdata = Bits::<8>::from_u64(((v >> 3) & 0xff) as u64);
        let rvalid_o = v & (1 << 12) != 0;
        let rdata_o = Bits::<8>::from_u64(((v >> 18) & 0xff) as u64);
        sim.tick_with(|| {
            if wvalid {
                // P-class: always accepted (upstream accepts
                // only when rready_i; an unpopped beat drops).
                assert!(enq.try_call(wdata).is_some(), "enq cycle={cycle}");
            }
            assert_eq!(rvalid.try_call(()), Some(rvalid_o), "rvalid cycle={cycle}");
            assert_eq!(full.try_call(()), Some(true), "full cycle={cycle}");
            assert_eq!(depth.try_call(()), Some(0), "depth cycle={cycle}");
            assert_eq!(err.try_call(()), Some(false), "err cycle={cycle}");
            assert_eq!(
                peek.try_call(()),
                if rvalid_o { Some(rdata_o) } else { None },
                "peek cycle={cycle}"
            );
            if rready {
                assert_eq!(
                    deq.try_call(()),
                    if rvalid_o { Some(rdata_o) } else { None },
                    "deq cycle={cycle}"
                );
            }
        });
    }
}

// ---- golden models ----

struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0 >> 33
    }
    fn bit(&mut self, pct: u64) -> bool {
        self.next() % 100 < pct
    }
}

/// cc golden model from the RTL equations.
struct CcModel {
    q: VecDeque<u32>,
    depth: usize,
    ft: bool,
}
impl CcModel {
    /// Returns (full, empty, usage, peek, enq_acc, deq_val).
    fn cycle(
        &mut self,
        push: bool,
        data: u32,
        pop: bool,
        flush: bool,
        clr: bool,
    ) -> (bool, bool, u32, Option<u32>, bool, Option<u32>) {
        let full = self.q.len() == self.depth;
        let was_empty = self.q.is_empty();
        let empty = was_empty && !(self.ft && push);
        let usage = self.q.len() as u32;
        let head = if was_empty { data } else { self.q[0] };
        let peek = if empty { None } else { Some(head) };
        let enq_acc = push && !full;
        let deq_val = if pop && !empty { Some(head) } else { None };
        if flush || clr {
            self.q.clear();
        } else {
            let mut store = enq_acc;
            if pop && !empty {
                if was_empty {
                    store = false; // fall-through beat not stored
                } else {
                    self.q.pop_front();
                }
            }
            if store {
                self.q.push_back(data);
            }
        }
        (full, empty, usage, peek, enq_acc, deq_val)
    }
}

macro_rules! cc_golden_test {
    ($name:ident, $ty:ty, $depth:expr, $ft:expr) => {
        #[test]
        fn $name() {
            for seed in [1u64, 42, 99] {
                let mut sim = Sim::new();
                sim.set_sched_seed(seed);
                let q = sim.add(<$ty>::construct());
                let h = cc_handles!(sim, &q, $ty, full_ref, empty_ref);
                sim.elaborate().expect("elaborate");
                let mut model = CcModel {
                    q: VecDeque::new(),
                    depth: $depth,
                    ft: $ft,
                };
                let mut rng = Lcg(seed * 7919 + 13);
                for cycle in 0..600 {
                    let push = rng.bit(60);
                    let pop = rng.bit(55);
                    let flush = rng.bit(3);
                    let clr = !flush && rng.bit(3);
                    let data = (rng.next() % 1000) as u32;
                    let (full, empty, usage, peek, enq_acc, deq_val) =
                        model.cycle(push, data, pop, flush, clr);
                    sim.tick_with(|| {
                        if push {
                            assert_eq!(
                                h.enq.try_call(data).is_some(),
                                enq_acc,
                                "enq seed={seed} cycle={cycle}"
                            );
                        }
                        if flush {
                            assert!(h.flush.try_call(()).is_some());
                        }
                        if clr {
                            assert!(h.clr.try_call(()).is_some());
                        }
                        assert_eq!(h.a.try_call(()), Some(full), "full cycle={cycle}");
                        assert_eq!(h.b.try_call(()), Some(empty), "empty cycle={cycle}");
                        assert_eq!(h.usage.try_call(()), Some(usage), "usage cycle={cycle}");
                        assert_eq!(h.peek.try_call(()), peek, "peek cycle={cycle}");
                        if pop {
                            assert_eq!(h.deq.try_call(()), deq_val, "deq cycle={cycle}");
                        }
                    });
                }
            }
        }
    };
}

cc_golden_test!(golden_cc_fifo_ft0_d1, CcFifoCL<u32, 1>, 1, false);
cc_golden_test!(golden_cc_fifo_ft1_d1, CcFifoFallThroughCL<u32, 1>, 1, true);
cc_golden_test!(golden_cc_fifo_ft0_d3, CcFifoCL<u32, 3>, 3, false);
cc_golden_test!(golden_cc_fifo_ft1_d5, CcFifoFallThroughCL<u32, 5>, 5, true);
cc_golden_test!(golden_cc_fifo_ft0_d8, CcFifoCL<u32, 8>, 8, false);

/// prim golden model from the RTL equations (pointer form, so
/// stale `rdata` is modeled too).
struct PrimModel {
    storage: Vec<u8>,
    head: usize,
    tail: usize,
    count: usize,
    depth: usize,
    pass: bool,
    oz: bool,
    under_rst: bool,
}
impl PrimModel {
    fn new(depth: usize, pass: bool, oz: bool) -> Self {
        PrimModel {
            storage: vec![0; depth],
            head: 0,
            tail: 0,
            count: 0,
            depth,
            pass,
            oz,
            under_rst: depth >= 2,
        }
    }
    /// Returns (wready, rvalid, rdata, full, depth_o, enq_acc, deq_val).
    fn cycle(
        &mut self,
        wvalid: bool,
        wdata: u8,
        rready: bool,
        clr: bool,
    ) -> (bool, bool, u8, bool, u32, bool, Option<u8>) {
        let wready = self.count < self.depth && !self.under_rst;
        let fifo_empty = self.count == 0;
        let empty = fifo_empty && !(self.pass && wvalid);
        let rvalid = !empty && !self.under_rst;
        let rdata_int = if fifo_empty && self.pass && wvalid {
            wdata
        } else {
            self.storage[self.head]
        };
        let rdata = if self.oz && empty { 0 } else { rdata_int };
        let full = self.count == self.depth;
        let depth_o = self.count as u32;
        let enq_acc = wvalid && wready;
        let deq_val = if rready && rvalid { Some(rdata) } else { None };
        // Edge update.
        if clr {
            if enq_acc {
                self.storage[self.tail] = wdata;
            }
            self.head = 0;
            self.tail = 0;
            self.count = 0;
        } else {
            let mut store = enq_acc;
            if rready && rvalid {
                if fifo_empty {
                    // Pass-through: storage written, both
                    // pointers advance, count stays 0.
                    if store {
                        self.storage[self.tail] = wdata;
                        self.head = (self.head + 1) % self.depth;
                        self.tail = (self.tail + 1) % self.depth;
                    }
                    store = false;
                } else {
                    self.head = (self.head + 1) % self.depth;
                    self.count -= 1;
                }
            }
            if store {
                self.storage[self.tail] = wdata;
                self.tail = (self.tail + 1) % self.depth;
                self.count += 1;
            }
        }
        self.under_rst = false;
        (wready, rvalid, rdata, full, depth_o, enq_acc, deq_val)
    }
}

macro_rules! prim_golden_test {
    ($name:ident, $ty:ty, $depth:expr, $pass:expr, $oz:expr) => {
        #[test]
        fn $name() {
            for seed in [2u64, 43, 100] {
                let mut sim = Sim::new();
                sim.set_sched_seed(seed);
                let q = sim.add(<$ty>::construct());
                let h = prim_handles!(sim, &q, $ty);
                sim.elaborate().expect("elaborate");
                let mut model = PrimModel::new($depth, $pass, $oz);
                let mut rng = Lcg(seed * 104729 + 7);
                for cycle in 0..600 {
                    let wvalid = rng.bit(60);
                    let rready = rng.bit(55);
                    let clr = rng.bit(3);
                    let wdata = (rng.next() % 256) as u8;
                    let (wready, rvalid, rdata, full, depth_o, enq_acc, deq_val) =
                        model.cycle(wvalid, wdata, rready, clr);
                    sim.tick_with(|| {
                        if wvalid {
                            assert_eq!(
                                h.enq.try_call(Bits::<8>::from_u64(wdata as u64)).is_some(),
                                enq_acc,
                                "enq seed={seed} cycle={cycle}"
                            );
                        }
                        if clr {
                            assert!(h.clr.try_call(()).is_some());
                        }
                        assert_eq!(h.wready.try_call(()), Some(wready), "wready cycle={cycle}");
                        assert_eq!(h.rvalid.try_call(()), Some(rvalid), "rvalid cycle={cycle}");
                        if !(cycle == 0 && $depth >= 2) {
                            assert_eq!(
                                h.rdata.try_call(()),
                                Some(Bits::<8>::from_u64(rdata as u64)),
                                "rdata cycle={cycle}"
                            );
                        }
                        assert_eq!(h.full.try_call(()), Some(full), "full cycle={cycle}");
                        assert_eq!(h.depth.try_call(()), Some(depth_o), "depth cycle={cycle}");
                        assert_eq!(h.err.try_call(()), Some(false), "err cycle={cycle}");
                        assert_eq!(
                            h.peek.try_call(()),
                            if rvalid {
                                Some(Bits::<8>::from_u64(rdata as u64))
                            } else {
                                None
                            },
                            "peek cycle={cycle}"
                        );
                        if rready {
                            assert_eq!(
                                h.deq.try_call(()),
                                deq_val.map(|b| Bits::<8>::from_u64(b as u64)),
                                "deq cycle={cycle}"
                            );
                        }
                    });
                }
            }
        }
    };
}

prim_golden_test!(golden_prim_d1_pass_oz, PrimFifoSyncCL<8, 1, true, true, false>, 1, true, true);
prim_golden_test!(golden_prim_d1_nopass_nooz_sec, PrimFifoSyncCL<8, 1, false, false, true>, 1, false, false);
prim_golden_test!(golden_prim_d2_nopass_oz, PrimFifoSyncCL<8, 2, false, true, false>, 2, false, true);
prim_golden_test!(golden_prim_d3_pass_nooz, PrimFifoSyncCL<8, 3, true, false, false>, 3, true, false);
prim_golden_test!(golden_prim_d5_pass_oz_sec, PrimFifoSyncCL<8, 5, true, true, true>, 5, true, true);
prim_golden_test!(golden_prim_d8_nopass_nooz, PrimFifoSyncCL<8, 8, false, false, false>, 8, false, false);

/// Directed: no push-when-full even with a same-cycle pop
/// (both families), fall-through beat not stored when popped,
/// flush discards the same-cycle push, under-reset cycle only
/// for prim Depth >= 2, passthrough drop semantics.
#[test]
fn directed_contract_points() {
    // cc fall-through: push+pop on empty passes through.
    {
        let mut sim = Sim::new();
        let q = sim.add(CcFifoFallThroughCL::<u32, 2>::construct());
        let h = cc_handles!(sim, &q, CcFifoFallThroughCL<u32, 2>, full_ref, empty_ref);
                sim.elaborate().expect("elaborate");
        sim.tick_with(|| {
            assert!(h.enq.try_call(77).is_some());
            assert_eq!(h.b.try_call(()), Some(false), "empty_o low with push");
            assert_eq!(h.peek.try_call(()), Some(77));
            assert_eq!(h.deq.try_call(()), Some(77));
            assert_eq!(h.usage.try_call(()), Some(0));
        });
        sim.tick_with(|| {
            assert_eq!(h.b.try_call(()), Some(true), "beat was not stored");
            assert_eq!(h.usage.try_call(()), Some(0));
        });
        // Fill, then push-when-full with pop is rejected.
        sim.tick_with(|| assert!(h.enq.try_call(1).is_some()));
        sim.tick_with(|| assert!(h.enq.try_call(2).is_some()));
        sim.tick_with(|| {
            assert_eq!(h.a.try_call(()), Some(true), "full");
            assert!(h.enq.try_call(3).is_none(), "no push-when-full");
            assert_eq!(h.deq.try_call(()), Some(1));
        });
        sim.tick_with(|| {
            assert_eq!(h.usage.try_call(()), Some(1));
            assert!(h.enq.try_call(3).is_some(), "slot freed next cycle");
            assert_eq!(h.deq.try_call(()), Some(2));
        });
        // Flush discards same-cycle push; pop still honored.
        sim.tick_with(|| {
            assert!(h.enq.try_call(9).is_some());
            assert!(h.flush.try_call(()).is_some());
            assert_eq!(h.deq.try_call(()), Some(3));
        });
        sim.tick_with(|| {
            assert_eq!(h.usage.try_call(()), Some(0));
            assert_eq!(h.b.try_call(()), Some(true));
        });
    }
    // prim Depth 2: under-reset cycle rejects everything;
    // Depth 1 has none. tick_reset re-arms it.
    {
        let mut sim = Sim::new();
        let q = sim.add(PrimFifoSyncCL::<8, 2, true, true, false>::construct());
        let h = prim_handles!(sim, &q, PrimFifoSyncCL<8, 2, true, true, false>);
                sim.elaborate().expect("elaborate");
        sim.tick_with(|| {
            assert_eq!(h.wready.try_call(()), Some(false), "under-reset wready");
            assert_eq!(h.rvalid.try_call(()), Some(false), "under-reset rvalid");
            assert!(h.enq.try_call(Bits::<8>::from_u64(0xAA)).is_none());
            assert!(h.deq.try_call(()).is_none());
        });
        sim.tick_with(|| {
            assert_eq!(h.depth.try_call(()), Some(0), "under-reset push lost");
            assert!(h.enq.try_call(Bits::<8>::from_u64(0xBB)).is_some());
            assert_eq!(h.deq.try_call(()), Some(Bits::<8>::from_u64(0xBB)));
        });
        sim.tick_reset();
        sim.tick_with(|| {
            assert_eq!(h.wready.try_call(()), Some(false), "under-reset re-armed");
        });
    }
    {
        let mut sim = Sim::new();
        let q = sim.add(PrimFifoSyncCL::<8, 1, true, true, true>::construct());
        let h = prim_handles!(sim, &q, PrimFifoSyncCL<8, 1, true, true, true>);
                sim.elaborate().expect("elaborate");
        sim.tick_with(|| {
            assert_eq!(h.wready.try_call(()), Some(true), "no under-reset at Depth 1");
            assert!(h.enq.try_call(Bits::<8>::from_u64(0x11)).is_some());
            assert_eq!(h.rvalid.try_call(()), Some(true), "pass fall-through");
            assert_eq!(h.deq.try_call(()), Some(Bits::<8>::from_u64(0x11)));
            assert_eq!(h.err.try_call(()), Some(false));
        });
        sim.tick_with(|| {
            assert_eq!(h.depth.try_call(()), Some(0), "pass beat not stored");
        });
    }
    // Passthrough P-class: unpopped beat drops.
    {
        let mut sim = Sim::new();
        let q = sim.add(PrimFifoPassthroughCL::<8>::construct());
        let mut enq = Caller::unbound();
        let mut deq = Caller::unbound();
        bind(&mut enq, &q, PrimFifoPassthroughCL::<8>::enq_ref());
        bind(&mut deq, &q, PrimFifoPassthroughCL::<8>::deq_ref());
        sim.declare_external(&enq);
        sim.declare_external(&deq);
        sim.elaborate().expect("elaborate");
        sim.tick_with(|| assert!(enq.try_call(Bits::<8>::from_u64(5)).is_some()));
        sim.tick_with(|| assert!(deq.try_call(()).is_none(), "dropped"));
    }
}
