//! Independent packet-header goldens for the LiteX Packetizer and Depacketizer
//! translations. These check transferred wire beats, not equivalence to LiteX RTL.

use ratchet::{bind, Bits, Caller, Sim};
use ratchet_stdlib::packet::{
    DepacketizerCL, PacketHeaderBeat, PacketHeaderCycle, PacketHeaderField, PacketHeaderResult,
    PacketizerCL,
};

const DATA_BYTES: usize = 4;
const DATA_BITS: usize = 32;
const PARAM_BITS: usize = 24;
type Beat = PacketHeaderBeat<DATA_BITS, PARAM_BITS>;

const FIELD: PacketHeaderField = PacketHeaderField::new(0, 0, 24, true);
const FIELDS: [PacketHeaderField; 1] = [FIELD];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct WireBeat {
    first: bool,
    last: bool,
    data: u32,
    keep: u64,
    param: u32,
    error: u64,
}

fn byte_at(data: Bits<DATA_BITS>, lane: usize) -> u8 {
    ((data.to_u64() >> (lane * 8)) & 0xff) as u8
}

fn pack_bytes(bytes: &[u8]) -> u32 {
    let mut out = 0u32;
    for (i, byte) in bytes.iter().take(DATA_BYTES).enumerate() {
        out |= (*byte as u32) << (i * 8);
    }
    out
}

fn low_mask(bytes: usize) -> u64 {
    if bytes == 0 {
        0
    } else {
        (1u64 << bytes) - 1
    }
}

fn make_beat(first: bool, last: bool, bytes: &[u8], keep: u64, param: u32, error: u64) -> Beat {
    PacketHeaderBeat::new(
        first,
        last,
        Bits::<DATA_BITS>::from_u64(pack_bytes(bytes) as u64),
        keep,
        Bits::<PARAM_BITS>::from_u64(param as u64),
        error,
    )
}

fn make_packet(param: u32, payload: &[u8], error_bits: &[bool], with_keep: bool) -> Vec<Beat> {
    let count = if payload.is_empty() {
        1
    } else {
        payload.len().div_ceil(DATA_BYTES)
    };
    let mut out = Vec::with_capacity(count);
    for i in 0..count {
        let start = i * DATA_BYTES;
        let end = (start + DATA_BYTES).min(payload.len());
        let chunk = if payload.is_empty() {
            &[][..]
        } else {
            &payload[start..end]
        };
        let keep = if with_keep {
            low_mask(chunk.len())
        } else {
            low_mask(DATA_BYTES)
        };
        let mut error = 0u64;
        for lane in 0..chunk.len() {
            if error_bits.get(start + lane).copied().unwrap_or(false) {
                error |= 1 << lane;
            }
        }
        out.push(make_beat(i == 0, i + 1 == count, chunk, keep, param, error));
    }
    out
}

fn encode_header<const H: usize, const F: usize>(
    param: u32,
    fields: [PacketHeaderField; F],
) -> Vec<u8> {
    let mut header = vec![0u8; H];
    for field in fields {
        for bit in 0..field.width_bits {
            let param_bit = if field.swap_field_bytes {
                let byte = bit / 8;
                let in_byte = bit % 8;
                field.param_bit_offset + (field.width_bits / 8 - 1 - byte) * 8 + in_byte
            } else {
                field.param_bit_offset + bit
            };
            let header_bit = field.header_bit_offset + bit;
            if ((param >> param_bit) & 1) != 0 {
                header[(header_bit / 8) as usize] |= 1 << (header_bit % 8);
            }
        }
    }
    header
}

fn decode_header<const H: usize, const F: usize>(
    header: &[u8],
    fields: [PacketHeaderField; F],
) -> u32 {
    let mut param = 0u32;
    for field in fields {
        for bit in 0..field.width_bits {
            let header_bit = field.header_bit_offset + bit;
            let param_bit = if field.swap_field_bytes {
                let byte = bit / 8;
                let in_byte = bit % 8;
                field.param_bit_offset + (field.width_bits / 8 - 1 - byte) * 8 + in_byte
            } else {
                field.param_bit_offset + bit
            };
            if ((header[(header_bit / 8) as usize] >> (header_bit % 8)) & 1) != 0 {
                param |= 1 << param_bit;
            }
        }
    }
    assert!(header.len() >= H);
    param
}

fn golden_packetizer<
    const H: usize,
    const F: usize,
    const KEEP: bool,
    const FIRST: bool,
    const ERROR: bool,
>(
    input: &[Beat],
    fields: [PacketHeaderField; F],
) -> Vec<WireBeat> {
    let mut output = Vec::new();
    let mut at = 0usize;
    while at < input.len() {
        let start = at;
        while at < input.len() {
            let last = input[at].last;
            at += 1;
            if last {
                break;
            }
        }
        let packet = &input[start..at];
        let first = packet[0];
        if FIRST && !first.first {
            continue;
        }
        if H % DATA_BYTES == 0 {
            let header = encode_header::<H, F>(first.param.to_u64() as u32, fields);
            let header_words = H / DATA_BYTES;
            let empty = KEEP && packet.len() == 1 && packet[0].last && packet[0].keep == 0;
            for word in 0..header_words {
                let start = word * DATA_BYTES;
                output.push(WireBeat {
                    first: word == 0,
                    last: empty && word + 1 == header_words,
                    data: pack_bytes(&header[start..start + DATA_BYTES]),
                    keep: low_mask(DATA_BYTES),
                    param: 0,
                    error: 0,
                });
            }
            if !empty {
                for beat in packet {
                    output.push(WireBeat {
                        first: beat.first,
                        last: beat.last,
                        data: beat.data.to_u64() as u32,
                        keep: if KEEP {
                            beat.keep
                        } else {
                            low_mask(DATA_BYTES)
                        },
                        param: beat.param.to_u64() as u32,
                        error: if ERROR { beat.error } else { 0 },
                    });
                }
            }
            continue;
        }
        let mut bytes = encode_header::<H, F>(first.param.to_u64() as u32, fields);
        let mut errors = vec![false; H];
        for beat in packet {
            let keep = if KEEP {
                beat.keep
            } else {
                low_mask(DATA_BYTES)
            };
            for lane in 0..DATA_BYTES {
                if ((keep >> lane) & 1) != 0 {
                    bytes.push(byte_at(beat.data, lane));
                    errors.push(ERROR && ((beat.error >> lane) & 1) != 0);
                }
            }
        }
        if !KEEP {
            while bytes.len() % DATA_BYTES != 0 {
                bytes.push(0);
                errors.push(false);
            }
        }
        let words = bytes.len().div_ceil(DATA_BYTES);
        for word in 0..words {
            let start = word * DATA_BYTES;
            let end = (start + DATA_BYTES).min(bytes.len());
            let mut word_error = 0u64;
            for (lane, index) in (start..end).enumerate() {
                if errors[index] {
                    word_error |= 1 << lane;
                }
            }
            output.push(WireBeat {
                first: word == 0,
                last: word + 1 == words,
                data: pack_bytes(&bytes[start..end]),
                keep: if KEEP {
                    low_mask(end - start)
                } else {
                    low_mask(DATA_BYTES)
                },
                param: 0,
                error: word_error,
            });
        }
    }
    output
}

fn wire_from_result<const H: usize, const F: usize>(
    result: PacketHeaderResult<DATA_BITS, PARAM_BITS>,
) -> WireBeat {
    WireBeat {
        first: result.source.first,
        last: result.source.last,
        data: result.source.data.to_u64() as u32,
        keep: result.source.keep,
        param: result.source.param.to_u64() as u32,
        error: result.source.error,
    }
}

struct PacketizerHarness<
    const H: usize,
    const F: usize,
    const KEEP: bool,
    const FIRST: bool,
    const ERROR: bool,
> {
    sim: Sim,
    step: Caller<
        PacketHeaderCycle<DATA_BITS, PARAM_BITS, F>,
        PacketHeaderResult<DATA_BITS, PARAM_BITS>,
    >,
}

impl<const H: usize, const F: usize, const KEEP: bool, const FIRST: bool, const ERROR: bool>
    PacketizerHarness<H, F, KEEP, FIRST, ERROR>
{
    fn new() -> Self {
        let mut sim = Sim::new();
        let comp = sim.add(PacketizerCL::<
            DATA_BITS,
            PARAM_BITS,
            H,
            F,
            KEEP,
            FIRST,
            ERROR,
        >::construct());
        let mut step = Caller::unbound();
        bind(
            &mut step,
            &comp,
            PacketizerCL::<DATA_BITS, PARAM_BITS, H, F, KEEP, FIRST, ERROR>::step_ref(),
        );
        sim.declare_external(&step);
        sim.elaborate().expect("elaborate PacketizerCL");
        Self { sim, step }
    }

    fn cycle(
        &mut self,
        cycle: PacketHeaderCycle<DATA_BITS, PARAM_BITS, F>,
    ) -> PacketHeaderResult<DATA_BITS, PARAM_BITS> {
        let mut result = None;
        self.sim.tick_with(|| result = self.step.try_call(cycle));
        result.expect("PacketizerCL step call")
    }
}

struct DepacketizerHarness<const H: usize, const F: usize, const KEEP: bool, const ERROR: bool> {
    sim: Sim,
    step: Caller<
        PacketHeaderCycle<DATA_BITS, PARAM_BITS, F>,
        PacketHeaderResult<DATA_BITS, PARAM_BITS>,
    >,
}

impl<const H: usize, const F: usize, const KEEP: bool, const ERROR: bool>
    DepacketizerHarness<H, F, KEEP, ERROR>
{
    fn new() -> Self {
        let mut sim = Sim::new();
        let comp = sim.add(DepacketizerCL::<DATA_BITS, PARAM_BITS, H, F, KEEP, ERROR>::construct());
        let mut step = Caller::unbound();
        bind(
            &mut step,
            &comp,
            DepacketizerCL::<DATA_BITS, PARAM_BITS, H, F, KEEP, ERROR>::step_ref(),
        );
        sim.declare_external(&step);
        sim.elaborate().expect("elaborate DepacketizerCL");
        Self { sim, step }
    }

    fn cycle(
        &mut self,
        cycle: PacketHeaderCycle<DATA_BITS, PARAM_BITS, F>,
    ) -> PacketHeaderResult<DATA_BITS, PARAM_BITS> {
        let mut result = None;
        self.sim.tick_with(|| result = self.step.try_call(cycle));
        result.expect("DepacketizerCL step call")
    }
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0 >> 32
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

fn packetizer_input() -> Vec<Beat> {
    let mut input = vec![make_beat(
        false,
        true,
        &[0xee, 0xdd, 0xcc, 0xbb],
        0xf,
        0xabcdef,
        0,
    )];
    input.extend(make_packet(
        0x123456,
        &[1, 2, 3, 4, 5, 6, 7, 8, 9],
        &[true, false, true, false, true, false, true, false, true],
        true,
    ));
    input.extend(make_packet(0x654321, &[], &[], true));
    input.extend(make_packet(
        0x0badf0,
        &[0xa1, 0xa2, 0xa3],
        &[false, true, false],
        true,
    ));
    input
}

fn run_packetizer<
    const H: usize,
    const F: usize,
    const KEEP: bool,
    const FIRST: bool,
    const ERROR: bool,
>(
    input: &[Beat],
    fields: [PacketHeaderField; F],
    seed: u64,
) -> Vec<WireBeat> {
    let expected = golden_packetizer::<H, F, KEEP, FIRST, ERROR>(input, fields);
    let mut h = PacketizerHarness::<H, F, KEEP, FIRST, ERROR>::new();
    let mut rng = Rng(seed | 1);
    let mut index = 0usize;
    let mut output = Vec::new();
    let mut stalled: Option<WireBeat> = None;
    for cycle in 0..3000 {
        let sink_valid = index < input.len();
        let sink = input
            .get(index)
            .copied()
            .unwrap_or_else(|| make_beat(false, false, &[], 0, 0, 0));
        let ready = rng.below(100) < 67 && cycle % 13 > 2;
        let result = h.cycle(PacketHeaderCycle {
            sink_valid,
            sink,
            source_ready: ready,
            fields,
        });
        if let Some(prev) = stalled {
            assert!(
                result.source_valid,
                "stalled output disappeared at cycle {cycle}"
            );
            assert_eq!(
                wire_from_result::<H, F>(result),
                prev,
                "stalled output changed at cycle {cycle}"
            );
        }
        stalled = if result.source_valid && !ready {
            Some(wire_from_result::<H, F>(result))
        } else {
            None
        };
        if result.source_valid && ready {
            output.push(wire_from_result::<H, F>(result));
        }
        if sink_valid && result.sink_ready {
            index += 1;
        }
        if index == input.len() && output.len() == expected.len() {
            break;
        }
    }
    assert_eq!(
        index,
        input.len(),
        "Packetizer accepted all presented input"
    );
    assert_eq!(
        output, expected,
        "Packetizer transferred output against independent byte-stream golden"
    );
    output
}

fn golden_depacketizer<const H: usize, const F: usize, const KEEP: bool>(
    input: &[WireBeat],
    fields: [PacketHeaderField; F],
) -> Vec<WireBeat> {
    let mut output = Vec::new();
    let mut at = 0usize;
    while at < input.len() {
        let start = at;
        while at < input.len() {
            let last = input[at].last;
            at += 1;
            if last {
                break;
            }
        }
        let packet = &input[start..at];
        let mut bytes = Vec::new();
        let mut errors = Vec::new();
        for beat in packet {
            for lane in 0..DATA_BYTES {
                if !KEEP || ((beat.keep >> lane) & 1) != 0 {
                    bytes.push(((beat.data >> (lane * 8)) & 0xff) as u8);
                    errors.push(((beat.error >> lane) & 1) != 0);
                }
            }
        }
        if bytes.len() < H {
            continue;
        }
        let param = decode_header::<H, F>(&bytes[..H], fields);
        let mut payload = bytes[H..].to_vec();
        let mut payload_errors = errors[H..].to_vec();
        if !KEEP {
            let header_beats = H.div_ceil(DATA_BYTES);
            let output_words = packet.len().saturating_sub(header_beats);
            payload.truncate(output_words * DATA_BYTES);
            payload_errors.truncate(output_words * DATA_BYTES);
        }
        if payload.is_empty() {
            continue;
        }
        let words = payload.len().div_ceil(DATA_BYTES);
        for word in 0..words {
            let start = word * DATA_BYTES;
            let end = (start + DATA_BYTES).min(payload.len());
            let mut error = 0u64;
            for (lane, idx) in (start..end).enumerate() {
                if payload_errors[idx] {
                    error |= 1 << lane;
                }
            }
            output.push(WireBeat {
                first: word == 0,
                last: word + 1 == words,
                data: pack_bytes(&payload[start..end]),
                keep: if KEEP {
                    low_mask(end - start)
                } else {
                    low_mask(DATA_BYTES)
                },
                param,
                error,
            });
        }
    }
    output
}

fn run_depacketizer<const H: usize, const F: usize, const KEEP: bool, const ERROR: bool>(
    input: &[WireBeat],
    fields: [PacketHeaderField; F],
    seed: u64,
) -> Vec<WireBeat> {
    let expected = golden_depacketizer::<H, F, KEEP>(input, fields);
    let mut h = DepacketizerHarness::<H, F, KEEP, ERROR>::new();
    let mut rng = Rng(seed | 1);
    let mut index = 0usize;
    let mut output = Vec::new();
    let mut stalled: Option<WireBeat> = None;
    for cycle in 0..3000 {
        let sink_valid = index < input.len();
        let raw = input.get(index).copied().unwrap_or(WireBeat {
            first: false,
            last: false,
            data: 0,
            keep: 0,
            param: 0,
            error: 0,
        });
        let sink = PacketHeaderBeat::new(
            raw.first,
            raw.last,
            Bits::<DATA_BITS>::from_u64(raw.data as u64),
            raw.keep,
            Bits::<PARAM_BITS>::from_u64(raw.param as u64),
            raw.error,
        );
        let ready = rng.below(100) < 61 && cycle % 11 > 1;
        let result = h.cycle(PacketHeaderCycle {
            sink_valid,
            sink,
            source_ready: ready,
            fields,
        });
        let observed = wire_from_result::<H, F>(result);
        if let Some(prev) = stalled {
            assert!(
                result.source_valid,
                "stalled Depacketizer output disappeared at cycle {cycle}"
            );
            assert_eq!(
                observed, prev,
                "stalled Depacketizer output changed at cycle {cycle}"
            );
        }
        stalled = if result.source_valid && !ready {
            Some(observed)
        } else {
            None
        };
        if result.source_valid && ready {
            output.push(observed);
        }
        if sink_valid && result.sink_ready {
            index += 1;
        }
        if index == input.len() && output.len() == expected.len() {
            break;
        }
    }
    assert_eq!(
        index,
        input.len(),
        "Depacketizer accepted all presented input"
    );
    assert_eq!(
        output, expected,
        "Depacketizer output against independent header-removal golden"
    );
    output
}

fn directed_packetizer_input() -> Vec<Beat> {
    let input = packetizer_input();
    // Keep-qualified first beat with no payload represents a header-only packet.
    input
}

#[test]
fn packetizer_aligned_and_unaligned_directed_goldens() {
    let input = directed_packetizer_input();
    for seed in [1, 0x1234, 0xfeed] {
        let h3 = run_packetizer::<3, 1, true, true, true>(&input, FIELDS, seed);
        let h4 = run_packetizer::<4, 1, true, true, true>(&input, FIELDS, seed ^ 0x44);
        let h5 = run_packetizer::<5, 1, true, true, true>(&input, FIELDS, seed ^ 0x55);
        run_depacketizer::<3, 1, true, true>(&h3, FIELDS, seed ^ 0x33);
        run_depacketizer::<4, 1, true, true>(&h4, FIELDS, seed ^ 0x44);
        run_depacketizer::<5, 1, true, true>(&h5, FIELDS, seed ^ 0x55);
    }
}

#[test]
fn packetizer_seeded_random_golden_and_byte_error_shifts() {
    for seed in [7u64, 19, 2026, 0xA5A5, 0xBAD5EED] {
        let mut rng = Rng(seed);
        let mut input = Vec::new();
        for packet in 0..24 {
            if rng.below(4) == 0 {
                input.push(make_beat(false, true, &[0xf0, 0x0f, 0xaa, 0x55], 0xf, 0, 0));
            }
            let len = rng.below(19) as usize;
            let mut payload = Vec::new();
            let mut errors = Vec::new();
            for _ in 0..len {
                payload.push(rng.next() as u8);
                errors.push(rng.below(2) != 0);
            }
            input.extend(make_packet(
                (rng.next() as u32) & 0x00ff_ffff,
                &payload,
                &errors,
                true,
            ));
            if packet % 7 == 0 {
                input.extend(make_packet(rng.next() as u32 & 0x00ff_ffff, &[], &[], true));
            }
        }
        let wire = run_packetizer::<3, 1, true, true, true>(&input, FIELDS, seed ^ 0x9191);
        run_depacketizer::<3, 1, true, true>(&wire, FIELDS, seed ^ 0x8181);
    }
}

#[test]
fn packetizer_and_depacketizer_without_keep_preserve_whole_words() {
    let mut input = Vec::new();
    input.extend(make_packet(
        0x123456,
        &[1, 2, 3, 4, 5, 6, 7, 8],
        &[false; 8],
        false,
    ));
    input.extend(make_packet(0x654321, &[9, 10, 11, 12], &[false; 4], false));
    let wire = run_packetizer::<3, 1, false, false, false>(&input, FIELDS, 0x6123);
    let got = run_depacketizer::<3, 1, false, false>(&wire, FIELDS, 0x4512);
    let expected_payload = [
        WireBeat {
            first: true,
            last: false,
            data: 0x0403_0201,
            keep: 0xf,
            param: 0x123456,
            error: 0,
        },
        WireBeat {
            first: false,
            last: true,
            data: 0x0807_0605,
            keep: 0xf,
            param: 0x123456,
            error: 0,
        },
        WireBeat {
            first: true,
            last: true,
            data: 0x0c0b_0a09,
            keep: 0xf,
            param: 0x654321,
            error: 0,
        },
    ];
    assert_eq!(got, expected_payload);
}

#[test]
fn depacketizer_drops_header_only_and_truncated_header() {
    let mut input = golden_packetizer::<5, 1, true, true, true>(&packetizer_input(), FIELDS);
    // A packet that ends after only four of the five header bytes.
    input.push(WireBeat {
        first: true,
        last: true,
        data: 0x4433_2211,
        keep: 0xf,
        param: 0,
        error: 0,
    });
    let got = run_depacketizer::<5, 1, true, true>(&input, FIELDS, 0x5011);
    let expected = golden_depacketizer::<5, 1, true>(&input, FIELDS);
    assert_eq!(got, expected);
    assert!(
        got.iter().all(|b| b.param != 0),
        "only packets carrying a decoded header with payload should escape"
    );
}
