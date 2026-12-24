//! SP 800-185 cSHAKE/KMAC golden tests.
//!
//! cSHAKE examples are cross-checked with the published SP 800-185
//! Email Signature example and PyCryptodome; KMAC/KMACXOF vectors are
//! cross-checked with OpenSSL 3.0.13's KMAC provider. Inputs and output
//! lengths are embedded here so the tests do not require either tool.
use ratchet_stdlib::cshake_kmac::{
    cshake128, cshake256, kmac128, kmac256, kmacxof128, kmacxof256, pure,
};
use ratchet_stdlib::keccak::shake128;

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn encoded_bytes(encoded: ratchet_stdlib::cshake_kmac::EncodedInteger) -> Vec<u8> {
    let all = encoded.value.to_be_bytes();
    all[all.len() - usize::from(encoded.len)..].to_vec()
}

#[test]
fn left_and_right_encode_golden_cases() {
    assert_eq!(hex(&encoded_bytes(pure::left_encode(0))), "0100");
    assert_eq!(hex(&encoded_bytes(pure::right_encode(0))), "0001");
    assert_eq!(hex(&encoded_bytes(pure::left_encode(0x010203))), "03010203");
    assert_eq!(
        hex(&encoded_bytes(pure::right_encode(0x010203))),
        "01020303"
    );
    assert_eq!(
        hex(&encoded_bytes(pure::left_encode(u64::MAX))),
        "08ffffffffffffffff"
    );
    assert_eq!(
        hex(&encoded_bytes(pure::right_encode(u64::MAX))),
        "ffffffffffffffff08"
    );
}

#[test]
fn cshake_sp800_185_examples() {
    let msg = [0x00, 0x01, 0x02, 0x03];
    let mut out128 = [0u8; 32];
    cshake128(&msg, b"", b"Email Signature", &mut out128);
    assert_eq!(
        hex(&out128),
        "c1c36925b6409a04f1b504fcbca9d82b4017277cb5ed2b2065fc1d3814d5aaf5"
    );

    let mut out256 = [0u8; 64];
    cshake256(&msg, b"", b"Email Signature", &mut out256);
    assert_eq!(
        hex(&out256),
        "d008828e2b80ac9d2218ffee1d070c48b8e4c87bff32c9699d5b6896eee0edd1\
         64020e2be0560858d9c00c037e34a96937c561a74c412bb4c746469527281c8c"
    );
}

#[test]
fn cshake_rate_edges_and_multiblock_inputs() {
    let msg_for = |n: usize| -> Vec<u8> { (0..n).map(|i| (i * 13 + 7) as u8).collect() };

    for (n, expected) in [
        (
            167,
            "8bb1615d8f5667ff2ed6a976513567d64012689320682f709536f541b8c13235",
        ),
        (
            168,
            "863157a16c7d6384c3e6328b2797cba90042004169f55752c0a64747f2f580b7",
        ),
        (
            169,
            "a1bb81d6f734e1d519ac0bb7658e00a85d9a96066806c4bba17f417e89c9fe9e",
        ),
        (
            300,
            "3b3e56c916147aaf3b7f9f40ab442c24d44d5e226277b4919d5e4c70cbc8b7d1",
        ),
    ] {
        let mut out = [0u8; 32];
        cshake128(&msg_for(n), b"", b"ratchet boundary", &mut out);
        assert_eq!(hex(&out), expected, "cSHAKE128 input length {n}");
    }

    for (n, expected) in [
        (
            135,
            "0f6a4828305d9270620b107b0e6f09ddfeda0b68226eb0b4d0c849840014d71829ab9c28ad4daa2bff4caf8f48961d783351262d5f3b7dacaca40dc71482c863",
        ),
        (
            136,
            "0d9b4ddd0c22897b8527e52e8e29535fdba095d1500eb00ace23f9dad95f7c44c520d0e5efea99873c483924f13ce4e84dd358d684aedbecc9293334426eb5f5",
        ),
        (
            137,
            "0091cf1a554140e3220196476f30a27919a217f95615ec1285333d529a33577945031db21e85052fc8b6c987c2b31193fb0730d6993260e215ae432e733bb3ba",
        ),
        (
            300,
            "bcfadc332b233d5e4d1545f40facbc0250418459aa7964578a01f44f0926581751e4793eff4d0b34a520544d51d2273deb7c9afd1124caf5238c16ac395b4e2b",
        ),
    ] {
        let mut out = [0u8; 64];
        cshake256(&msg_for(n), b"", b"ratchet boundary", &mut out);
        assert_eq!(hex(&out), expected, "cSHAKE256 input length {n}");
    }
}

#[test]
fn empty_name_and_customization_fall_back_to_shake() {
    let msg = b"abc";
    let mut shake128_out = [0u8; 200];
    let mut cshake128_out = [0u8; 200];
    shake128(msg, &mut shake128_out);
    cshake128(msg, b"", b"", &mut cshake128_out);
    assert_eq!(cshake128_out, shake128_out);

    let mut cshake256_out = [0u8; 64];
    cshake256(msg, b"", b"", &mut cshake256_out);
    assert_eq!(
        hex(&cshake256_out),
        "483366601360a8771c6863080cc4114d8db44530f8f1e1ee4f94ea37e78b5739\
         d5a15bef186a5386c75744c0527e1faa9f8726e462a12a4feb06bd8801e751e4"
    );
}

#[test]
fn kmac_and_kmacxof_known_answers() {
    let key: Vec<u8> = (0x40..=0x5f).collect();
    let msg = [0x00, 0x01, 0x02, 0x03];

    let mut mac128 = [0u8; 32];
    kmac128(&key, &msg, b"", &mut mac128);
    assert_eq!(
        hex(&mac128),
        "e5780b0d3ea6f7d3a429c5706aa43a00fadbd7d49628839e3187243f456ee14e"
    );

    let mut mac256 = [0u8; 64];
    kmac256(&key, &msg, b"", &mut mac256);
    assert_eq!(
        hex(&mac256),
        "2ebd1622de2de44174e3477206060d7f64489a639b7545649132317609fa214f\
         4c8ac90630fb4c757fba074b15186fe452ae71b6a1e443bf54059e090c11ae20"
    );

    let mut xof128 = [0u8; 32];
    kmacxof128(&key, &msg, b"", &mut xof128);
    assert_eq!(
        hex(&xof128),
        "cd83740bbd92ccc8cf032b1481a0f4460e7ca9dd12b08a0c4031178bacd6ec35"
    );
    let mut xof128_short = [0u8; 16];
    kmacxof128(&key, &msg, b"", &mut xof128_short);
    assert_eq!(&xof128_short, &xof128[..16]);
    assert_ne!(&xof128[..16], &mac128[..16]);

    let mut xof256 = [0u8; 64];
    kmacxof256(&key, &msg, b"", &mut xof256);
    assert_eq!(
        hex(&xof256),
        "1c7f9bf1c335c97dfa48fba50027059230f1ba42ae749ad5342f965dd4d73d0c\
         de89b50b264e199cc6929edfd012b7a13ad7b8fd8f7ddd3f2758068fe2a347f0"
    );
    let mut xof256_short = [0u8; 32];
    kmacxof256(&key, &msg, b"", &mut xof256_short);
    assert_eq!(&xof256_short, &xof256[..32]);
    assert_ne!(&xof256[..32], &mac256[..32]);
}
