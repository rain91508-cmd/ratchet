//! copy_from_slice fixture: every deref-coercion source
//! form must copy element data, never the container
//! header. The `&Vec<T>` form copied the {cap, ptr, len}
//! header words (WHAT ratchet-picorv32 `SocCL::construct`
//! firmware load: `code[..memory.len()]
//! .copy_from_slice(&memory)` put cap/ptr in code[0..3]
//! and the CPU trapped), and an untyped array literal
//! into a `[u8; N]` destination copied i32 elements.
//! The plain-method and action objects must exist
//! (compiled, not rustc fallback bodies, which would
//! also pass the test). CL action bodies cannot call
//! copy_from_slice at all (purity whitelist), so the
//! component below is trivial and Builder carries the
//! coverage, as in the picorv32 construct.
use ratchet::{cl_component, cl_impl, ClTrace};

#[derive(Clone, Copy, ClTrace)]
pub struct Pair {
    pub a: u32,
    pub b: u32,
}

fn sum4(a: [u32; 4]) -> u64 {
    (a[0] as u64)
        .wrapping_add((a[1] as u64) << 8)
        .wrapping_add((a[2] as u64) << 16)
        .wrapping_add((a[3] as u64) << 24)
}

fn sum4_u8(a: [u8; 4]) -> u64 {
    (a[0] as u64)
        .wrapping_add((a[1] as u64) << 8)
        .wrapping_add((a[2] as u64) << 16)
        .wrapping_add((a[3] as u64) << 24)
}

/// `&mut [T]` destination parameter, `&[T]` source
/// parameter (the keccak `block[..].copy_from_slice(rem)`
/// shape, with the destination as a slice value).
fn copy_param(dst: &mut [u32], src: &[u32]) {
    dst.copy_from_slice(src);
}

pub struct Builder;

impl Builder {
    pub fn build(seed: u64) -> u64 {
        let mut acc = seed;

        // &Vec<T> into an array range (the reported shape).
        let memory: Vec<u32> = vec![11, 22, 33, 44];
        let mut code = [0u32; 4];
        code[..memory.len()].copy_from_slice(&memory);
        acc = acc.wrapping_mul(31).wrapping_add(sum4(code));

        // &mut Vec<T>.
        let mut v: Vec<u32> = vec![11, 22, 33, 44];
        let mut dst = [0u32; 4];
        dst[..].copy_from_slice(&mut v);
        acc = acc.wrapping_mul(31).wrapping_add(sum4(dst));

        // &[T] variable (deref-coerced at the let).
        let s: &[u32] = &memory;
        let mut dst = [0u32; 4];
        dst[..].copy_from_slice(s);
        acc = acc.wrapping_mul(31).wrapping_add(sum4(dst));

        // &[T; N] and typed array literal.
        let a = [11u32, 22, 33, 44];
        let mut dst = [0u32; 4];
        dst[..].copy_from_slice(&a);
        acc = acc.wrapping_mul(31).wrapping_add(sum4(dst));
        let mut dst = [0u32; 4];
        dst[..].copy_from_slice(&[11u32, 22, 33, 44]);
        acc = acc.wrapping_mul(31).wrapping_add(sum4(dst));

        // Untyped array literal into [u8; N]: elements are
        // u8, not the i32 default.
        let mut dst = [0u8; 4];
        dst[..].copy_from_slice(&[11, 22, 33, 44]);
        acc = acc.wrapping_mul(31).wrapping_add(sum4_u8(dst));

        // Byte-string literal.
        let mut dst = [0u8; 4];
        dst[..].copy_from_slice(b"wxyz");
        acc = acc.wrapping_mul(31).wrapping_add(sum4_u8(dst));

        // &Vec<u8> / &Vec<u64>: element size must not
        // matter (the header copy scaled with it).
        let v8: Vec<u8> = vec![11, 22, 33, 44];
        let mut dst = [0u8; 4];
        dst[..].copy_from_slice(&v8);
        acc = acc.wrapping_mul(31).wrapping_add(sum4_u8(dst));
        let v64: Vec<u64> = vec![11, 22, 33, 44];
        let mut dst = [0u64; 4];
        dst[..].copy_from_slice(&v64);
        acc = acc.wrapping_mul(31).wrapping_add(
            dst[0]
                .wrapping_add(dst[1] << 8)
                .wrapping_add(dst[2] << 16)
                .wrapping_add(dst[3] << 24),
        );

        // &Vec<struct>.
        let vp: Vec<Pair> = vec![Pair { a: 11, b: 1 }, Pair { a: 22, b: 2 }];
        let mut dst = [Pair { a: 0, b: 0 }; 2];
        dst[..].copy_from_slice(&vp);
        acc = acc.wrapping_mul(31).wrapping_add(
            (dst[0].a as u64)
                .wrapping_add((dst[1].a as u64) << 8)
                .wrapping_add((dst[0].b as u64) << 16)
                .wrapping_add((dst[1].b as u64) << 24),
        );

        // &Box<[T; N]>.
        let b: Box<[u32; 4]> = Box::new([11, 22, 33, 44]);
        let mut dst = [0u32; 4];
        dst[..].copy_from_slice(&b);
        acc = acc.wrapping_mul(31).wrapping_add(sum4(dst));

        // Whole-array and whole-Vec destinations.
        let mut dst = [0u32; 4];
        dst.copy_from_slice(&a);
        acc = acc.wrapping_mul(31).wrapping_add(sum4(dst));
        let mut dst: Vec<u32> = vec![0, 0, 0, 0];
        dst.copy_from_slice(&a);
        acc = acc
            .wrapping_mul(31)
            .wrapping_add(sum4([dst[0], dst[1], dst[2], dst[3]]));

        // &mut [T] destination variable.
        let mut dst = [0u32; 4];
        let s: &mut [u32] = &mut dst[..];
        s.copy_from_slice(&a);
        acc = acc.wrapping_mul(31).wrapping_add(sum4(dst));

        // Slice parameters on both sides.
        let mut dst = [0u32; 4];
        copy_param(&mut dst[..], &memory);
        acc = acc.wrapping_mul(31).wrapping_add(sum4(dst));

        acc
    }

    /// Length mismatch must panic, never over-read.
    pub fn mismatch() -> u64 {
        let v: Vec<u32> = vec![11, 22];
        let mut dst = [0u32; 4];
        dst[..].copy_from_slice(&v);
        sum4(dst)
    }
}

#[cl_component]
pub struct ProbeCL {
    #[state(default = 0)]
    pub total: u64,
}

impl ProbeCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl ProbeCL {
    #[once]
    pub fn up(&mut self) {
        self.total = self.total.wrapping_add(1);
    }
}
