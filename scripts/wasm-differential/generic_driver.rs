// Native twin template for generic.mjs: run.py substitutes
// the __...__ placeholders with per-case shim symbols,
// export declarations, and the stimulus spec, then links
// the result against the native model_*.o objects. Shim
// representations and semantics mirror generic.mjs exactly.
#![allow(dead_code, unused_variables)]

const BASE: usize = __BASE__;
const END: usize = __END__;
const DESC: usize = __DESC__;
const OUT: usize = __OUT__;
const OUT_SIZE: usize = __OUT_SIZE__;
const OUT_LOG: usize = __OUT_LOG__;
const LOG: usize = __LOG__;
const COUNTER: usize = __COUNTER__;
const ARG_ADDRS: [usize; 4] = __ARG_ADDRS__;
const LAYOUTS: &[u64] = __LAYOUTS__;

static mut MEM: *mut u8 = std::ptr::null_mut();
static mut LOG_N: usize = 0;
static mut CALLER_N: usize = 0;
fn at(off: usize) -> *mut u8 { unsafe { MEM.add(off) } }
fn rel(p: *const u8) -> usize { p as usize - unsafe { MEM } as usize }
unsafe fn rd64(p: *const u8) -> u64 { (p as *const u64).read_unaligned() }
unsafe fn wr64(p: *mut u8, v: u64) { (p as *mut u64).write_unaligned(v) }

unsafe fn log_call(id: u32, result: i32, arg: *const u8, arg_size: usize) {
    let o = LOG + LOG_N * 40;
    LOG_N += 1;
    (at(o) as *mut u32).write_unaligned(id);
    (at(o + 4) as *mut i32).write_unaligned(result);
    std::ptr::write_bytes(at(o + 8), 0, 32);
    if arg_size > 0 {
        std::ptr::copy_nonoverlapping(arg, at(o + 8), arg_size.min(32));
    }
    // Declared struct-padding ranges in the logged arg (see
    // run.py log_zero): native stack padding vs zeroed wasm.
    for (a, b) in __LOG_ZERO__ {
        std::ptr::write_bytes(at(o + 8 + a), 0, b - a);
    }
}

// op: 0 try_call, 1 call, 2 rdy
unsafe fn caller_op(ptr: *const u8, arg: *const u8, out: *mut u8,
                    arg_size: usize, ret_size: usize, op: u8) -> i32 {
    if *ptr == 0 { return if op == 1 { 10 } else { -1 }; }
    let n = CALLER_N;
    CALLER_N += 1;
    let accept = (n % __ACCEPT_MOD__) != __REJECT_RESIDUE__;
    let result = match op {
        2 => if accept { 1 } else { 0 },
        1 => if accept { 0 } else { 11 },
        _ => if accept { 1 } else { 0 },
    };
    if accept && op != 2 {
        for i in 0..ret_size {
            *out.add(i) = (0x40 + n * 7 + i) as u8;
        }
    }
    log_call((rel(ptr) - BASE) as u32, result, arg, arg_size);
    result
}

unsafe fn bits_read(ptr: *const u8, w: usize) -> [u64; 8] {
    let mut v = [0u64; 8];
    for i in 0..8 { v[i] = rd64(ptr.add(i * 8)); }
    if w < 512 {
        let full = w / 64;
        let rem = w % 64;
        if rem != 0 {
            v[full] &= (1u64 << rem) - 1;
            for x in v.iter_mut().skip(full + 1) { *x = 0; }
        } else {
            for x in v.iter_mut().skip(full) { *x = 0; }
        }
    }
    v
}
unsafe fn bits_write(ptr: *mut u8, w: usize, mut v: [u64; 8]) {
    if w < 512 {
        let full = w / 64;
        let rem = w % 64;
        if rem != 0 {
            v[full] &= (1u64 << rem) - 1;
            for x in v.iter_mut().skip(full + 1) { *x = 0; }
        } else {
            for x in v.iter_mut().skip(full) { *x = 0; }
        }
    }
    for i in 0..8 { wr64(ptr.add(i * 8), v[i]); }
}
fn bits_bin(a: [u64; 8], b: [u64; 8], op: u8) -> [u64; 8] {
    let mut r = [0u64; 8];
    match op {
        0 => { // add
            let mut c = 0u128;
            for i in 0..8 {
                let s = a[i] as u128 + b[i] as u128 + c;
                r[i] = s as u64;
                c = s >> 64;
            }
        }
        1 => { // sub
            let mut borrow = 0i128;
            for i in 0..8 {
                let s = a[i] as i128 - b[i] as i128 - borrow;
                r[i] = s as u64;
                borrow = if s < 0 { 1 } else { 0 };
            }
        }
        2 => { // mul (low 512 bits)
            for i in 0..8 {
                let mut c = 0u128;
                for j in 0..8 - i {
                    let s = a[i] as u128 * b[j] as u128 + r[i + j] as u128 + c;
                    r[i + j] = s as u64;
                    c = s >> 64;
                }
            }
        }
        3 => for i in 0..8 { r[i] = a[i] & b[i]; },
        4 => for i in 0..8 { r[i] = a[i] | b[i]; },
        _ => for i in 0..8 { r[i] = a[i] ^ b[i]; },
    }
    r
}
fn bits_shift(a: [u64; 8], sh: usize, left: bool) -> [u64; 8] {
    let mut r = [0u64; 8];
    if sh >= 512 { return r; }
    let (word, bit) = (sh / 64, sh % 64);
    for i in 0..8 {
        r[i] = if left {
            let lo = if i >= word { a[i - word] << bit } else { 0 };
            let hi = if bit != 0 && i > word { a[i - word - 1] >> (64 - bit) } else { 0 };
            lo | hi
        } else {
            let hi = if i + word < 8 { a[i + word] >> bit } else { 0 };
            let lo = if bit != 0 && i + word + 1 < 8 { a[i + word + 1] << (64 - bit) } else { 0 };
            hi | lo
        };
    }
    r
}

__SHIMS__

__EXPORTS__

struct Instance {
    addr: usize,
    init: &'static [(usize, &'static [u8])],
    vecs: &'static [(usize, usize, usize)], // off, buf, count
    commits: &'static [(usize, usize, usize, usize)],
}
const INSTANCES: &[Instance] = __INSTANCES__;

enum Op {
    Call { export: usize, inst: usize, self_addr: Option<usize>,
           out_addr: Option<usize>, args: &'static [&'static [u8]] },
    Commit(usize),
}
const OPS: &[Op] = __OPS__;
const EXPORT_NAMES: &[&str] = __EXPORT_NAMES__;

fn main() {
    let image_out = std::env::args().nth(1);
    let mut mem = vec![0u8; END];
    unsafe { MEM = mem.as_mut_ptr() };
    for (i, v) in LAYOUTS.iter().enumerate() {
        unsafe { wr64(at(DESC + i * 8), *v) };
    }
    for inst in INSTANCES {
        for (off, bytes) in inst.init {
            unsafe { std::ptr::copy_nonoverlapping(bytes.as_ptr(), at(inst.addr + off), bytes.len()) };
        }
        for (off, buf, count) in inst.vecs {
            unsafe {
                // std Vec header {cap, ptr, len}.
                wr64(at(inst.addr + off), *count as u64);
                wr64(at(inst.addr + off + 8), at(*buf) as u64);
                wr64(at(inst.addr + off + 16), *count as u64);
            }
        }
    }
    for op in OPS {
        match op {
            Op::Commit(idx) => {
                let inst = &INSTANCES[*idx];
                for (noff, po, size, soff) in inst.commits {
                    unsafe {
                        // Canonical Next: payload at +0,
                        // valid byte at +size (po == size).
                        if *at(inst.addr + noff + po) == 1 {
                            std::ptr::copy(at(inst.addr + noff), at(inst.addr + soff), *size);
                            *at(inst.addr + noff + po) = 0;
                        }
                    }
                }
            }
            Op::Call { export, inst, self_addr, out_addr, args } => {
                unsafe { std::ptr::write_bytes(at(OUT), 0xa5, OUT_SIZE) };
                let mut arg_ptrs = [std::ptr::null_mut::<u8>(); 4];
                for (i, bytes) in args.iter().enumerate() {
                    unsafe {
                        std::ptr::write_bytes(at(ARG_ADDRS[i]), 0, 0x400);
                        std::ptr::copy_nonoverlapping(bytes.as_ptr(), at(ARG_ADDRS[i]), bytes.len());
                    }
                    arg_ptrs[i] = at(ARG_ADDRS[i]);
                }
                let self_ptr = at(self_addr.unwrap_or(INSTANCES[*inst].addr));
                let out_ptr = at(out_addr.unwrap_or(OUT));
                let fault = call_export(*export, self_ptr, &arg_ptrs, out_ptr, at(DESC));
                let mut hex = String::new();
                for i in 0..OUT_LOG {
                    hex.push_str(&format!("{:02x}", mem[OUT + i]));
                }
                println!("{} fault={} out={}", EXPORT_NAMES[*export], fault, hex);
            }
        }
    }
    println!("caller_calls {} log_entries {}", unsafe { CALLER_N }, unsafe { LOG_N });
    for inst in INSTANCES {
        for (off, _, _) in inst.vecs {
            unsafe { std::ptr::write_bytes(at(inst.addr + off + 8), 0, 8) };
        }
    }
    let mut h: u64 = 0xcbf29ce484222325;
    for i in BASE..END {
        h ^= mem[i] as u64;
        h = h.wrapping_mul(0x100000001b3);
    }
    println!("memhash {h:x}");
    if let Some(p) = image_out {
        std::fs::write(p, &mem[BASE..END]).unwrap();
    }
}
