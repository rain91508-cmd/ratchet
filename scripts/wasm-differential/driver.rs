// Native twin of harness.mjs: same image, shims, sequence,
// linked against the native model_*.o objects.
use std::collections::VecDeque;
use std::sync::Mutex;

const BASE: usize = 0x10000;
const DESC: usize = BASE;
const FETCH: usize = 0x12000;
const DECODE: usize = 0x13000;
const EXEC: usize = 0x14000;
const SINK: usize = 0x15000;
const ARG: usize = 0x16000;
const OUT: usize = 0x16100;
const LOG: usize = 0x17000;

static mut MEM: *mut u8 = std::ptr::null_mut();
fn base() -> *mut u8 { unsafe { MEM } }
fn at(off: usize) -> *mut u8 { unsafe { MEM.add(off) } }
fn rel(p: *const u8) -> usize { p as usize - base() as usize }

struct State {
    fd_q: VecDeque<Vec<u8>>,
    de_q: VecDeque<(Vec<u8>, i64)>,
    cycle: i64,
    log_n: usize,
    faults: Vec<i32>,
}
static STATE: Mutex<Option<State>> = Mutex::new(None);
fn with<R>(f: impl FnOnce(&mut State) -> R) -> R {
    let mut g = STATE.lock().unwrap();
    f(g.as_mut().unwrap())
}

extern "C" {
    fn __cl_ExecuteCL_up_exec(s: *mut u8, out: *mut u8, desc: *const u8) -> i32;
    fn __cl_FetchCL_up_fetch(s: *mut u8, out: *mut u8, desc: *const u8) -> i32;
    fn __cl_DecodeCL_up_decode(s: *mut u8, out: *mut u8, desc: *const u8) -> i32;
    fn __cl_RetireSinkCL_up_log(s: *mut u8, out: *mut u8, desc: *const u8) -> i32;
    fn __cl_RetireSinkCL_recv(s: *mut u8, arg: *const u8, out: *mut u8, desc: *const u8) -> i32;
    fn __cl_FetchCL_redirect(s: *mut u8, arg: *const u8, out: *mut u8, desc: *const u8) -> i32;
    fn __cl_RetireSinkCL_retired_count(s: *mut u8, out: *mut u8, desc: *const u8) -> i32;
}

fn log_call(id: u32, result: i32, arg: *const u8, arg_size: usize) {
    with(|st| {
        let o = LOG + st.log_n * 40;
        st.log_n += 1;
        unsafe {
            (at(o) as *mut u32).write_unaligned(id);
            (at(o + 4) as *mut i32).write_unaligned(result);
            std::ptr::write_bytes(at(o + 8), 0, 32);
            if arg_size > 0 {
                std::ptr::copy_nonoverlapping(arg, at(o + 8), arg_size.min(32));
            }
        }
    });
}

fn caller_try_call(ptr: *const u8, arg: *const u8, out: *mut u8) -> i32 {
    if unsafe { *ptr } == 0 { return -1; }
    let (id, arg_size, result) = match rel(ptr) {
        x if x == FETCH + 304 => {
            let r = with(|st| {
                if st.fd_q.len() < 2 {
                    st.fd_q.push_back(unsafe { std::slice::from_raw_parts(arg, 24) }.to_vec());
                    1
                } else { 0 }
            });
            (1, 24, r)
        }
        x if x == DECODE + 88 => {
            let r = with(|st| match st.fd_q.pop_front() {
                Some(b) => { unsafe { std::ptr::copy_nonoverlapping(b.as_ptr(), out, 24) }; 1 }
                None => 0,
            });
            (2, 0, r)
        }
        x if x == DECODE + 96 => {
            let r = with(|st| {
                if st.de_q.len() < 2 {
                    let ready = st.cycle + 1;
                    st.de_q.push_back((unsafe { std::slice::from_raw_parts(arg, 32) }.to_vec(), ready));
                    1
                } else { 0 }
            });
            (3, 32, r)
        }
        x if x == EXEC + 168 => {
            let r = with(|st| {
                if st.de_q.front().map(|(_, ready)| *ready <= st.cycle).unwrap_or(false) {
                    let (b, _) = st.de_q.pop_front().unwrap();
                    unsafe { std::ptr::copy_nonoverlapping(b.as_ptr(), out, 32) };
                    1
                } else { 0 }
            });
            (4, 0, r)
        }
        x if x == EXEC + 176 => {
            let f = unsafe { __cl_RetireSinkCL_recv(at(SINK), arg, at(OUT), at(DESC)) };
            with(|st| st.faults.push(f));
            (5, 16, if f == 0 { 1 } else { 0 })
        }
        x if x == EXEC + 184 => {
            let f = unsafe { __cl_FetchCL_redirect(at(FETCH), arg, at(OUT), at(DESC)) };
            with(|st| st.faults.push(f));
            (6, 4, if f == 0 { 1 } else { 0 })
        }
        x => panic!("unknown caller ptr {x:x}"),
    };
    log_call(id, result, arg, arg_size);
    result
}

macro_rules! caller_shim {
    ($name:ident) => {
        #[no_mangle]
        pub extern "C" fn $name(ptr: *const u8, arg: *const u8, out: *mut u8) -> i32 {
            caller_try_call(ptr, arg, out)
        }
    };
}
caller_shim!(__cl_caller_c_s_DecPkt_unit_try_call);
caller_shim!(__cl_caller_c_s_FetchPkt_unit_try_call);
caller_shim!(__cl_caller_c_s_RetirePkt_unit_try_call);
caller_shim!(__cl_caller_c_u32_unit_try_call);
caller_shim!(__cl_caller_c_unit_s_DecPkt_try_call);
caller_shim!(__cl_caller_c_unit_s_FetchPkt_try_call);

#[no_mangle]
pub extern "C" fn __cl_copy(dst: *mut u8, src: *const u8, len: usize) {
    unsafe { std::ptr::copy(src, dst, len) }
}

macro_rules! pending_shims {
    ($set:ident, $valid:ident, $consume:ident, $peek:ident, $size:expr) => {
        #[no_mangle]
        pub extern "C" fn $set(ptr: *mut u8, arg: *const u8) -> i32 {
            unsafe {
                if *ptr == 1 { return 1; }
                std::ptr::copy_nonoverlapping(arg, ptr.add(8), $size);
                *ptr = 1;
                0
            }
        }
        #[no_mangle]
        pub extern "C" fn $valid(ptr: *const u8) -> i32 {
            if unsafe { *ptr } == 1 { 1 } else { 0 }
        }
        #[no_mangle]
        pub extern "C" fn $consume(ptr: *mut u8, out: *mut u8) -> i32 {
            unsafe {
                match *ptr {
                    0 => 2,
                    2 => 3,
                    _ => {
                        std::ptr::copy_nonoverlapping(ptr.add(8), out, $size);
                        *ptr = 2;
                        0
                    }
                }
            }
        }
        #[no_mangle]
        pub extern "C" fn $peek(ptr: *const u8, out: *mut u8) -> i32 {
            unsafe {
                if *ptr != 1 { return 7; }
                std::ptr::copy_nonoverlapping(ptr.add(8), out, $size);
                0
            }
        }
    };
}
pending_shims!(__cl_pending_p_s_DecPkt_set, __cl_pending_p_s_DecPkt_valid, __cl_pending_p_s_DecPkt_consume, __cl_pending_p_s_DecPkt_peek, 32);
pending_shims!(__cl_pending_p_s_FetchPkt_set, __cl_pending_p_s_FetchPkt_valid, __cl_pending_p_s_FetchPkt_consume, __cl_pending_p_s_FetchPkt_peek, 24);
pending_shims!(__cl_pending_p_s_RetirePkt_set, __cl_pending_p_s_RetirePkt_valid, __cl_pending_p_s_RetirePkt_consume, __cl_pending_p_s_RetirePkt_peek, 16);
pending_shims!(__cl_pending_p_u32_set, __cl_pending_p_u32_valid, __cl_pending_p_u32_consume, __cl_pending_p_u32_peek, 4);

macro_rules! next_shim {
    ($name:ident, $size:expr, $po:expr) => {
        #[no_mangle]
        pub extern "C" fn $name(ptr: *mut u8, arg: *const u8) -> i32 {
            unsafe {
                std::ptr::copy_nonoverlapping(arg, ptr.add($po), $size);
                *ptr = 1;
                0
            }
        }
    };
}
next_shim!(__cl_next_n_a_i64_8_set, 64, 8);
next_shim!(__cl_next_n_bool_set, 1, 1);
next_shim!(__cl_next_n_u32_set, 4, 8);
next_shim!(__cl_next_n_u64_set, 8, 8);

#[no_mangle]
pub extern "C" fn __cl_poison_z_u32_set(ptr: *mut u8, arg: *const u8) -> i32 {
    unsafe { std::ptr::copy_nonoverlapping(arg, ptr.add(8), 4); *ptr = 1; 0 }
}
#[no_mangle]
pub extern "C" fn __cl_poison_z_u32_get(ptr: *const u8, out: *mut u8) -> i32 {
    unsafe {
        if *ptr == 0 { return 6; }
        std::ptr::copy_nonoverlapping(ptr.add(8), out, 4);
        0
    }
}
#[no_mangle]
pub extern "C" fn __cl_poison_z_u32_is_init(ptr: *const u8) -> i32 {
    if unsafe { *ptr } != 0 { 1 } else { 0 }
}

macro_rules! opt_shims {
    ($some:ident, $none:ident, $is:ident, $payload:ident, $size:expr) => {
        #[no_mangle]
        pub extern "C" fn $some(arg: *const u8, out: *mut u8) {
            unsafe {
                std::ptr::copy_nonoverlapping(arg, out, $size);
                *out.add($size - 1) = 1;
            }
        }
        #[no_mangle]
        pub extern "C" fn $none(out: *mut u8) {
            unsafe { *out.add($size - 1) = 0; }
        }
        #[no_mangle]
        pub extern "C" fn $is(ptr: *const u8) -> i32 {
            if unsafe { *ptr.add($size - 1) } != 0 { 1 } else { 0 }
        }
        #[no_mangle]
        pub extern "C" fn $payload(ptr: *const u8, out: *mut u8) {
            unsafe { std::ptr::copy_nonoverlapping(ptr, out, $size); }
        }
    };
}
opt_shims!(__cl_opt_some_o_s_DecPkt, __cl_opt_none_o_s_DecPkt, __cl_opt_is_some_o_s_DecPkt, __cl_opt_payload_o_s_DecPkt, 32);
opt_shims!(__cl_opt_some_o_s_FetchPkt, __cl_opt_none_o_s_FetchPkt, __cl_opt_is_some_o_s_FetchPkt, __cl_opt_payload_o_s_FetchPkt, 24);
opt_shims!(__cl_opt_some_o_unit, __cl_opt_none_o_unit, __cl_opt_is_some_o_unit, __cl_opt_payload_o_unit, 1);

#[no_mangle]
pub extern "C" fn __cl_enum_e_Op_tag(ptr: *const u8) -> usize {
    unsafe { *ptr as usize }
}
#[no_mangle]
pub extern "C" fn __cl_enum_e_Op_from_tag(tag: usize, out: *mut u8) -> i32 {
    if tag > 6 { return 1; }
    unsafe { *out = tag as u8; }
    0
}

macro_rules! cl_new_shim {
    ($name:ident, $size:expr) => {
        #[no_mangle]
        pub extern "C" fn $name(out: *mut u8) {
            unsafe { std::ptr::write_bytes(out, 0, $size); }
        }
    };
}
// Sizes from layouts (ty.s_<Comp>.size); FetchCL takes an
// extra imem arg in the real shim, ignored here.
cl_new_shim!(__cl_cl_new_DecodeCL, 120);
cl_new_shim!(__cl_cl_new_ExecuteCL, 296);
cl_new_shim!(__cl_cl_new_FetchCL, 368);
cl_new_shim!(__cl_cl_new_LimitedSinkDecCL, 48);
cl_new_shim!(__cl_cl_new_LimitedSinkFetchCL, 40);
cl_new_shim!(__cl_cl_new_PoisonGhostCL, 40);
cl_new_shim!(__cl_cl_new_RedirectSinkCL, 24);
cl_new_shim!(__cl_cl_new_RetireSinkCL, 808);
cl_new_shim!(__cl_cl_new_SinkDecCL, 48);
cl_new_shim!(__cl_cl_new_SinkFetchCL, 40);
cl_new_shim!(__cl_cl_new_SourceBranchDecCL, 24);
cl_new_shim!(__cl_cl_new_SourceDecCL, 8);
cl_new_shim!(__cl_cl_new_SourceDivCL, 8);
cl_new_shim!(__cl_cl_new_SourceDivDecCL, 8);
cl_new_shim!(__cl_cl_new_SourceFetchCL, 8);

fn main() {
    let layouts: Vec<u64> = std::fs::read_to_string(std::env::args().nth(1).unwrap())
        .unwrap()
        .trim_matches(|c| c == '[' || c == ']' || c == '\n')
        .split(',')
        .map(|s| s.trim().parse().unwrap())
        .collect();
    let mut mem = vec![0u8; 0x20000];
    unsafe { MEM = mem.as_mut_ptr() };
    *STATE.lock().unwrap() = Some(State {
        fd_q: VecDeque::new(),
        de_q: VecDeque::new(),
        cycle: 0,
        log_n: 0,
        faults: Vec::new(),
    });
    for (i, v) in layouts.iter().enumerate() {
        unsafe { (at(DESC + i * 8) as *mut u64).write_unaligned(*v) };
    }
    let prog: [(u8, u8, u8, u8, i64, u32); 16] = [
        (0,1,0,0,6,0),(0,2,0,0,3,0),(1,3,1,2,0,0),(3,4,3,2,0,0),(0,5,4,0,4,0),
        (1,6,5,5,0,0),(4,0,6,1,0,8),(0,7,6,0,1,0),(2,7,7,2,0,0),(5,0,7,0,0,12),
        (0,1,0,0,999,0),(0,2,0,0,999,0),(0,1,7,0,8,0),(1,2,1,4,0,0),(2,3,2,6,0,0),
        (6,0,3,0,0,0),
    ];
    for (i, (op, rd, rs1, rs2, imm, target)) in prog.iter().enumerate() {
        let o = FETCH + 48 + i * 16;
        unsafe {
            (at(o) as *mut i64).write_unaligned(*imm);
            (at(o + 8) as *mut u32).write_unaligned(*target);
            *at(o + 12) = *rd;
            *at(o + 13) = *rs1;
            *at(o + 14) = *rs2;
            *at(o + 15) = *op;
        }
    }
    for p in [FETCH + 304, DECODE + 88, DECODE + 96, EXEC + 168, EXEC + 176, EXEC + 184] {
        unsafe { *at(p) = 1 };
    }
    let next_map: [(usize, usize, usize, usize, usize); 12] = [
        (FETCH, 328, 8, 4, 352), (FETCH, 356, 1, 1, 360), (FETCH, 358, 1, 1, 361),
        (FETCH, 0, 8, 8, 312), (FETCH, 24, 8, 8, 320),
        (DECODE, 0, 8, 8, 104), (DECODE, 24, 8, 8, 112),
        (EXEC, 0, 8, 64, 192), (EXEC, 80, 8, 8, 256), (EXEC, 104, 8, 8, 264),
        (EXEC, 272, 8, 4, 284), (EXEC, 288, 1, 1, 290),
    ];
    for cycle in 0..40i64 {
        with(|st| st.cycle = cycle);
        let f1 = unsafe { __cl_ExecuteCL_up_exec(at(EXEC), at(OUT), at(DESC)) };
        let f2 = unsafe { __cl_FetchCL_up_fetch(at(FETCH), at(OUT), at(DESC)) };
        let f3 = unsafe { __cl_DecodeCL_up_decode(at(DECODE), at(OUT), at(DESC)) };
        let f4 = unsafe { __cl_RetireSinkCL_up_log(at(SINK), at(OUT), at(DESC)) };
        with(|st| st.faults.extend([f1, f2, f3, f4]));
        for (comp, noff, po, size, soff) in next_map {
            unsafe {
                if *at(comp + noff) != 0 {
                    std::ptr::copy(at(comp + noff + po), at(comp + soff), size);
                    *at(comp + noff) = 0;
                }
            }
        }
        if unsafe { *at(SINK + 800) } != 0 && cycle > 30 {
            break;
        }
    }
    let count = unsafe { (at(SINK + 768) as *const u64).read_unaligned() } as usize;
    let mut log = String::new();
    for i in 0..count {
        let pc = unsafe { (at(SINK + 512 + i * 4) as *const u32).read_unaligned() };
        let res = unsafe { (at(SINK + i * 8) as *const i64).read_unaligned() };
        if i > 0 { log.push(','); }
        log.push_str(&format!("[{pc},{res}]"));
    }
    let regs: Vec<String> = (0..8)
        .map(|i| unsafe { (at(EXEC + 192 + i * 8) as *const i64).read_unaligned() }.to_string())
        .collect();
    let faults = with(|st| st.faults.iter().map(|f| f.to_string()).collect::<Vec<_>>().join(","));
    println!("faults {faults}");
    println!("retired {count} [{log}]");
    println!("regs {}", regs.join(","));
    println!(
        "fetch pc/issued/stall/halted {} {} {} {}",
        unsafe { (at(FETCH + 352) as *const u32).read_unaligned() },
        unsafe { (at(FETCH + 320) as *const u64).read_unaligned() },
        unsafe { (at(FETCH + 312) as *const u64).read_unaligned() },
        unsafe { *at(FETCH + 360) }
    );
    println!(
        "decode fwd/stall {} {}",
        unsafe { (at(DECODE + 104) as *const u64).read_unaligned() },
        unsafe { (at(DECODE + 112) as *const u64).read_unaligned() }
    );
    println!(
        "exec dropped/completed {} {}",
        unsafe { (at(EXEC + 256) as *const u64).read_unaligned() },
        unsafe { (at(EXEC + 264) as *const u64).read_unaligned() }
    );
    // Fault-path cases: double redirect / double recv.
    let mut extra: Vec<i32> = Vec::new();
    let commit = |mem: &Vec<u8>| {
        let _ = mem;
        for (comp, noff, po, size, soff) in next_map {
            unsafe {
                if *at(comp + noff) != 0 {
                    std::ptr::copy(at(comp + noff + po), at(comp + soff), size);
                    *at(comp + noff) = 0;
                }
            }
        }
    };
    unsafe { (at(ARG) as *mut u32).write_unaligned(7) };
    extra.push(unsafe { __cl_FetchCL_redirect(at(FETCH), at(ARG), at(OUT), at(DESC)) });
    extra.push(unsafe { __cl_FetchCL_redirect(at(FETCH), at(ARG), at(OUT), at(DESC)) });
    extra.push(unsafe { __cl_FetchCL_up_fetch(at(FETCH), at(OUT), at(DESC)) });
    commit(&mem);
    unsafe { (at(ARG) as *mut u32).write_unaligned(9) };
    extra.push(unsafe { __cl_FetchCL_redirect(at(FETCH), at(ARG), at(OUT), at(DESC)) });
    extra.push(unsafe { __cl_FetchCL_up_fetch(at(FETCH), at(OUT), at(DESC)) });
    commit(&mem);
    unsafe {
        std::ptr::write_bytes(at(ARG), 0, 16);
        (at(ARG) as *mut i64).write_unaligned(42);
        (at(ARG + 8) as *mut u32).write_unaligned(99);
    }
    extra.push(unsafe { __cl_RetireSinkCL_recv(at(SINK), at(ARG), at(OUT), at(DESC)) });
    extra.push(unsafe { __cl_RetireSinkCL_recv(at(SINK), at(ARG), at(OUT), at(DESC)) });
    extra.push(unsafe { __cl_RetireSinkCL_up_log(at(SINK), at(OUT), at(DESC)) });
    extra.push(unsafe { __cl_RetireSinkCL_recv(at(SINK), at(ARG), at(OUT), at(DESC)) });
    extra.push(unsafe { __cl_RetireSinkCL_up_log(at(SINK), at(OUT), at(DESC)) });
    extra.push(unsafe { __cl_RetireSinkCL_retired_count(at(SINK), at(OUT), at(DESC)) });
    println!(
        "extra faults {} count_out {} fetch pc {}",
        extra.iter().map(|f| f.to_string()).collect::<Vec<_>>().join(","),
        unsafe { (at(OUT) as *const u64).read_unaligned() },
        unsafe { (at(FETCH + 352) as *const u32).read_unaligned() }
    );
    let mut h: u64 = 0xcbf29ce484222325;
    for i in BASE..0x20000 {
        h ^= mem[i] as u64;
        h = h.wrapping_mul(0x100000001b3);
    }
    println!("memhash {h:x}");
    if let Some(p) = std::env::args().nth(2) { std::fs::write(p, &mem[BASE..0x20000]).unwrap(); }
    let _ = ARG;
}
