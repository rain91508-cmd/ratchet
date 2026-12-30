//! Pure-UFCS fixture: associated calls through a
//! `#[cl_pure]` module re-export (`pure::Wire::step(w, ..)`,
//! `pure::Packer::<2>::put_step(p, ..)`,
//! `pure::Op::opcode(op)`) must resolve to the plain /
//! generic-struct plain methods with the receiver as the
//! first explicit argument — the Nova CHI flit/wire shape
//! (pl2_flit.rs), where every encode/decode and wire step
//! is spelled this way. The plain-method and plaincall
//! objects must exist (compiled, not rustc fallback
//! bodies, which would also pass the test).
use ratchet::{cl_component, cl_impl, ClTrace, Pending};

/// Purity seam: type re-exports only, as in Nova.
#[ratchet::cl_pure]
pub mod pure {
    pub use super::{Flit, Op, Packer, Unpacker, Wire};
}

#[derive(Clone, Copy)]
pub struct Packer<const N: usize> {
    pub words: [u64; N],
    pub pos: u32,
}

#[ratchet::cl_pure]
impl<const N: usize> Packer<N> {
    pub fn new() -> Self {
        Packer { words: [0; N], pos: 0 }
    }
    pub fn put_step(self, value: u64, bits: u32) -> Result<Self, u8> {
        let mut p = self;
        if bits < 64 && value.wrapping_shr(bits) != 0 {
            return Err(1);
        }
        let word = p.pos.wrapping_div(64) as usize;
        let shift = p.pos.wrapping_rem(64);
        if word >= N {
            return Err(2);
        }
        p.words[word] |= value.wrapping_shl(shift);
        if shift.wrapping_add(bits) > 64 {
            if word.wrapping_add(1) >= N {
                return Err(2);
            }
            p.words[word.wrapping_add(1)] |= value.wrapping_shr(64u32.wrapping_sub(shift));
        }
        p.pos = p.pos.wrapping_add(bits);
        Ok(p)
    }
    pub fn put_bool_step(self, value: bool) -> Result<Self, u8> {
        pure::Packer::<N>::put_step(self, value as u64, 1)
    }
}

#[derive(Clone, Copy)]
pub struct Unpacker<const N: usize> {
    pub words: [u64; N],
    pub pos: u32,
}

#[ratchet::cl_pure]
impl<const N: usize> Unpacker<N> {
    pub fn new(words: [u64; N]) -> Self {
        Unpacker { words, pos: 0 }
    }
    pub fn get_step(self, bits: u32) -> (Self, u64) {
        let mut u = self;
        let word = u.pos.wrapping_div(64) as usize;
        let shift = u.pos.wrapping_rem(64);
        let mut value = if word < N { u.words[word].wrapping_shr(shift) } else { 0 };
        if shift.wrapping_add(bits) > 64 && word.wrapping_add(1) < N {
            value |= u.words[word.wrapping_add(1)].wrapping_shl(64u32.wrapping_sub(shift));
        }
        u.pos = u.pos.wrapping_add(bits);
        let value = if bits >= 64 {
            value
        } else {
            value & 1u64.wrapping_shl(bits).wrapping_sub(1)
        };
        (u, value)
    }
    pub fn get_bool_step(self) -> (Self, bool) {
        let (u, v) = pure::Unpacker::<N>::get_step(self, 1);
        (u, v != 0)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, ClTrace)]
pub enum Op {
    Read,
    Write,
}

#[ratchet::cl_pure]
impl Op {
    pub fn opcode(self) -> u8 {
        match self {
            Op::Read => 0x02,
            Op::Write => 0x05,
        }
    }
    pub fn from_opcode(code: u8) -> Option<Self> {
        match code {
            0x02 => Some(Op::Read),
            0x05 => Some(Op::Write),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, ClTrace)]
pub struct Flit {
    pub op: Op,
    pub addr: u64,
    pub flag: bool,
}

#[ratchet::cl_pure]
impl Flit {
    pub fn encode(self) -> Result<[u64; 2], u8> {
        let p = pure::Packer::<2>::new();
        let p = pure::Packer::<2>::put_step(p, pure::Op::opcode(self.op) as u64, 7)?;
        let p = pure::Packer::<2>::put_step(p, self.addr, 48)?;
        let p = pure::Packer::<2>::put_bool_step(p, self.flag)?;
        Ok(p.words)
    }
    pub fn decode(words: [u64; 2]) -> Result<Self, u8> {
        let u = pure::Unpacker::<2>::new(words);
        let (u, opcode) = pure::Unpacker::<2>::get_step(u, 7);
        let op = match pure::Op::from_opcode(opcode as u8) {
            Some(op) => op,
            None => return Err(3),
        };
        let (u, addr) = pure::Unpacker::<2>::get_step(u, 48);
        let (_u, flag) = pure::Unpacker::<2>::get_bool_step(u);
        Ok(Flit { op, addr, flag })
    }
}

#[derive(Clone, Copy, ClTrace)]
pub struct Wire {
    pub node: u16,
    pub live: u32,
}

#[ratchet::cl_pure]
impl Wire {
    pub const DEFAULT: Self = Wire { node: 0, live: 0 };
    pub fn configure_step(self, node: u16) -> (Self, Result<(), u8>) {
        (Wire { node, live: self.live }, Ok(()))
    }
    pub fn issue_step(self, op: Op) -> Self {
        let mut w = self;
        if pure::Op::opcode(op) == 0x05 {
            w.live = w.live.wrapping_add(1);
        }
        w
    }
    pub fn live_count(self) -> u32 {
        self.live
    }
}

pub struct Builder;

impl Builder {
    pub fn build(addr: u64) -> u64 {
        let flit = Flit { op: Op::Write, addr, flag: true };
        let words = match pure::Flit::encode(flit) {
            Ok(w) => w,
            Err(_) => return 0xdead,
        };
        let back = match pure::Flit::decode(words) {
            Ok(f) => f,
            Err(_) => return 0xbeef,
        };
        let wire = Wire { node: 0, live: 0 };
        let (wire, _r) = pure::Wire::configure_step(wire, 7);
        let wire = pure::Wire::issue_step(wire, back.op);
        back.addr
            .wrapping_add((wire.node as u64) << 56)
            .wrapping_add((pure::Wire::live_count(wire) as u64) << 48)
            .wrapping_add(if back.flag { 1 } else { 0 })
    }
}

/// 512 KB const state (Nova ChiHomeMemCL HOME_STATE_EMPTY
/// shape): struct literal + array-repeat field must
/// construct into the destination slot, not two
/// whole-value temps that overflow the frame ceiling.
#[derive(Clone, Copy)]
pub struct BigState {
    pub mem: [[u64; 8]; 8192],
    pub next: u16,
}
pub const BIG_STATE_EMPTY: BigState = BigState {
    mem: [[0; 8]; 8192],
    next: 0x40,
};

#[cl_component]
pub struct ProbeCL {
    #[state(default = 0)]
    pub total: u64,
    #[state(default = Wire::DEFAULT)]
    pub wire: Wire,
    #[pending(vis = bypass)]
    pending_config: Pending<(u16, u16, u8)>,
    #[state(default = BIG_STATE_EMPTY)]
    pub big: BigState,
}

impl ProbeCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl ProbeCL {
    #[callee(rdy = !self.pending_config.valid())]
    pub fn config_in(&mut self, cfg: (u16, u16, u8)) {
        self.pending_config.set(cfg);
    }

    #[once]
    pub fn up(&mut self) {
        // CL action body calling through the pure re-export.
        if self.pending_config.valid() {
            let (node, _home, _cap) = self.pending_config.peek();
            let (w, r) = pure::Wire::configure_step(self.wire, node);
            self.wire = w;
            match r {
                Ok(()) => self.total = self.total.wrapping_add(10),
                Err(_) => {}
            }
        } else {
            let (w, _r) = pure::Wire::configure_step(self.wire, 3);
            self.wire = w;
        }
        self.wire = pure::Wire::issue_step(self.wire, Op::Write);
        self.total = self
            .total
            .wrapping_add(pure::Wire::live_count(self.wire) as u64);
    }
}
