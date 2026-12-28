// Synthetic arithmetic probe (not stdlib): exercises CLIF
// ops the stdlib cases do not reach — i128/u128 arithmetic
// (Iconcat/Isplit), signed div/rem, overflow checks, select,
// rotates, arithmetic shift, bnot, ctz/clz, and f64 div/sqrt.
// Driven by run.py case "arith" like the stdlib models.
use ratchet::{cl_component, cl_impl, Pending};

#[cl_component]
pub struct ArithProbeCL {
    #[state(default = 0)]
    pub acc: i128,
    #[state(default = 0)]
    pub uacc: u128,
    #[state(default = 0)]
    pub x: i64,
    #[state(default = 0)]
    pub y: u64,
    #[state(default = 0.0)]
    pub f: f64,
    #[pending(vis = bypass)]
    pub req: Pending<(i64, u64)>,
}

impl ArithProbeCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl ArithProbeCL {
    #[callee(vis = bypass)]
    pub fn issue(&mut self, a: i64, b: u64) {
        self.req.set((a, b));
    }

    #[callee]
    pub fn acc_out(&self) -> i128 {
        self.acc
    }

    #[callee]
    pub fn uacc_out(&self) -> u128 {
        self.uacc
    }

    #[callee]
    pub fn f_out(&self) -> f64 {
        self.f
    }

    #[commit]
    pub fn up(&mut self) {
        if self.req.valid() {
            let (a, b) = self.req.consume();
            let sh = (b % 61) as u32;
            // i128: mul/add/sub, shifts, compare-select
            let wide = (a as i128) * ((b as i64) as i128) + self.acc;
            self.acc = if wide > 0 {
                (wide << (sh % 13)) - (a as i128)
            } else {
                (wide >> (sh % 17)) + ((b as i128) ^ 0x5a5a)
            };
            // Large i128 shift amounts incl. 0/64/127 edges.
            self.acc ^= (wide >> ((b % 128) as u32))
                ^ ((self.uacc as i128) << (((b >> 8) % 128) as u32))
                ^ (((wide as u128) >> (((b >> 16) % 128) as u32)) as i128);
            // u128: mul, div/rem by small, rotate via u64 pair
            let uw = (b as u128) * ((a as u64) as u128) + self.uacc;
            self.uacc = (uw / 97) + (uw % 1000003) + ((uw << 3) >> 5);
            // signed div/rem + overflow-checked ops (guarded
            // denominators; wrapping forms for the extremes)
            let d = if a % 7 == 0 { 3 } else { a % 7 };
            self.x = (a / d) + (a % d) + a.wrapping_mul(b as i64)
                + a.wrapping_add(b as i64) - a.wrapping_sub(17)
                + (!a) + ((a >> (sh % 63)) )
                + (a.rotate_left(sh % 63)) + (a.rotate_right(sh % 59))
                + (a.trailing_zeros() as i64) + (a.leading_zeros() as i64)
                + (b.count_ones() as i64);
            self.y = b.wrapping_mul(a as u64) ^ b.rotate_left(sh % 63)
                ^ (b >> (sh % 63)) ^ (!b);
            // f64: div + sqrt (abs keeps sqrt in-domain)
            let fa = (a % 1000) as f64 / 7.0;
            let fb = ((b % 977) as f64) + 1.0;
            self.f = (fa / fb) + (fa * fa).sqrt() - self.f / 3.0;
        }
    }
}
