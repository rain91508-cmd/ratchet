// M1 test helpers: small components that bind the pipeline stages'
// caller interfaces so the generated stub can be exercised without the
// generic queues (M2).

#[cl_component]
pub struct SinkFetchCL {
    #[pending]
    pub got: Pending<FetchPkt>,
    #[state(default = 0)]
    pub count: u64,
}

impl SinkFetchCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl SinkFetchCL {
    #[callee]
    pub fn recv(&mut self, pkt: FetchPkt) {
        self.got.set(pkt);
    }

    #[commit]
    pub fn up(&mut self) {
        if self.got.valid() {
            self.got.consume();
            self.count += 1;
        }
    }
}

#[cl_component]
pub struct SinkDecCL {
    #[pending]
    pub got: Pending<DecPkt>,
    #[state(default = 0)]
    pub count: u64,
}

impl SinkDecCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl SinkDecCL {
    #[callee]
    pub fn recv(&mut self, pkt: DecPkt) {
        self.got.set(pkt);
    }

    #[commit]
    pub fn up(&mut self) {
        if self.got.valid() {
            self.got.consume();
            self.count += 1;
        }
    }
}

#[cl_component]
pub struct SourceFetchCL {
    #[state(default = 0)]
    pub pc: u32,
}

impl SourceFetchCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl SourceFetchCL {
    #[callee]
    pub fn deq(&mut self) -> FetchPkt {
        let instr = Instr {
            op: Op::Addi,
            rd: 1,
            rs1: 0,
            rs2: 0,
            imm: 6,
            target: 0,
        };
        let pkt = FetchPkt {
            pc: self.pc,
            instr,
            fresh: true,
        };
        pkt
    }
}

#[cl_component]
pub struct SourceDecCL {
    #[state(default = 0)]
    pub pc: u32,
}

impl SourceDecCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl SourceDecCL {
    #[callee]
    pub fn deq(&mut self) -> DecPkt {
        let instr = Instr {
            op: Op::Add,
            rd: 3,
            rs1: 1,
            rs2: 2,
            imm: 0,
            target: 0,
        };
        let pkt = DecPkt {
            pc: self.pc,
            instr,
            fresh: true,
            latency: 1,
        };
        pkt
    }
}

#[cl_component]
pub struct LimitedSinkFetchCL {
    #[pending]
    pub got: Pending<FetchPkt>,
    #[state(default = 0)]
    pub count: u64,
}

impl LimitedSinkFetchCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl LimitedSinkFetchCL {
    #[callee(rdy = self.count < 1)]
    pub fn recv(&mut self, pkt: FetchPkt) {
        self.got.set(pkt);
    }

    #[commit]
    pub fn up(&mut self) {
        if self.got.valid() {
            self.got.consume();
            self.count += 1;
        }
    }
}

#[cl_component]
pub struct SourceDivCL {
    #[state(default = 0)]
    pub pc: u32,
}

impl SourceDivCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl SourceDivCL {
    #[callee]
    pub fn deq(&mut self) -> FetchPkt {
        let instr = Instr {
            op: Op::Div,
            rd: 4,
            rs1: 3,
            rs2: 2,
            imm: 0,
            target: 0,
        };
        let pkt = FetchPkt {
            pc: self.pc,
            instr,
            fresh: true,
        };
        pkt
    }
}

#[cl_component]
pub struct LimitedSinkDecCL {
    #[pending]
    pub got: Pending<DecPkt>,
    #[state(default = 0)]
    pub count: u64,
}

impl LimitedSinkDecCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl LimitedSinkDecCL {
    #[callee(rdy = self.count < 1)]
    pub fn recv(&mut self, pkt: DecPkt) {
        self.got.set(pkt);
    }

    #[commit]
    pub fn up(&mut self) {
        if self.got.valid() {
            self.got.consume();
            self.count += 1;
        }
    }
}

#[cl_component]
pub struct SourceDivDecCL {
    #[state(default = 0)]
    pub pc: u32,
}

impl SourceDivDecCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl SourceDivDecCL {
    #[callee]
    pub fn deq(&mut self) -> DecPkt {
        let instr = Instr {
            op: Op::Div,
            rd: 4,
            rs1: 1,
            rs2: 2,
            imm: 0,
            target: 0,
        };
        let pkt = DecPkt {
            pc: self.pc,
            instr,
            fresh: true,
            latency: 6,
        };
        pkt
    }
}

#[cl_component]
pub struct RedirectSinkCL {
    #[pending]
    pub got: Pending<u32>,
    #[state(default = 0)]
    pub last: u32,
    #[state(default = 0)]
    pub count: u64,
}

impl RedirectSinkCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl RedirectSinkCL {
    #[callee]
    pub fn recv(&mut self, target: u32) {
        self.got.set(target);
    }

    #[commit]
    pub fn up(&mut self) {
        if self.got.valid() {
            self.last = self.got.consume();
            self.count += 1;
        }
    }
}

#[cl_component]
pub struct SourceBranchDecCL {
    #[state(default = 0)]
    pub pc: u32,
    #[state(default = 0)]
    pub sent: u64,
}

impl SourceBranchDecCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl SourceBranchDecCL {
    #[callee]
    pub fn deq(&mut self) -> DecPkt {
        let instr = Instr {
            op: Op::Beq,
            rd: 0,
            rs1: 1,
            rs2: 2,
            imm: 0,
            target: 12,
        };
        let fresh = self.sent == 0;
        let pkt = DecPkt {
            pc: self.pc,
            instr,
            fresh,
            latency: 1,
        };
        pkt
    }
}

#[cl_component]
pub struct PoisonGhostCL {
    #[state(uninit)]
    pub cell: Poison<u32>,
    #[pending]
    pub req: Pending<u32>,
    #[ghost(default = 0)]
    pub hist: i64,
    #[state(default = 0)]
    pub reads: u64,
}

impl PoisonGhostCL {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl PoisonGhostCL {
    #[callee]
    pub fn put(&mut self, v: u32) {
        self.req.set(v);
    }

    #[callee]
    pub fn get(&self) -> u32 {
        self.cell.get()
    }

    #[commit]
    pub fn up(&mut self) {
        if self.req.valid() {
            let v = self.req.consume();
            self.cell.set(v);
            ghost!(self.hist += 1);
        }
        if self.cell.is_init() {
            self.reads += 1;
        }
    }
}
