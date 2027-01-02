//! Descriptor trace tables (batch 10c): field sections
//! differentially check against the typed describe at
//! elaborate and sample in place of the typed closures,
//! with vec counts frozen at trace start (shrink
//! x-fills instead of changing the leaf count).

use ratchet::{
    cl_component, cl_impl, Next, Pending, RawCompDesc, RawTraceField, RawTraceLeaf,
    RawTraceRepeat, Sim,
};

#[cl_component]
pub struct Stage {
    #[state(default = 7)]
    pub val: u64,
    #[state(default = [0; 3])]
    pub arr: [u16; 3],
    
    pub vec: Vec<u8>,
    #[pending]
    pub req: Pending<u64>,
    #[next]
    pub val_next: Next<u64>,
}

impl Stage {
    pub fn construct() -> Self {
        Self::cl_new(vec![1, 2, 3])
    }
}

#[cl_impl]
impl Stage {
    #[commit]
    pub fn bump(&mut self) {
        self.val += 1;
        let _ = self.req.try_consume();
    }
}

const fn leaf(
    path: &'static str,
    width: u32,
    kind: u8,
    offset: u64,
    byte_len: u64,
    mode: u8,
) -> RawTraceLeaf {
    RawTraceLeaf {
        path,
        loc_file: "", loc_line: 0,
        width,
        kind,
        enum_names: &[],
        offset,
        byte_len,
        mode,
        conds: &[],
        tag_map: &[],
    }
}

static DESC: RawCompDesc = RawCompDesc {
    name: "Stage",
    loc_file: "", loc_line: 0,
    mangled: "Stage",
    synth: "none",
    instance_size: 0,
    fields: &[],
    actions: &[],
    methods: &[],
    caller_fields: &[],
    reset: &[],
    auto_commit: &[],
    clear: &[],
    reset_fn: None,
    auto_commit_fn: None,
    clear_fn: None,
    probes: &[],
    trace_fields: &[
        RawTraceField {
            name: "val",
            class: "state",
            repeat_kind: 0,
            base_offset: std::mem::offset_of!(Stage, val) as u64,
            aux_offset: 0,
            repeats: &[],
            leaves: &[leaf("val", 64, 0, 0, 8, 0)],
        },
        RawTraceField {
            name: "arr",
            class: "state",
            repeat_kind: 1,
            base_offset: std::mem::offset_of!(Stage, arr) as u64,
            aux_offset: 0,
            repeats: &[RawTraceRepeat { count: 3, stride: 2 }],
            leaves: &[leaf("arr[{0}]", 16, 0, 0, 2, 0)],
        },
        RawTraceField {
            name: "vec",
            class: "plain",
            repeat_kind: 2,
            base_offset: std::mem::offset_of!(Stage, vec) as u64,
            aux_offset: 0,
            repeats: &[RawTraceRepeat { count: u64::MAX, stride: 1 }],
            leaves: &[leaf("vec[{0}]", 8, 0, 0, 1, 0)],
        },
        RawTraceField {
            name: "req",
            class: "pending",
            repeat_kind: 0,
            base_offset: std::mem::offset_of!(Stage, req) as u64,
            aux_offset: 0,
            repeats: &[],
            leaves: &[
                leaf("req.valid", 1, 1, 8, 1, 3),
                leaf("req.consumed", 1, 1, 9, 1, 3),
                RawTraceLeaf {
                    path: "req.payload",
                    loc_file: "", loc_line: 0,
                    width: 64,
                    kind: 0,
                    enum_names: &[],
                    offset: 0,
                    byte_len: 8,
                    mode: 6,
                    conds: &[(8, 2, 1)],
                    tag_map: &[],
                },
            ],
        },
        RawTraceField {
            name: "val_next",
            class: "next",
            repeat_kind: 0,
            base_offset: std::mem::offset_of!(Stage, val_next) as u64,
            aux_offset: 0,
            repeats: &[],
            leaves: &[
                leaf("val_next.valid", 1, 1, 8, 1, 3),
                RawTraceLeaf {
                    path: "val_next.value",
                    loc_file: "", loc_line: 0,
                    width: 64,
                    kind: 0,
                    enum_names: &[],
                    offset: 0,
                    byte_len: 8,
                    mode: 6,
                    conds: &[(8, 2, 1)],
                    tag_map: &[],
                },
            ],
        },
    ],
    fault_panic: None,
};

#[test]
fn trace_tables_differential_and_frozen_vec() {
    let mut sim = Sim::new();
    let h = sim.add_named("s", Stage::construct());
    sim.__cl_register_raw(h.id(), h.__cl_raw_ptr() as u64, 0, &DESC);
    sim.elaborate().unwrap();
    assert_eq!(sim.__cl_raw_trace_count(), 5);
    let path = std::env::temp_dir().join("ratchet_raw_trace_test.fst");
    sim.trace_fst(&path).expect("trace starts");
    sim.tick_reset();
    h.borrow_mut().req.set(9);
    h.borrow_mut().val_next.set(5);
    sim.tick();
    // Shrink the vec below the frozen count: sampling
    // x-fills the tail instead of dropping leaves.
    h.borrow_mut().vec.truncate(1);
    sim.tick();
    // Grow past it: extra elements are ignored.
    h.borrow_mut().vec = vec![1, 2, 3, 4, 5];
    sim.tick();
    sim.trace_finish().expect("trace finishes");
    let _ = std::fs::remove_file(&path);
}

#[test]
fn trace_table_mismatch_is_elab_error() {
    static BAD: RawCompDesc = RawCompDesc {
        trace_fields: &[RawTraceField {
            name: "val",
            class: "state",
            repeat_kind: 0,
            base_offset: 0,
            aux_offset: 0,
            repeats: &[],
            leaves: &[leaf("val", 32, 0, 0, 4, 0)],
        }],
        ..DESC
    };
    let mut sim = Sim::new();
    let h = sim.add_named("s", Stage::construct());
    sim.__cl_register_raw(h.id(), h.__cl_raw_ptr() as u64, 0, &BAD);
    let err = sim.elaborate().unwrap_err();
    assert!(
        format!("{err:?}").contains("raw trace differential"),
        "unexpected error: {err:?}"
    );
}
