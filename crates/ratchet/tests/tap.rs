//! Monitor tap tests (ratchet-verify MVP §9, grill G4): typed
//! `(cycle, args, ret)` events on any bound interface, recording
//! only enqueues (non-disturbance), unsubscribe on drop, hard
//! errors for unbound/foreign/rebound callers.

use ratchet::{bind, cl_component, cl_impl, Caller, Next, Pending, Sim};

#[cl_component]
pub struct Stage {
    #[state(default = 0)]
    pub val: u64,
    #[pending]
    pub req: Pending<u64>,
    #[pending(vis = bypass)]
    pub out: Pending<u64>,
    #[next]
    pub val_next: Next<u64>,
    #[caller]
    pub send: Caller<u64, ()>,
}

impl Stage {
    pub fn construct() -> Self {
        Self::cl_new()
    }
}

#[cl_impl]
impl Stage {
    #[callee(vis = bypass)]
    pub fn recv_req(&mut self, msg: u64) {
        self.req.set(msg);
    }

    #[once]
    pub fn up_process(&mut self) {
        if self.req.valid() && !self.out.valid() {
            let v = self.req.consume() + 1;
            self.out.set(v);
            self.val_next.set(v);
        }
    }

    #[once]
    pub fn up_send(&mut self) {
        if self.out.valid() && self.send.try_call(self.out.peek()).is_some() {
            self.out.consume();
        }
    }
}

#[cl_component]
pub struct Sink {
    #[pending]
    pub req: Pending<u64>,
    #[state(default = 0)]
    pub count: u64,
    #[state(default = [0; 16])]
    pub log: [u64; 16],
}

impl Sink {
    pub fn construct() -> Self {
        Self::cl_new()
    }
    pub fn received(&self) -> Vec<u64> {
        self.log[..self.count as usize].to_vec()
    }
}

#[cl_impl]
impl Sink {
    #[callee]
    pub fn recv(&mut self, msg: u64) {
        self.req.set(msg);
    }

    #[commit]
    pub fn up_log(&mut self) {
        if self.req.valid() {
            let v = self.req.consume();
            self.log[self.count as usize] = v;
            self.count += 1;
        }
    }
}

/// Stage -> Sink hierarchy; returns (sim, stage, sink, prod caller).
fn build() -> (
    Sim,
    ratchet::CompHandle<Stage>,
    ratchet::CompHandle<Sink>,
    Caller<u64, ()>,
) {
    let mut sim = Sim::new();
    let stage = sim.add_named("stage", Stage::construct());
    let sink = sim.add_named("sink", Sink::construct());
    bind(&mut stage.borrow_mut().send, &sink, Sink::recv_ref());
    let mut prod = Caller::unbound();
    bind(&mut prod, &stage, Stage::recv_req_ref());
    sim.declare_external(&prod);
    (sim, stage, sink, prod)
}

#[test]
fn tap_records_internal_and_external_calls_with_cycles() {
    let (mut sim, stage, sink, prod) = build();
    // Internal interface: stage.send -> sink.recv, reached by
    // cloning the caller field (as forwarding does).
    let send = stage.borrow().send.clone();
    let internal = sim.tap(&send, "stage.send");
    let external = sim.tap(&prod, "prod");
    sim.elaborate().expect("elaborate");

    for v in [10u64, 20, 30] {
        sim.tick_with(|| {
            assert!(prod.try_call(v).is_some());
        });
    }
    sim.tick();
    sim.tick();

    assert_eq!(sink.borrow().received(), vec![11, 21, 31]);

    let ext = external.drain();
    assert_eq!(
        ext.iter().map(|e| (e.cycle, e.args)).collect::<Vec<_>>(),
        vec![(0, 10), (1, 20), (2, 30)]
    );
    let int = internal.drain();
    assert_eq!(
        int.iter().map(|e| e.args).collect::<Vec<_>>(),
        vec![11, 21, 31],
        "internal tap sees every stage->sink transfer"
    );
    assert_eq!(internal.total(), 3);
    assert!(internal.is_empty());
}

#[test]
fn tap_is_non_disturbing() {
    let run = |tapped: bool| -> (Vec<u64>, u64, String) {
        let (mut sim, stage, sink, prod) = build();
        let _tap = if tapped {
            let send = stage.borrow().send.clone();
            Some(sim.tap(&send, "stage.send"))
        } else {
            None
        };
        sim.elaborate().expect("elaborate");
        let listing = sim.schedule_listing();
        for v in [1u64, 2, 3, 4, 5] {
            sim.tick_with(|| {
                let _ = prod.try_call(v);
            });
        }
        sim.tick();
        sim.tick();
        let received = sink.borrow().received();
        (received, sim.cycle(), listing)
    };
    assert_eq!(run(false), run(true));
}

#[test]
fn tap_coexists_with_fst_trace() {
    let (mut sim, stage, sink, prod) = build();
    let send = stage.borrow().send.clone();
    let tap = sim.tap(&send, "stage.send");
    sim.elaborate().expect("elaborate");
    let path = std::env::temp_dir().join("ratchet-tap-coexist.fst");
    sim.trace_fst(&path).expect("trace starts");
    for v in [7u64, 8] {
        sim.tick_with(|| {
            assert!(prod.try_call(v).is_some());
        });
    }
    sim.tick();
    sim.trace_finish().expect("trace finishes");
    // Tap still records after trace_finish restores call functions.
    sim.tick_with(|| {
        assert!(prod.try_call(9).is_some());
    });
    sim.tick();
    sim.tick();
    assert_eq!(sink.borrow().received(), vec![8, 9, 10]);
    assert_eq!(
        tap.drain().iter().map(|e| e.args).collect::<Vec<_>>(),
        vec![8, 9, 10]
    );
    let _ = std::fs::remove_file(&path);
}

#[test]
fn dropping_receiver_unsubscribes() {
    let (mut sim, stage, _sink, prod) = build();
    let send = stage.borrow().send.clone();
    let tap = sim.tap(&send, "stage.send");
    sim.elaborate().expect("elaborate");
    sim.tick_with(|| {
        assert!(prod.try_call(1).is_some());
    });
    sim.tick();
    assert_eq!(tap.total(), 1);
    drop(tap);
    // Rebinding is legal again once unsubscribed; and no recording
    // machinery remains on the caller.
    assert!(send.inner.borrow().taps.is_empty());
}

#[test]
#[should_panic(expected = "rebinding a tapped caller")]
fn rebind_tapped_caller_is_hard_error() {
    let (mut sim, stage, sink, _prod) = build();
    let send = stage.borrow().send.clone();
    let _tap = sim.tap(&send, "stage.send");
    let mut send2 = send.clone();
    bind(&mut send2, &sink, Sink::recv_ref());
}

#[test]
#[should_panic(expected = "Sim::tap on an unbound Caller")]
fn tap_unbound_caller_is_hard_error() {
    let mut sim = Sim::new();
    let caller: Caller<u64, ()> = Caller::unbound();
    let _ = sim.tap(&caller, "nope");
}

#[test]
fn tap_records_under_parallel_execution() {
    // Main's parallel execution (TODO 3) runs batch actions on
    // pool workers; a tapped internal caller records from the
    // worker thread. Touch sets are disjoint per caller cell, so
    // events must match the serial run exactly.
    let run = |parallel: bool| -> (Vec<Vec<u64>>, Vec<Vec<u64>>) {
        let mut sim = Sim::new();
        let mut prods = Vec::new();
        let mut taps = Vec::new();
        let mut sinks = Vec::new();
        for i in 0..4 {
            let stage = sim.add_named(&format!("stage{i}"), Stage::construct());
            let sink = sim.add_named(&format!("sink{i}"), Sink::construct());
            bind(&mut stage.borrow_mut().send, &sink, Sink::recv_ref());
            let send = stage.borrow().send.clone();
            taps.push(sim.tap(&send, &format!("stage{i}.send")));
            let mut prod = Caller::unbound();
            bind(&mut prod, &stage, Stage::recv_req_ref());
            sim.declare_external(&prod);
            prods.push(prod);
            sinks.push(sink);
        }
        sim.elaborate().expect("elaborate");
        if parallel {
            sim.set_parallel_threads(4);
        }
        for v in 0..8u64 {
            let prods = prods.clone();
            sim.tick_with(move || {
                for (i, prod) in prods.iter().enumerate() {
                    let _ = prod.try_call(v * 10 + i as u64);
                }
            });
        }
        sim.tick();
        sim.tick();
        (
            sinks.iter().map(|s| s.borrow().received()).collect(),
            taps.iter()
                .map(|t| t.drain().iter().map(|e| e.args).collect())
                .collect(),
        )
    };
    assert_eq!(run(true), run(false), "parallel tap == serial tap");
}
