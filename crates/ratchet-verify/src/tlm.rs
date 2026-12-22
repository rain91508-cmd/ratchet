//! TLM and sequences (MVP spec §5): analysis ports, TLM FIFOs,
//! sequencer/sequence/driver rendezvous. FIFO arbitration only;
//! priority/grab/lock and sequence libraries are P1.

use std::cell::RefCell;
use std::collections::VecDeque;
use std::future::Future;
use std::pin::Pin;
use std::rc::Rc;
use std::task::{Context, Poll};

use crate::executor::{note_progress, Ctx};
use crate::stimulus::Rng;

// ---------- analysis port ----------

pub trait Subscriber<T> {
    fn write(&mut self, item: &T);
}

/// Broadcast port: `write(&item)` calls every subscriber in
/// registration order, synchronously. A subscriber that needs to
/// block buffers into its own [`TlmFifo`] — analysis writes never
/// suspend the writer.
type SubscriberFn<T> = Rc<dyn Fn(&T)>;

pub struct AnalysisPort<T> {
    subs: Rc<RefCell<Vec<SubscriberFn<T>>>>,
}

impl<T> Clone for AnalysisPort<T> {
    fn clone(&self) -> Self {
        AnalysisPort {
            subs: self.subs.clone(),
        }
    }
}

impl<T> Default for AnalysisPort<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T> AnalysisPort<T> {
    pub fn new() -> Self {
        AnalysisPort {
            subs: Rc::new(RefCell::new(Vec::new())),
        }
    }

    pub fn subscribe(&self, f: impl Fn(&T) + 'static) {
        self.subs.borrow_mut().push(Rc::new(f));
    }

    pub fn subscribe_subscriber<S: Subscriber<T> + 'static>(&self, sub: Rc<RefCell<S>>) {
        self.subscribe(move |item| sub.borrow_mut().write(item));
    }

    pub fn write(&self, item: &T) {
        note_progress();
        let subs = self.subs.borrow().clone();
        for s in subs {
            s(item);
        }
    }

    pub fn subscriber_count(&self) -> usize {
        self.subs.borrow().len()
    }
}

// ---------- TLM FIFO ----------

struct FifoInner<T> {
    queue: VecDeque<T>,
    capacity: Option<usize>,
}

/// Bounded or unbounded FIFO with async put/get.
pub struct TlmFifo<T> {
    inner: Rc<RefCell<FifoInner<T>>>,
    name: String,
}

impl<T> Clone for TlmFifo<T> {
    fn clone(&self) -> Self {
        TlmFifo {
            inner: self.inner.clone(),
            name: self.name.clone(),
        }
    }
}

impl<T> TlmFifo<T> {
    pub fn new(name: &str) -> Self {
        TlmFifo {
            inner: Rc::new(RefCell::new(FifoInner {
                queue: VecDeque::new(),
                capacity: None,
            })),
            name: name.to_string(),
        }
    }

    pub fn bounded(name: &str, capacity: usize) -> Self {
        assert!(capacity > 0, "TlmFifo::bounded capacity 0");
        TlmFifo {
            inner: Rc::new(RefCell::new(FifoInner {
                queue: VecDeque::new(),
                capacity: Some(capacity),
            })),
            name: name.to_string(),
        }
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn len(&self) -> usize {
        self.inner.borrow().queue.len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn is_full(&self) -> bool {
        let inner = self.inner.borrow();
        inner
            .capacity
            .map(|c| inner.queue.len() >= c)
            .unwrap_or(false)
    }

    /// Non-blocking put; returns the item back if full.
    pub fn try_put(&self, item: T) -> Result<(), T> {
        let mut inner = self.inner.borrow_mut();
        if inner
            .capacity
            .map(|c| inner.queue.len() >= c)
            .unwrap_or(false)
        {
            Err(item)
        } else {
            inner.queue.push_back(item);
            note_progress();
            Ok(())
        }
    }

    pub fn try_get(&self) -> Option<T> {
        self.inner.borrow_mut().queue.pop_front()
    }

    pub fn peek(&self) -> Option<T>
    where
        T: Clone,
    {
        self.inner.borrow().queue.front().cloned()
    }

    pub fn put(&self, item: T) -> FifoPut<T> {
        FifoPut {
            fifo: self.clone(),
            item: Some(item),
        }
    }

    pub fn get(&self) -> FifoGet<T> {
        FifoGet { fifo: self.clone() }
    }
}

pub struct FifoPut<T> {
    fifo: TlmFifo<T>,
    item: Option<T>,
}

impl<T> Future for FifoPut<T> {
    type Output = ();

    fn poll(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<()> {
        // SAFETY: item is taken/replaced in place, never moved out
        // while pinned in a way that invalidates the future.
        let this = unsafe { self.get_unchecked_mut() };
        let item = this.item.take().expect("FifoPut polled after completion");
        match this.fifo.try_put(item) {
            Ok(()) => Poll::Ready(()),
            Err(item) => {
                this.item = Some(item);
                Poll::Pending
            }
        }
    }
}

pub struct FifoGet<T> {
    fifo: TlmFifo<T>,
}

impl<T> Future for FifoGet<T> {
    type Output = T;

    fn poll(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<T> {
        match self.fifo.try_get() {
            Some(v) => Poll::Ready(v),
            None => Poll::Pending,
        }
    }
}

// ---------- sequencer / sequence ----------

struct SequencerInner<Req, Rsp> {
    items: VecDeque<(u64, Req)>,
    responses: VecDeque<(u64, Rsp)>,
    next_id: u64,
    outstanding: Option<u64>,
}

/// Sequencer: sequences push items, the driver pulls them through
/// a [`SeqItemPort`]. FIFO arbitration (MVP).
pub struct Sequencer<Req, Rsp = Req> {
    inner: Rc<RefCell<SequencerInner<Req, Rsp>>>,
    name: String,
}

impl<Req, Rsp> Clone for Sequencer<Req, Rsp> {
    fn clone(&self) -> Self {
        Sequencer {
            inner: self.inner.clone(),
            name: self.name.clone(),
        }
    }
}

impl<Req, Rsp> Sequencer<Req, Rsp> {
    pub fn new(name: &str) -> Self {
        Sequencer {
            inner: Rc::new(RefCell::new(SequencerInner {
                items: VecDeque::new(),
                responses: VecDeque::new(),
                next_id: 0,
                outstanding: None,
            })),
            name: name.to_string(),
        }
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn port(&self) -> SeqItemPort<Req, Rsp> {
        SeqItemPort { seq: self.clone() }
    }

    pub fn queued(&self) -> usize {
        self.inner.borrow().items.len()
    }

    fn push_item(&self, req: Req) -> u64 {
        let mut inner = self.inner.borrow_mut();
        let id = inner.next_id;
        inner.next_id += 1;
        inner.items.push_back((id, req));
        note_progress();
        id
    }
}

/// One item handed to a driver.
#[derive(Debug)]
pub struct Item<Req> {
    pub id: u64,
    pub req: Req,
}

/// Driver side of a sequencer.
pub struct SeqItemPort<Req, Rsp = Req> {
    seq: Sequencer<Req, Rsp>,
}

impl<Req, Rsp> Clone for SeqItemPort<Req, Rsp> {
    fn clone(&self) -> Self {
        SeqItemPort {
            seq: self.seq.clone(),
        }
    }
}

impl<Req, Rsp> SeqItemPort<Req, Rsp> {
    /// Non-blocking pull. Errors if a previous item is still
    /// outstanding (pulled but `item_done` not called) — the UVM
    /// rule that keeps driver/sequence rendezvous honest.
    pub fn try_next_item(&self) -> Result<Option<Item<Req>>, String> {
        let mut inner = self.seq.inner.borrow_mut();
        if let Some(id) = inner.outstanding {
            return Err(format!(
                "sequencer {}: try_next_item with item {id} still outstanding \
                 (call item_done first)",
                self.seq.name
            ));
        }
        match inner.items.pop_front() {
            Some((id, req)) => {
                inner.outstanding = Some(id);
                Ok(Some(Item { id, req }))
            }
            None => Ok(None),
        }
    }

    /// Blocking pull: suspends until an item is queued.
    pub fn get_next_item(&self) -> GetNextItem<Req, Rsp> {
        GetNextItem { port: self.clone() }
    }

    pub fn item_done(&self, id: u64, rsp: Rsp) {
        let mut inner = self.seq.inner.borrow_mut();
        assert_eq!(
            inner.outstanding,
            Some(id),
            "sequencer {}: item_done({id}) but outstanding is {:?}",
            self.seq.name,
            inner.outstanding
        );
        inner.outstanding = None;
        inner.responses.push_back((id, rsp));
        note_progress();
    }

    /// `item_done` with the request echoed as the response
    /// (common when `Rsp = Req`).
    pub fn item_done_echo(&self, item: &Item<Req>)
    where
        Req: Clone,
        Rsp: From<Req>,
    {
        self.item_done(item.id, Rsp::from(item.req.clone()));
    }
}

pub struct GetNextItem<Req, Rsp> {
    port: SeqItemPort<Req, Rsp>,
}

impl<Req, Rsp> Future for GetNextItem<Req, Rsp> {
    type Output = Item<Req>;

    fn poll(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<Item<Req>> {
        match self.port.try_next_item() {
            Ok(Some(item)) => Poll::Ready(item),
            Ok(None) => Poll::Pending,
            Err(e) => panic!("{e}"),
        }
    }
}

/// Sequence-side context: item submission, responses, RNG stream,
/// reporting. A virtual sequence is a sequence holding several
/// sequencers and starting sub-sequences on each.
pub struct SeqCtx<Req, Rsp = Req> {
    pub ctx: Ctx,
    sequencer: Sequencer<Req, Rsp>,
    pub rng: Rng,
}

impl<Req, Rsp> SeqCtx<Req, Rsp> {
    /// Submit an item; returns its id. Non-blocking: the item is
    /// queued for the driver (late generation is the sequence's
    /// choice — generate just before calling this).
    pub fn finish_item(&mut self, req: Req) -> u64 {
        self.ctx.mark_progress();
        self.sequencer.push_item(req)
    }

    /// Wait for the driver's response to item `id`.
    pub fn get_response(&self, id: u64) -> GetResponse<Req, Rsp> {
        GetResponse {
            seq: self.sequencer.clone(),
            id,
        }
    }

    pub fn sequencer(&self) -> &Sequencer<Req, Rsp> {
        &self.sequencer
    }
}

pub struct GetResponse<Req, Rsp> {
    seq: Sequencer<Req, Rsp>,
    id: u64,
}

impl<Req, Rsp> Future for GetResponse<Req, Rsp> {
    type Output = Rsp;

    fn poll(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<Rsp> {
        let mut inner = self.seq.inner.borrow_mut();
        if let Some(pos) = inner.responses.iter().position(|(id, _)| *id == self.id) {
            let (_, rsp) = inner.responses.remove(pos).expect("position checked");
            Poll::Ready(rsp)
        } else {
            Poll::Pending
        }
    }
}

/// A sequence: not a component, no phases. `body` runs as a free
/// task holding an objection for its duration.
pub trait Sequence<Req, Rsp = Req> {
    fn body(self: Box<Self>, ctx: SeqCtx<Req, Rsp>) -> Pin<Box<dyn Future<Output = ()>>>;
}

/// Closure-backed sequence, for small stimulus programs.
pub struct FnSequence<F> {
    f: F,
}

pub fn seq_fn<Req, Rsp, F, Fut>(f: F) -> FnSequence<F>
where
    F: FnOnce(SeqCtx<Req, Rsp>) -> Fut,
    Fut: Future<Output = ()> + 'static,
{
    FnSequence { f }
}

impl<Req, Rsp, F, Fut> Sequence<Req, Rsp> for FnSequence<F>
where
    F: FnOnce(SeqCtx<Req, Rsp>) -> Fut + 'static,
    Fut: Future<Output = ()> + 'static,
{
    fn body(self: Box<Self>, ctx: SeqCtx<Req, Rsp>) -> Pin<Box<dyn Future<Output = ()>>> {
        Box::pin((self.f)(ctx))
    }
}

impl Ctx {
    /// Start a sequence on a sequencer as a free task holding an
    /// objection until it completes. The sequence's RNG stream is
    /// forked from the master seed by task name.
    pub fn start_sequence<Req: 'static, Rsp: 'static>(
        &self,
        name: &str,
        seq: impl Sequence<Req, Rsp> + 'static,
        sequencer: Sequencer<Req, Rsp>,
    ) {
        let ctx = self.clone();
        let rng = self.rng(name);
        let seq_ctx = SeqCtx {
            ctx: ctx.clone(),
            sequencer,
            rng,
        };
        let body = Box::new(seq).body(seq_ctx);
        self.spawn(name, async move {
            let _guard = ctx.raise_objection("sequence running");
            body.await;
        });
    }
}
