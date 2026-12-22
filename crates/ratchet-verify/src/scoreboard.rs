//! In-order scoreboard (MVP spec §6). Out-of-order/tagged
//! matching is P1.

use std::cell::RefCell;
use std::collections::VecDeque;
use std::fmt::Debug;
use std::rc::Rc;

use crate::executor::{note_progress, Ctx};
use crate::tlm::Subscriber;

/// Compares expected items (from a reference model) against actual
/// items (from a monitor) in order. Mismatches are error reports
/// naming cycle, index, expected vs actual; checking continues.
/// Unmatched items at `check` are errors.
pub struct Scoreboard<T: Debug + PartialEq> {
    name: String,
    expected: VecDeque<T>,
    actual: VecDeque<T>,
    matched: u64,
    mismatched: u64,
    actual_seen: u64,
    expected_seen: u64,
}

impl<T: Debug + PartialEq> Scoreboard<T> {
    pub fn new(name: &str) -> Self {
        Scoreboard {
            name: name.to_string(),
            expected: VecDeque::new(),
            actual: VecDeque::new(),
            matched: 0,
            mismatched: 0,
            actual_seen: 0,
            expected_seen: 0,
        }
    }

    pub fn write_expected(&mut self, ctx: &Ctx, item: T) {
        self.expected_seen += 1;
        self.expected.push_back(item);
        note_progress();
        self.try_match(ctx);
    }

    pub fn write_actual(&mut self, ctx: &Ctx, item: T) {
        self.actual_seen += 1;
        ctx.mark_progress();
        self.actual.push_back(item);
        note_progress();
        self.try_match(ctx);
    }

    /// Match expected/actual pairs in order as both sides become
    /// available. Either side may arrive first (a bypass deq can
    /// be observed before the enq tap event is delivered), so both
    /// are buffered — UVM analysis-FIFO scoreboard behavior.
    fn try_match(&mut self, ctx: &Ctx) {
        while !self.expected.is_empty() && !self.actual.is_empty() {
            let exp = self.expected.pop_front().expect("checked non-empty");
            let act = self.actual.pop_front().expect("checked non-empty");
            if exp == act {
                self.matched += 1;
            } else {
                self.mismatched += 1;
                ctx.error(format!(
                    "scoreboard {}: mismatch at pair #{}: expected {exp:?}, got {act:?}",
                    self.name,
                    self.matched + self.mismatched
                ));
            }
        }
    }

    pub fn matched(&self) -> u64 {
        self.matched
    }

    pub fn mismatched(&self) -> u64 {
        self.mismatched
    }

    pub fn pending_expected(&self) -> usize {
        self.expected.len()
    }

    /// End-of-test check: every expected item must have been matched.
    pub fn check(&self, ctx: &Ctx) {
        if !self.expected.is_empty() || !self.actual.is_empty() {
            ctx.error(format!(
                "scoreboard {}: {} expected item(s) never arrived (first: {:?}), \
                 {} unexpected actual item(s) (first: {:?}); matched {}, mismatched {}",
                self.name,
                self.expected.len(),
                self.expected.front(),
                self.actual.len(),
                self.actual.front(),
                self.matched,
                self.mismatched
            ));
        } else {
            ctx.info(format!(
                "scoreboard {}: {} matched, {} mismatched",
                self.name, self.matched, self.mismatched
            ));
        }
    }
}

/// Subscriber adapter: feed a scoreboard's expected side from an
/// analysis port.
pub struct ExpectedSubscriber<T: Debug + PartialEq + Clone> {
    pub board: Rc<RefCell<Scoreboard<T>>>,
    pub ctx: Ctx,
}

impl<T: Debug + PartialEq + Clone> Subscriber<T> for ExpectedSubscriber<T> {
    fn write(&mut self, item: &T) {
        self.board
            .borrow_mut()
            .write_expected(&self.ctx, item.clone());
    }
}

/// Subscriber adapter: feed a scoreboard's actual side from an
/// analysis port. Holds a `Ctx` for error reporting.
pub struct ActualSubscriber<T: Debug + PartialEq + Clone> {
    pub board: Rc<RefCell<Scoreboard<T>>>,
    pub ctx: Ctx,
}

impl<T: Debug + PartialEq + Clone> Subscriber<T> for ActualSubscriber<T> {
    fn write(&mut self, item: &T) {
        self.board
            .borrow_mut()
            .write_actual(&self.ctx, item.clone());
    }
}
