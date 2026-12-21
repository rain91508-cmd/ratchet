//! Unit tests for slot semantics (§1): two-bit Pending lifecycle,
//! Next valid bit, Poison uninit reads.

use ratchet::{Next, Pending, Poison};

#[test]
fn pending_two_bit_lifecycle() {
    let mut s: Pending<u64> = Pending::new();
    assert!(!s.valid() && !s.consumed());
    s.set(10);
    assert!(s.valid() && !s.consumed());
    assert_eq!(s.peek(), 10);
    // Payload update preserves both bits.
    *s.peek_mut() += 1;
    assert_eq!(s.peek(), 11);
    // Consume is a claim, not a clear: readers still see the value.
    assert_eq!(s.consume(), 11);
    assert!(s.valid() && s.consumed());
    assert_eq!(s.peek(), 11);
    // Set on a valid consumed slot starts a new lifecycle.
    s.set(20);
    assert!(s.valid() && !s.consumed());
    assert_eq!(s.consume(), 20);
    // End-of-COMMIT clearing invalidates a consumed slot.
    s.__cl_clear_consumed();
    assert!(!s.valid() && !s.consumed());
}

#[test]
fn pending_try_consume_invalid_is_none() {
    let mut s: Pending<u64> = Pending::new();
    assert_eq!(s.try_consume(), None);
    s.set(3);
    assert_eq!(s.try_consume(), Some(3));
}

#[test]
#[should_panic(expected = "set() on a valid unconsumed Pending slot")]
fn pending_set_on_valid_unconsumed_faults() {
    let mut s: Pending<u64> = Pending::new();
    s.set(1);
    s.set(2);
}

#[test]
#[should_panic(expected = "peek() on an invalid Pending slot")]
fn pending_peek_invalid_faults() {
    let s: Pending<u64> = Pending::new();
    let _ = s.peek();
}

#[test]
#[should_panic(expected = "second consume()")]
fn pending_second_consume_faults() {
    let mut s: Pending<u64> = Pending::new();
    s.set(1);
    let _ = s.consume();
    let _ = s.consume();
}

#[test]
#[should_panic(expected = "peek_mut() on a consumed Pending slot")]
fn pending_peek_mut_consumed_faults() {
    let mut s: Pending<u64> = Pending::new();
    s.set(1);
    let _ = s.consume();
    let _ = s.peek_mut();
}

#[test]
fn next_valid_bit() {
    let mut n: Next<u64> = Next::new();
    assert!(!n.valid());
    n.set(5);
    assert!(n.valid());
    assert_eq!(n.peek(), 5);
    assert_eq!(n.take(), 5);
    assert!(!n.valid());
}

#[test]
#[should_panic(expected = "take() on an invalid Next field")]
fn next_take_invalid_faults() {
    let mut n: Next<u64> = Next::new();
    let _ = n.take();
}

#[test]
#[should_panic(expected = "poison")]
fn poison_read_before_write_faults() {
    let p: Poison<u64> = Poison::uninit();
    let _ = p.get();
}

#[test]
fn poison_write_then_read() {
    let mut p: Poison<u64> = Poison::uninit();
    assert!(!p.is_init());
    p.set(7);
    assert!(p.is_init());
    assert_eq!(p.get(), 7);
}
