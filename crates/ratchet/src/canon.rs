//! Canonical-layout value types for the frontend runtime emit
//! (docs/FRONTEND_RUNTIME_EMIT.md, batch 4).
//!
//! The frontend owns value layout: `Option<T>` / `Result<T, E>`
//! / tuples in model state are represented in the generated
//! stub by these `repr(C)` types, whose layout is the
//! canonical ABI layout by construction — a u32 tag at offset
//! 0 and the payload at `align_up(4, payload_align)` for the
//! tagged unions, declaration-order fields for the tuples.
//! Compiled code accesses the same bytes inline; typed stub
//! code (derive hooks, snapshot, wiring, retained plain
//! bodies) sees the same layout through these types. The API
//! mirrors the std types they stand in for, and conversions
//! to/from the std forms are provided for the boundaries that
//! still speak std (retained fallback bodies, runtime APIs).
//!
//! Model source keeps writing `Option<T>` / `Result<T, E>` /
//! `(A, B)`; the frontend rewrites those type occurrences to
//! the canonical types in the stub it emits. Nothing in model
//! code names these types directly.

/// Canonical `Option<T>`: tag 0 = `None`, 1 = `Some`, payload
/// at `align_up(4, align_of::<T>())`, no niche packing.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ClOpt<T> {
    #[default]
    None,
    Some(T),
}

impl<T> ClOpt<T> {
    pub fn is_some(&self) -> bool {
        matches!(self, ClOpt::Some(_))
    }
    pub fn is_none(&self) -> bool {
        matches!(self, ClOpt::None)
    }
    pub fn is_some_and(self, f: impl FnOnce(T) -> bool) -> bool {
        match self {
            ClOpt::Some(v) => f(v),
            ClOpt::None => false,
        }
    }
    pub fn is_none_or(self, f: impl FnOnce(T) -> bool) -> bool {
        match self {
            ClOpt::Some(v) => f(v),
            ClOpt::None => true,
        }
    }
    pub fn as_ref(&self) -> ClOpt<&T> {
        match self {
            ClOpt::Some(v) => ClOpt::Some(v),
            ClOpt::None => ClOpt::None,
        }
    }
    pub fn as_mut(&mut self) -> ClOpt<&mut T> {
        match self {
            ClOpt::Some(v) => ClOpt::Some(v),
            ClOpt::None => ClOpt::None,
        }
    }
    pub fn as_slice(&self) -> &[T] {
        match self {
            ClOpt::Some(v) => std::slice::from_ref(v),
            ClOpt::None => &[],
        }
    }
    pub fn as_mut_slice(&mut self) -> &mut [T] {
        match self {
            ClOpt::Some(v) => std::slice::from_mut(v),
            ClOpt::None => &mut [],
        }
    }
    pub fn map<U>(self, f: impl FnOnce(T) -> U) -> ClOpt<U> {
        match self {
            ClOpt::Some(v) => ClOpt::Some(f(v)),
            ClOpt::None => ClOpt::None,
        }
    }
    pub fn map_or<U>(self, default: U, f: impl FnOnce(T) -> U) -> U {
        match self {
            ClOpt::Some(v) => f(v),
            ClOpt::None => default,
        }
    }
    pub fn map_or_else<U>(self, default: impl FnOnce() -> U, f: impl FnOnce(T) -> U) -> U {
        match self {
            ClOpt::Some(v) => f(v),
            ClOpt::None => default(),
        }
    }
    pub fn and_then<U>(self, f: impl FnOnce(T) -> ClOpt<U>) -> ClOpt<U> {
        match self {
            ClOpt::Some(v) => f(v),
            ClOpt::None => ClOpt::None,
        }
    }
    pub fn and<U>(self, other: ClOpt<U>) -> ClOpt<U> {
        match self {
            ClOpt::Some(_) => other,
            ClOpt::None => ClOpt::None,
        }
    }
    pub fn or(self, other: ClOpt<T>) -> ClOpt<T> {
        match self {
            ClOpt::Some(_) => self,
            ClOpt::None => other,
        }
    }
    pub fn or_else(self, f: impl FnOnce() -> ClOpt<T>) -> ClOpt<T> {
        match self {
            ClOpt::Some(_) => self,
            ClOpt::None => f(),
        }
    }
    pub fn xor(self, other: ClOpt<T>) -> ClOpt<T> {
        match (self, other) {
            (ClOpt::Some(v), ClOpt::None) => ClOpt::Some(v),
            (ClOpt::None, ClOpt::Some(v)) => ClOpt::Some(v),
            _ => ClOpt::None,
        }
    }
    pub fn filter(self, f: impl FnOnce(&T) -> bool) -> ClOpt<T> {
        match self {
            ClOpt::Some(v) if f(&v) => ClOpt::Some(v),
            _ => ClOpt::None,
        }
    }
    pub fn take(&mut self) -> ClOpt<T> {
        std::mem::replace(self, ClOpt::None)
    }
    pub fn replace(&mut self, value: T) -> ClOpt<T> {
        std::mem::replace(self, ClOpt::Some(value))
    }
    pub fn unwrap(self) -> T {
        match self {
            ClOpt::Some(v) => v,
            ClOpt::None => panic!("called `ClOpt::unwrap()` on a `None` value"),
        }
    }
    pub fn expect(self, msg: &str) -> T {
        match self {
            ClOpt::Some(v) => v,
            ClOpt::None => panic!("{msg}"),
        }
    }
    pub fn unwrap_or(self, default: T) -> T {
        match self {
            ClOpt::Some(v) => v,
            ClOpt::None => default,
        }
    }
    pub fn unwrap_or_else(self, f: impl FnOnce() -> T) -> T {
        match self {
            ClOpt::Some(v) => v,
            ClOpt::None => f(),
        }
    }
    pub fn iter(&self) -> std::slice::Iter<'_, T> {
        self.as_slice().iter()
    }
    pub fn iter_mut(&mut self) -> std::slice::IterMut<'_, T> {
        self.as_mut_slice().iter_mut()
    }
    pub fn zip<U>(self, other: ClOpt<U>) -> ClOpt<ClTuple2<T, U>> {
        match (self, other) {
            (ClOpt::Some(a), ClOpt::Some(b)) => ClOpt::Some(ClTuple2(a, b)),
            _ => ClOpt::None,
        }
    }
    /// The std form, for boundaries that still speak it.
    pub fn into_std(self) -> Option<T> {
        match self {
            ClOpt::Some(v) => Some(v),
            ClOpt::None => None,
        }
    }
}

impl<T: Default> ClOpt<T> {
    pub fn unwrap_or_default(self) -> T {
        match self {
            ClOpt::Some(v) => v,
            ClOpt::None => T::default(),
        }
    }
}

impl<T: Copy> ClOpt<&T> {
    pub fn copied(self) -> ClOpt<T> {
        self.map(|v| *v)
    }
}

impl<T: Clone> ClOpt<&T> {
    pub fn cloned(self) -> ClOpt<T> {
        self.map(|v| v.clone())
    }
}

impl<T> ClOpt<ClOpt<T>> {
    pub fn flatten(self) -> ClOpt<T> {
        match self {
            ClOpt::Some(inner) => inner,
            ClOpt::None => ClOpt::None,
        }
    }
}

impl<T> From<Option<T>> for ClOpt<T> {
    fn from(v: Option<T>) -> Self {
        match v {
            Some(v) => ClOpt::Some(v),
            None => ClOpt::None,
        }
    }
}

impl<T> From<ClOpt<T>> for Option<T> {
    fn from(v: ClOpt<T>) -> Self {
        v.into_std()
    }
}

impl<T> IntoIterator for ClOpt<T> {
    type Item = T;
    type IntoIter = std::option::IntoIter<T>;
    fn into_iter(self) -> Self::IntoIter {
        self.into_std().into_iter()
    }
}

impl<'a, T> IntoIterator for &'a ClOpt<T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

/// Canonical `Result<T, E>`: tag 0 = `Ok`, 1 = `Err`, payload
/// (either arm) at `align_up(4, max(align_of::<T>(),
/// align_of::<E>()))`.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ClRes<T, E> {
    Ok(T),
    Err(E),
}

impl<T, E> ClRes<T, E> {
    pub fn is_ok(&self) -> bool {
        matches!(self, ClRes::Ok(_))
    }
    pub fn is_err(&self) -> bool {
        matches!(self, ClRes::Err(_))
    }
    pub fn is_ok_and(self, f: impl FnOnce(T) -> bool) -> bool {
        match self {
            ClRes::Ok(v) => f(v),
            ClRes::Err(_) => false,
        }
    }
    pub fn is_err_and(self, f: impl FnOnce(E) -> bool) -> bool {
        match self {
            ClRes::Ok(_) => false,
            ClRes::Err(e) => f(e),
        }
    }
    pub fn ok(self) -> ClOpt<T> {
        match self {
            ClRes::Ok(v) => ClOpt::Some(v),
            ClRes::Err(_) => ClOpt::None,
        }
    }
    pub fn err(self) -> ClOpt<E> {
        match self {
            ClRes::Ok(_) => ClOpt::None,
            ClRes::Err(e) => ClOpt::Some(e),
        }
    }
    pub fn as_ref(&self) -> ClRes<&T, &E> {
        match self {
            ClRes::Ok(v) => ClRes::Ok(v),
            ClRes::Err(e) => ClRes::Err(e),
        }
    }
    pub fn as_mut(&mut self) -> ClRes<&mut T, &mut E> {
        match self {
            ClRes::Ok(v) => ClRes::Ok(v),
            ClRes::Err(e) => ClRes::Err(e),
        }
    }
    pub fn map<U>(self, f: impl FnOnce(T) -> U) -> ClRes<U, E> {
        match self {
            ClRes::Ok(v) => ClRes::Ok(f(v)),
            ClRes::Err(e) => ClRes::Err(e),
        }
    }
    pub fn map_err<F>(self, f: impl FnOnce(E) -> F) -> ClRes<T, F> {
        match self {
            ClRes::Ok(v) => ClRes::Ok(v),
            ClRes::Err(e) => ClRes::Err(f(e)),
        }
    }
    pub fn map_or<U>(self, default: U, f: impl FnOnce(T) -> U) -> U {
        match self {
            ClRes::Ok(v) => f(v),
            ClRes::Err(_) => default,
        }
    }
    pub fn map_or_else<U>(self, default: impl FnOnce(E) -> U, f: impl FnOnce(T) -> U) -> U {
        match self {
            ClRes::Ok(v) => f(v),
            ClRes::Err(e) => default(e),
        }
    }
    pub fn and_then<U>(self, f: impl FnOnce(T) -> ClRes<U, E>) -> ClRes<U, E> {
        match self {
            ClRes::Ok(v) => f(v),
            ClRes::Err(e) => ClRes::Err(e),
        }
    }
    pub fn and<U>(self, other: ClRes<U, E>) -> ClRes<U, E> {
        match self {
            ClRes::Ok(_) => other,
            ClRes::Err(e) => ClRes::Err(e),
        }
    }
    pub fn or_else<F>(self, f: impl FnOnce(E) -> ClRes<T, F>) -> ClRes<T, F> {
        match self {
            ClRes::Ok(v) => ClRes::Ok(v),
            ClRes::Err(e) => f(e),
        }
    }
    pub fn or<F>(self, other: ClRes<T, F>) -> ClRes<T, F> {
        match self {
            ClRes::Ok(v) => ClRes::Ok(v),
            ClRes::Err(_) => other,
        }
    }
    pub fn unwrap_or(self, default: T) -> T {
        match self {
            ClRes::Ok(v) => v,
            ClRes::Err(_) => default,
        }
    }
    pub fn unwrap_or_else(self, f: impl FnOnce(E) -> T) -> T {
        match self {
            ClRes::Ok(v) => v,
            ClRes::Err(e) => f(e),
        }
    }
    /// The std form, for boundaries that still speak it.
    pub fn into_std(self) -> Result<T, E> {
        match self {
            ClRes::Ok(v) => Ok(v),
            ClRes::Err(e) => Err(e),
        }
    }
}

impl<T, E: std::fmt::Debug> ClRes<T, E> {
    pub fn unwrap(self) -> T {
        match self {
            ClRes::Ok(v) => v,
            ClRes::Err(e) => panic!("called `ClRes::unwrap()` on an `Err` value: {e:?}"),
        }
    }
    pub fn expect(self, msg: &str) -> T {
        match self {
            ClRes::Ok(v) => v,
            ClRes::Err(e) => panic!("{msg}: {e:?}"),
        }
    }
}

impl<T: std::fmt::Debug, E> ClRes<T, E> {
    pub fn unwrap_err(self) -> E {
        match self {
            ClRes::Ok(v) => panic!("called `ClRes::unwrap_err()` on an `Ok` value: {v:?}"),
            ClRes::Err(e) => e,
        }
    }
    pub fn expect_err(self, msg: &str) -> E {
        match self {
            ClRes::Ok(v) => panic!("{msg}: {v:?}"),
            ClRes::Err(e) => e,
        }
    }
}

impl<T: Default, E> ClRes<T, E> {
    pub fn unwrap_or_default(self) -> T {
        match self {
            ClRes::Ok(v) => v,
            ClRes::Err(_) => T::default(),
        }
    }
}

impl<T, E> From<Result<T, E>> for ClRes<T, E> {
    fn from(v: Result<T, E>) -> Self {
        match v {
            Ok(v) => ClRes::Ok(v),
            Err(e) => ClRes::Err(e),
        }
    }
}

impl<T, E> From<ClRes<T, E>> for Result<T, E> {
    fn from(v: ClRes<T, E>) -> Self {
        v.into_std()
    }
}

macro_rules! cl_tuple {
    ($name:ident, $($t:ident $i:tt),+) => {
        /// Canonical tuple: declaration-order `repr(C)` fields.
        #[repr(C)]
        #[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub struct $name<$($t),+>($(pub $t),+);

        impl<$($t),+> From<($($t,)+)> for $name<$($t),+> {
            fn from(v: ($($t,)+)) -> Self {
                $name($(v.$i),+)
            }
        }

        impl<$($t),+> From<$name<$($t),+>> for ($($t,)+) {
            fn from(v: $name<$($t),+>) -> Self {
                ($(v.$i,)+)
            }
        }
    };
}

cl_tuple!(ClTuple1, A 0);
cl_tuple!(ClTuple2, A 0, B 1);
cl_tuple!(ClTuple3, A 0, B 1, C 2);
cl_tuple!(ClTuple4, A 0, B 1, C 2, D 3);
cl_tuple!(ClTuple5, A 0, B 1, C 2, D 3, E 4);
cl_tuple!(ClTuple6, A 0, B 1, C 2, D 3, E 4, F 5);
cl_tuple!(ClTuple7, A 0, B 1, C 2, D 3, E 4, F 5, G 6);
cl_tuple!(ClTuple8, A 0, B 1, C 2, D 3, E 4, F 5, G 6, H 7);

#[cfg(test)]
mod tests {
    use super::*;
    use std::mem::{align_of, offset_of, size_of};

    #[test]
    fn canonical_tagged_union_layout() {
        // Tag u32 at 0, payload at align_up(4, payload_align),
        // no niche packing.
        assert_eq!((size_of::<ClOpt<u8>>(), align_of::<ClOpt<u8>>()), (8, 4));
        assert_eq!((size_of::<ClOpt<u64>>(), align_of::<ClOpt<u64>>()), (16, 8));
        assert_eq!((size_of::<ClOpt<bool>>(), align_of::<ClOpt<bool>>()), (8, 4));
        assert_eq!((size_of::<ClOpt<()>>(), align_of::<ClOpt<()>>()), (4, 4));
        assert_eq!((size_of::<ClRes<u8, u64>>(), align_of::<ClRes<u8, u64>>()), (16, 8));
        assert_eq!((size_of::<ClRes<u32, u8>>(), align_of::<ClRes<u32, u8>>()), (8, 4));
        let some = ClOpt::Some(0x1122_3344_5566_7788u64);
        let bytes: [u8; 16] = unsafe { std::mem::transmute(some) };
        assert_eq!(&bytes[0..4], &[1, 0, 0, 0]);
        assert_eq!(&bytes[8..16], &0x1122_3344_5566_7788u64.to_le_bytes());
        let none: ClOpt<u64> = ClOpt::None;
        let bytes: [u8; 16] = unsafe { std::mem::transmute(none) };
        assert_eq!(&bytes[0..4], &[0, 0, 0, 0]);
        let err = ClRes::<u8, u32>::Err(7);
        let bytes: [u8; 8] = unsafe { std::mem::transmute(err) };
        assert_eq!(&bytes[0..4], &[1, 0, 0, 0]);
        assert_eq!(&bytes[4..8], &7u32.to_le_bytes());
    }

    #[test]
    fn canonical_tuple_layout() {
        assert_eq!(size_of::<ClTuple2<u8, u64>>(), 16);
        assert_eq!(offset_of!(ClTuple2<u8, u64>, 0), 0);
        assert_eq!(offset_of!(ClTuple2<u8, u64>, 1), 8);
        assert_eq!(size_of::<ClTuple3<u64, bool, u32>>(), 16);
        assert_eq!(offset_of!(ClTuple3<u64, bool, u32>, 2), 12);
        let t: ClTuple2<u8, u64> = (3, 4).into();
        assert_eq!((t.0, t.1), (3, 4));
        let back: (u8, u64) = t.into();
        assert_eq!(back, (3, 4));
    }

    #[test]
    fn opt_res_api_and_conversions() {
        assert_eq!(ClOpt::Some(2).map(|v| v + 1), ClOpt::Some(3));
        assert_eq!(ClOpt::<u8>::None.unwrap_or(9), 9);
        assert_eq!(ClOpt::from(Some(1)).into_std(), Some(1));
        assert_eq!(ClRes::<u8, u8>::Ok(1).map(|v| v + 1), ClRes::Ok(2));
        assert_eq!(ClRes::from(Err::<u8, u8>(3)).into_std(), Err(3));
    }
}
