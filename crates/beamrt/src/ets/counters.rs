//! `atomics` and `counters` modules (OTP 21.2+ semantics, 1-based indices).

use std::sync::atomic::{AtomicI64, Ordering};

/// Index or argument error (`badarg`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Badarg;

/// `atomics:new(Arity, [{signed, Bool}])`: 64-bit atomic integers.
pub struct Atomics {
    cells: Box<[AtomicI64]>,
    signed: bool,
}

impl Atomics {
    pub fn new(arity: usize, signed: bool) -> Result<Self, Badarg> {
        if arity == 0 || arity > (1 << 28) {
            return Err(Badarg);
        }
        if !arity.checked_mul(size_of::<AtomicI64>()).is_some_and(crate::scope::has_room) {
            return Err(Badarg);
        }
        crate::work::count(arity, crate::work::HEAP_WORDS);
        Ok(Atomics {
            cells: (0..arity).map(|_| AtomicI64::new(0)).collect(),
            signed,
        })
    }

    fn cell(&self, ix: usize) -> Result<&AtomicI64, Badarg> {
        ix.checked_sub(1)
            .and_then(|i| self.cells.get(i))
            .ok_or(Badarg)
    }

    /// Converts an Erlang integer argument to the stored bit pattern.
    fn bits(&self, v: i128) -> Result<i64, Badarg> {
        if self.signed {
            i64::try_from(v).map_err(|_| Badarg)
        } else {
            u64::try_from(v).map(|u| u as i64).map_err(|_| Badarg)
        }
    }

    /// Converts a stored bit pattern back to the Erlang value.
    fn value(&self, raw: i64) -> i128 {
        if self.signed {
            raw as i128
        } else {
            raw as u64 as i128
        }
    }

    /// Increment argument: `add/3` takes any value in the type's range and wraps.
    fn incr(&self, v: i128) -> Result<i64, Badarg> {
        if (i64::MIN as i128..=u64::MAX as i128).contains(&v) {
            Ok(v as i64)
        } else {
            Err(Badarg)
        }
    }

    pub fn size(&self) -> usize {
        self.cells.len()
    }
    /// Bytes of the cell array.
    pub fn owned_bytes(&self) -> usize {
        core::mem::size_of_val(&*self.cells)
    }
    pub fn is_signed(&self) -> bool {
        self.signed
    }
    pub fn get(&self, ix: usize) -> Result<i128, Badarg> {
        Ok(self.value(self.cell(ix)?.load(Ordering::SeqCst)))
    }
    pub fn put(&self, ix: usize, v: i128) -> Result<(), Badarg> {
        let b = self.bits(v)?;
        self.cell(ix)?.store(b, Ordering::SeqCst);
        Ok(())
    }
    pub fn add(&self, ix: usize, v: i128) -> Result<(), Badarg> {
        let i = self.incr(v)?;
        self.cell(ix)?.fetch_add(i, Ordering::SeqCst);
        Ok(())
    }
    pub fn add_get(&self, ix: usize, v: i128) -> Result<i128, Badarg> {
        let i = self.incr(v)?;
        Ok(self.value(
            self.cell(ix)?
                .fetch_add(i, Ordering::SeqCst)
                .wrapping_add(i),
        ))
    }
    pub fn sub(&self, ix: usize, v: i128) -> Result<(), Badarg> {
        let i = self.incr(v)?;
        self.cell(ix)?.fetch_sub(i, Ordering::SeqCst);
        Ok(())
    }
    pub fn sub_get(&self, ix: usize, v: i128) -> Result<i128, Badarg> {
        let i = self.incr(v)?;
        Ok(self.value(
            self.cell(ix)?
                .fetch_sub(i, Ordering::SeqCst)
                .wrapping_sub(i),
        ))
    }
    pub fn exchange(&self, ix: usize, v: i128) -> Result<i128, Badarg> {
        let b = self.bits(v)?;
        Ok(self.value(self.cell(ix)?.swap(b, Ordering::SeqCst)))
    }
    /// Returns `Ok(None)` on success, `Ok(Some(actual))` when `expected` did not match.
    pub fn compare_exchange(
        &self,
        ix: usize,
        expected: i128,
        desired: i128,
    ) -> Result<Option<i128>, Badarg> {
        let e = self.bits(expected)?;
        let d = self.bits(desired)?;
        match self
            .cell(ix)?
            .compare_exchange(e, d, Ordering::SeqCst, Ordering::SeqCst)
        {
            Ok(_) => Ok(None),
            Err(actual) => Ok(Some(self.value(actual))),
        }
    }
    /// `atomics:info/1` min/max.
    pub fn bounds(&self) -> (i128, i128) {
        if self.signed {
            (i64::MIN as i128, i64::MAX as i128)
        } else {
            (0, u64::MAX as i128)
        }
    }
}

const STRIPES: usize = 16;

#[repr(align(64))]
struct Stripe(AtomicI64);

/// `counters:new(Size, [atomics | write_concurrency])`: 64-bit signed wrapping counters.
pub struct Counters {
    /// `size * stripes` cells; stripe `s` of counter `i` is at `i * stripes + s`.
    cells: Box<[Stripe]>,
    stripes: usize,
}

fn my_stripe() -> usize {
    thread_local! {
        static S: usize = {
            static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
            NEXT.fetch_add(1, Ordering::Relaxed)
        };
    }
    S.with(|s| *s)
}

impl Counters {
    pub fn new(size: usize, write_concurrency: bool) -> Result<Self, Badarg> {
        if size == 0 || size > (1 << 26) {
            return Err(Badarg);
        }
        let stripes = if write_concurrency { STRIPES } else { 1 };
        if !size.checked_mul(stripes * size_of::<Stripe>()).is_some_and(crate::scope::has_room) {
            return Err(Badarg);
        }
        crate::work::count(size * stripes * size_of::<Stripe>() / 8, crate::work::HEAP_WORDS);
        Ok(Counters {
            cells: (0..size * stripes)
                .map(|_| Stripe(AtomicI64::new(0)))
                .collect(),
            stripes,
        })
    }

    pub fn size(&self) -> usize {
        self.cells.len() / self.stripes
    }

    /// Bytes of the striped cell array.
    pub fn owned_bytes(&self) -> usize {
        core::mem::size_of_val(&*self.cells)
    }

    fn base(&self, ix: usize) -> Result<usize, Badarg> {
        let i = ix
            .checked_sub(1)
            .filter(|&i| i < self.size())
            .ok_or(Badarg)?;
        Ok(i * self.stripes)
    }

    fn incr(v: i128) -> Result<i64, Badarg> {
        i64::try_from(v).map_err(|_| Badarg)
    }

    pub fn add(&self, ix: usize, v: i128) -> Result<(), Badarg> {
        let b = self.base(ix)?;
        let s = my_stripe() % self.stripes;
        self.cells[b + s]
            .0
            .fetch_add(Self::incr(v)?, Ordering::Relaxed);
        Ok(())
    }
    pub fn sub(&self, ix: usize, v: i128) -> Result<(), Badarg> {
        let b = self.base(ix)?;
        let s = my_stripe() % self.stripes;
        self.cells[b + s]
            .0
            .fetch_sub(Self::incr(v)?, Ordering::Relaxed);
        Ok(())
    }
    pub fn get(&self, ix: usize) -> Result<i64, Badarg> {
        let b = self.base(ix)?;
        Ok(self.cells[b..b + self.stripes]
            .iter()
            .fold(0i64, |acc, c| acc.wrapping_add(c.0.load(Ordering::Relaxed))))
    }
    /// `counters:put/3` (not atomic w.r.t. concurrent `add` with write_concurrency, as in ERTS).
    pub fn put(&self, ix: usize, v: i128) -> Result<(), Badarg> {
        let b = self.base(ix)?;
        let v = Self::incr(v)?;
        for c in &self.cells[b + 1..b + self.stripes] {
            c.0.store(0, Ordering::Relaxed);
        }
        self.cells[b].0.store(v, Ordering::Relaxed);
        Ok(())
    }
    /// `counters:info/1` memory in bytes.
    pub fn memory(&self) -> usize {
        self.cells.len() * core::mem::size_of::<Stripe>()
    }
}
