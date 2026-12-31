//! Large terms by a process that gives up its turn in the midst of them.
//!
//! What is small is settled by a quick look and none of this is met. What takes more is gone through by a
//! [`Comparison`] or a [`Hashing`], which goes on as far as the [`Turn`] of the
//! process is worth. Whoever asks keeps it for the next turn, with whatever else it goes on with: a builtin by
//! [`Process::put_trap`]. While it has something there nothing of the process is collected, nor are constants
//! released: so the terms stay where they are.

use super::*;
use crate::process::Process;

/// Goes through what the turn of a process is worth, at least one reduction of it, and charges for that.
pub(crate) struct Turn<'p> {
    p: &'p mut Process,
    had: i64,
    walk: Paced,
}

impl<'p> Turn<'p> {
    pub(crate) fn new(p: &'p mut Process) -> Self {
        let had = p.ctx.reds_left;
        // Whoever ends the turn meanwhile leaves none (`account::Line::pass_limit`).
        p.ctx.reds_left = had.max(1);
        Self { walk: Paced::new((had.max(1) as usize).saturating_mul(scope::WORDS_PER_RED)), had, p }
    }

    pub(crate) fn walk(&mut self) -> &mut Paced {
        &mut self.walk
    }
}

/// The exact order of two terms, of which `open` is what is still to be gone through. `None` if `walk` stops before
/// that is known.
#[inline]
pub(crate) fn order_with(a: Eterm, b: Eterm, open: &mut Option<Box<Comparison>>, walk: &mut Paced) -> Option<Ordering> {
    if open.is_none() {
        let mut glance = Glance::new();
        let order = glance.order(a, b, true);
        walk.took(glance.gone() + scope::WORD);
        if order.is_some() {
            return order;
        }
    }
    let order = open.get_or_insert_with(|| Box::new(Comparison::of(a, b, true))).go_on(walk)?;
    *open = None;
    Some(order)
}

/// The same for whether they are equal.
#[inline]
pub(crate) fn equal_with(a: Eterm, b: Eterm, open: &mut Option<Box<Comparison>>, walk: &mut Paced) -> Option<bool> {
    if open.is_none() {
        let mut glance = Glance::new();
        let equal = glance.equal(a, b, true);
        walk.took(glance.gone() + scope::WORD);
        if equal.is_some() {
            return equal;
        }
    }
    let order = open.get_or_insert_with(|| Box::new(Comparison::whether_equal(a, b, true))).go_on(walk)?;
    *open = None;
    Some(order.is_eq())
}

impl Drop for Turn<'_> {
    fn drop(&mut self) {
        let left = if self.p.ctx.reds_left > 0 { self.had } else { self.had.min(0) };
        self.p.ctx.reds_left = left.saturating_sub_unsigned(self.walk.time().div_ceil(scope::PER_RED));
    }
}
