//! What a builtin keeps between its turns where that may be much: in pieces that are few for what they hold. They
//! are not copied to grow, and whenever the builtin is given up they take next to no time to be given back.

use core::mem::MaybeUninit;
use core::ops::{Index, IndexMut};

/// How much there is in a piece, but for the first ones and what does not fit into one.
const PIECE: usize = 4096;
const FEW: usize = 32;

/// Values that are added at the end.
pub(crate) struct Row<T> {
    first: Vec<T>,
    more: Vec<Vec<T>>,
}

impl<T> Default for Row<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T> Row<T> {
    pub(crate) const fn new() -> Self {
        Self { first: Vec::new(), more: Vec::new() }
    }

    #[cfg(test)]
    pub(crate) fn pieces(&self) -> usize {
        1 + self.more.len()
    }

    #[inline]
    pub(crate) fn len(&self) -> usize {
        match self.more.last() {
            None => self.first.len(),
            Some(last) => self.more.len() * PIECE + last.len(),
        }
    }

    #[inline]
    pub(crate) fn push(&mut self, value: T) {
        if self.first.len() < PIECE {
            self.first.push(value);
        } else {
            self.push_more(value);
        }
    }

    #[cold]
    fn push_more(&mut self, value: T) {
        match self.more.last_mut() {
            Some(last) if last.len() < PIECE => last.push(value),
            _ => {
                let mut piece = Vec::with_capacity(PIECE);
                piece.push(value);
                self.more.push(piece);
            }
        }
    }

    pub(crate) fn pop(&mut self) -> Option<T> {
        let Some(last) = self.more.last_mut() else { return self.first.pop() };
        let value = last.pop();
        if last.is_empty() {
            self.more.pop();
        }
        value
    }

    #[inline]
    pub(crate) fn last(&self) -> Option<&T> {
        self.more.last().unwrap_or(&self.first).last()
    }

    #[inline]
    pub(crate) fn last_mut(&mut self) -> Option<&mut T> {
        self.more.last_mut().unwrap_or(&mut self.first).last_mut()
    }

    /// Those from the one with this number on.
    pub(crate) fn iter_from(&self, from: usize) -> impl Iterator<Item = &T> {
        let (first, more, at) = match (from / PIECE).checked_sub(1) {
            None => (&self.first[from..], self.more.as_slice(), 0),
            Some(piece) => (&[][..], &self.more[piece..], from % PIECE),
        };
        first.iter().chain(more.iter().flatten().skip(at))
    }

    /// With all after the first `len` gone.
    pub(crate) fn truncate(&mut self, len: usize) {
        let pieces = len.saturating_sub(1) / PIECE;
        self.more.truncate(pieces);
        self.more.last_mut().unwrap_or(&mut self.first).truncate(len - pieces * PIECE);
    }
}

impl<T> Extend<T> for Row<T> {
    #[inline]
    fn extend<I: IntoIterator<Item = T>>(&mut self, values: I) {
        values.into_iter().for_each(|value| self.push(value));
    }
}

impl<T> Index<usize> for Row<T> {
    type Output = T;
    #[inline]
    fn index(&self, at: usize) -> &T {
        if at < PIECE { &self.first[at] } else { &self.more[at / PIECE - 1][at % PIECE] }
    }
}

impl<T> IndexMut<usize> for Row<T> {
    #[inline]
    fn index_mut(&mut self, at: usize) -> &mut T {
        if at < PIECE { &mut self.first[at] } else { &mut self.more[at / PIECE - 1][at % PIECE] }
    }
}

/// Runs of values, of which each has room for as many as it was made for.
pub(crate) struct Runs<T> {
    pieces: Vec<Vec<MaybeUninit<T>>>,
}

/// One of the [`Runs`], to be used with those that made it, until it is given back.
pub(crate) struct Run {
    piece: usize,
    from: usize,
    /// So many were put.
    len: usize,
    room: usize,
}

impl Run {
    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub(crate) fn room(&self) -> usize {
        self.room
    }

    pub(crate) fn clear(&mut self) {
        self.len = 0;
    }

    /// # Safety
    /// The next `more` were written ([`Runs::apart`]).
    #[inline]
    pub(crate) unsafe fn grew(&mut self, more: usize) {
        debug_assert!(self.len + more <= self.room);
        self.len += more;
    }

    pub(crate) fn is_before(&self, other: &Self) -> bool {
        (self.piece, self.from) < (other.piece, other.from)
    }
}

impl<T> Default for Runs<T> {
    fn default() -> Self {
        Self { pieces: Vec::new() }
    }
}

impl<T: Copy> Runs<T> {
    pub(crate) fn new() -> Self {
        Self::default()
    }

    #[cfg(test)]
    pub(crate) fn pieces(&self) -> usize {
        self.pieces.len()
    }

    pub(crate) fn make(&mut self, room: usize) -> Run {
        if self.pieces.last().is_none_or(|last| last.capacity() - last.len() < room) {
            let before = self.pieces.last().map_or(0, Vec::capacity);
            self.pieces.push(Vec::with_capacity(room.max((2 * before).clamp(FEW, PIECE))));
        }
        let piece = self.pieces.len() - 1;
        let from = self.pieces[piece].len();
        // SAFETY: there is room for them, and nothing is said of what is there.
        unsafe { self.pieces[piece].set_len(from + room) };
        Run { piece, from, len: 0, room }
    }

    /// With `run` all go that were made after it.
    pub(crate) fn give_back(&mut self, run: Run) {
        self.pieces.truncate(run.piece + 1);
        self.pieces[run.piece].truncate(run.from);
    }

    #[inline]
    pub(crate) fn of(&self, run: &Run) -> &[T] {
        let all = &self.pieces[run.piece][run.from..run.from + run.len];
        // SAFETY: so many were put.
        unsafe { core::slice::from_raw_parts(all.as_ptr().cast(), all.len()) }
    }

    #[inline]
    pub(crate) fn of_mut(&mut self, run: &Run) -> &mut [T] {
        let all = &mut self.pieces[run.piece][run.from..run.from + run.len];
        // SAFETY: as in `of`.
        unsafe { core::slice::from_raw_parts_mut(all.as_mut_ptr().cast(), all.len()) }
    }

    #[inline]
    pub(crate) fn put(&mut self, run: &mut Run, value: T) {
        assert!(run.len < run.room);
        self.pieces[run.piece][run.from + run.len].write(value);
        run.len += 1;
    }

    /// Puts what is in `part` of `from` into `run`, too.
    pub(crate) fn copy(&mut self, run: &mut Run, from: &Run, part: core::ops::Range<usize>) {
        let more = part.len();
        if more == 0 {
            return;
        }
        assert!(run.len + more <= run.room && (run.piece, run.from) != (from.piece, from.from));
        let values = self.of(from)[part].as_ptr();
        let to = self.pieces[run.piece][run.from + run.len..][..more].as_mut_ptr();
        // SAFETY: the two are apart, as all runs are, and the first one was put.
        unsafe { core::ptr::copy_nonoverlapping(values.cast(), to, more) };
        run.len += more;
    }

    /// What was put in `from`, and the room that `to` has left.
    #[inline]
    pub(crate) fn apart(&mut self, from: &Run, to: &Run) -> (&[T], &mut [MaybeUninit<T>]) {
        assert!((to.piece, to.from) != (from.piece, from.from));
        let room = &mut self.pieces[to.piece][to.from + to.len..to.from + to.room];
        let (room, left) = (room.as_mut_ptr(), room.len());
        // SAFETY: the two are apart, as all runs are.
        (unsafe { &*core::ptr::from_ref(self.of(from)) }, unsafe { core::slice::from_raw_parts_mut(room, left) })
    }

    pub(crate) fn insert(&mut self, run: &mut Run, at: usize, value: T) {
        self.put(run, value);
        self.of_mut(run)[at..].rotate_right(1);
    }

    pub(crate) fn remove(&mut self, run: &mut Run, at: usize) {
        self.of_mut(run)[at..].rotate_left(1);
        run.len -= 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_row_has_what_was_pushed() {
        let mut row = Row::new();
        for i in 0..3 * PIECE + 5 {
            assert_eq!(row.len(), i);
            row.push(i);
            assert_eq!((row.last().copied(), row.last_mut().copied()), (Some(i), Some(i)));
            assert_eq!(row.pop(), Some(i));
            assert_eq!(row.len(), i);
            row.push(i);
            row[i / 2] += 1;
        }
        let of = |i: usize| i + (2 * i..row.len().min(2 * i + 2)).len();
        for from in [0, 1, PIECE - 1, PIECE, PIECE + 1, 3 * PIECE, row.len() - 1, row.len()] {
            assert!(row.iter_from(from).copied().eq((from..row.len()).map(of)), "{from}");
        }
        assert!((0..row.len()).all(|i| row[i] == of(i)));
        assert!(row.first.capacity() == PIECE && row.more.iter().all(|piece| piece.capacity() == PIECE));
        for len in [3 * PIECE + 1, 3 * PIECE, 2 * PIECE + 7, PIECE + 1, PIECE, 5, 0] {
            row.truncate(len);
            assert_eq!((row.len(), row.iter_from(0).count()), (len, len));
            row.push(len);
            assert_eq!((row.len(), row[len]), (len + 1, len));
            row.truncate(len);
        }
    }

    #[test]
    fn runs_are_apart_and_given_back_from_the_last_one_on() {
        let mut runs = Runs::new();
        let mut made: Vec<(Run, Vec<usize>)> = Vec::new();
        for i in 0..2000 {
            let room = [0, 1, 7, 100, PIECE + 1][i % 5];
            let mut run = runs.make(room);
            let mut values = Vec::new();
            for n in 0..room {
                let at = n * 7 % (n + 1);
                runs.insert(&mut run, at, i + n);
                values.insert(at, i + n);
            }
            if room > 1 {
                runs.remove(&mut run, room / 2);
                values.remove(room / 2);
                runs.put(&mut run, i);
                values.push(i);
            }
            if i % 3 == 0 {
                let mut copy = runs.make(2 * room);
                runs.copy(&mut copy, &run, 0..room);
                runs.copy(&mut copy, &run, room / 2..room);
                made.push((copy, [&values[..], &values[room / 2..]].concat()));
            }
            made.push((run, values));
            made.sort_by_key(|(run, _)| (run.piece, run.from));
            if i % 7 == 6 {
                made.truncate(made.len() - 2);
                let (last, _) = made.pop().unwrap();
                runs.give_back(last);
            }
            if i % 100 == 0 {
                assert!(made.iter().all(|(run, values)| runs.of(run) == values));
            }
        }
        assert!(made.iter().all(|(run, values)| runs.of(run) == values));
    }
}
