//! Values by their keys, for a builtin that makes a table of terms of its own.

use crate::pieces::{Row, Run, Runs};
use crate::scope::Walk;
use crate::term::{self, Comparison, Eterm, Hashing};
use std::cmp::Ordering;

/// In the order of what the keys hash to, and where that is the same in the exact order of the keys.
///
/// Only [`Keyed::find`] goes through keys, and it changes no entry: so it can stop at a large one.
pub(crate) struct Keyed<V> {
    /// A tree of forks, each at a lower bit of the hash than the one above it: at most 64 deep, whoever chose the
    /// keys. What was removed is only taken out of the tree.
    root: Node,
    forks: Row<Fork>,
    spots: Row<Spot<V>>,
    /// The keys that share a spot.
    shared: Runs<(Eterm, V)>,
    /// How far the look for a large key has got.
    seeking: Option<Box<Seeking>>,
}

/// A fork, twice its number, or a spot, twice its number and one.
#[derive(Clone, Copy, PartialEq)]
struct Node(usize);

impl Node {
    const NONE: Self = Self(usize::MAX);

    fn fork(at: usize) -> Self {
        Self(2 * at)
    }

    fn spot(at: usize) -> Self {
        Self(2 * at + 1)
    }

    #[inline]
    fn as_fork(self) -> Option<usize> {
        (self.0 & 1 == 0).then_some(self.0 / 2)
    }
}

/// The hashes below it are the same above this bit. It says on which side one is.
struct Fork {
    bit: u64,
    sides: [Node; 2],
}

impl Fork {
    #[inline]
    fn side(&self, hash: u64) -> usize {
        usize::from(hash & self.bit != 0)
    }
}

struct Spot<V> {
    hash: u64,
    keys: Keys<V>,
}

enum Keys<V> {
    One(Eterm, V),
    Many(Run),
    /// They were removed.
    None,
}

// (It is kept in a box of its own.)
#[allow(clippy::large_enum_variant)]
enum Seeking {
    Hash(Hashing),
    /// It is or belongs from `low` up to `high` among those of its hash, and is compared with the one in the middle.
    Among { hash: u64, low: usize, high: usize, open: Option<Box<Comparison>> },
}

impl Seeking {
    fn among(hash: u64, all: usize) -> Self {
        Self::Among { hash, low: 0, high: all, open: None }
    }
}

/// Where a key is, or where it belongs if it is not there. Good until the table is changed.
#[derive(Clone, Copy, PartialEq, Debug)]
pub(crate) struct Place {
    hash: u64,
    at: Result<usize, usize>,
}

impl<V> Default for Keyed<V>
where
    V: Copy,
{
    fn default() -> Self {
        Self { root: Node::NONE, forks: Row::new(), spots: Row::new(), shared: Runs::new(), seeking: None }
    }
}

impl<V: Copy> Keyed<V> {
    /// The spot with this hash, or else one with the longest beginning in common.
    #[inline]
    fn nearest(&self, hash: u64) -> Option<usize> {
        if self.root == Node::NONE {
            return None;
        }
        let mut node = self.root;
        while let Some(fork) = node.as_fork() {
            let fork = &self.forks[fork];
            node = fork.sides[fork.side(hash)];
        }
        Some(node.0 / 2)
    }

    #[inline]
    fn spot(&self, hash: u64) -> Option<usize> {
        self.nearest(hash).filter(|&at| self.spots[at].hash == hash)
    }

    /// Where `key` is, which has this `hash`, if a quick look settles it.
    #[inline]
    pub(crate) fn glimpse(&self, key: Eterm, hash: u64) -> Option<Place> {
        let at = match self.spot(hash).map(|at| &self.spots[at].keys) {
            Some(&Keys::One(other, _)) => match term::order_at_a_look(other, key, true)? {
                Ordering::Less => Err(1),
                Ordering::Equal => Ok(0),
                Ordering::Greater => Err(0),
            },
            Some(Keys::Many(_)) => return None,
            _ => Err(0),
        };
        Some(Place { hash, at })
    }

    /// Where `key` is, if [`Keyed::glimpse`] does not say. Without a `hash` it is what `spread` makes of
    /// [`term::hash_term`] with this `seed`. `None` if `walk` stops before that is known: it is then asked for the
    /// same key again.
    pub(crate) fn find<W: Walk>(&mut self, key: Eterm, hash: Option<u64>, seed: u64, spread: fn(u64) -> u64, walk: &mut W) -> Option<Place> {
        let seeking = match (self.seeking.take(), hash) {
            (Some(seeking), _) => *seeking,
            (None, Some(hash)) => Seeking::among(hash, self.keys(hash).len()),
            (None, None) => Seeking::Hash(Hashing::of(key, seed)),
        };
        self.seek(seeking, key, spread, walk)
    }

    fn seek<W: Walk>(&mut self, mut seeking: Seeking, key: Eterm, spread: fn(u64) -> u64, walk: &mut W) -> Option<Place> {
        let place = loop {
            match &mut seeking {
                Seeking::Hash(hashing) => {
                    let Some(hash) = hashing.finish(walk) else { break None };
                    let hash = spread(hash);
                    seeking = Seeking::among(hash, self.keys(hash).len());
                }
                Seeking::Among { hash, low, high, open } => {
                    if low == high {
                        break Some(Place { hash: *hash, at: Err(*low) });
                    }
                    let middle = (*low + *high) / 2;
                    let other = self.keys(*hash)[middle].0;
                    let Some(order) = term::order_with(other, key, open, walk) else { break None };
                    match order {
                        Ordering::Less => *low = middle + 1,
                        Ordering::Greater => *high = middle,
                        Ordering::Equal => break Some(Place { hash: *hash, at: Ok(middle) }),
                    }
                }
            }
        };
        if place.is_none() {
            self.seeking = Some(Box::new(seeking));
        }
        place
    }

    /// Those that hash to this, in their order.
    fn keys(&self, hash: u64) -> Alike<'_, V> {
        match self.spot(hash).map(|at| &self.spots[at].keys) {
            Some(&Keys::One(key, value)) => Alike::One([(key, value)]),
            Some(Keys::Many(run)) => Alike::Many(self.shared.of(run)),
            _ => Alike::Many(&[]),
        }
    }

    pub(crate) fn get_mut(&mut self, place: Place) -> Option<&mut V> {
        let at = place.at.ok()?;
        let spot = self.spot(place.hash)?;
        match &mut self.spots[spot].keys {
            Keys::One(_, value) => Some(value),
            Keys::Many(run) => self.shared.of_mut(run).get_mut(at).map(|(_, value)| value),
            Keys::None => None,
        }
    }

    /// Whether `key` was not there.
    pub(crate) fn put(&mut self, place: Place, key: Eterm, value: V) -> bool {
        let nearest = self.nearest(place.hash);
        let Some(at) = nearest.filter(|&at| self.spots[at].hash == place.hash) else {
            self.put_spot(nearest, place.hash, key, value);
            return true;
        };
        match (&mut self.spots[at].keys, place.at) {
            (Keys::One(had, old), Ok(_)) => (*had, *old) = (key, value),
            (Keys::Many(run), Ok(at)) => self.shared.of_mut(run)[at] = (key, value),
            (keys, Err(place)) => {
                let (run, one) = match keys {
                    Keys::Many(run) => (Some(&*run), None),
                    &mut Keys::One(key, value) => (None, Some((key, value))),
                    Keys::None => (None, None),
                };
                let all = run.map_or(usize::from(one.is_some()), Run::len);
                crate::scope::crowd(all);
                if run.is_none_or(|run| run.room() == all) {
                    let mut more = self.shared.make(2 * all.max(1));
                    match (run, one) {
                        (Some(run), _) => self.shared.copy(&mut more, run, 0..all),
                        (None, Some(one)) => self.shared.put(&mut more, one),
                        (None, None) => {}
                    }
                    *keys = Keys::Many(more);
                }
                if let Keys::Many(run) = keys {
                    self.shared.insert(run, place, (key, value));
                }
            }
            (Keys::None, Ok(_)) => return false,
        }
        place.at.is_err()
    }

    /// Puts a spot in the tree for a hash that is not there, of which this one is the `nearest`.
    #[inline]
    fn put_spot(&mut self, nearest: Option<usize>, hash: u64, key: Eterm, value: V) {
        let spot = Node::spot(self.spots.len());
        self.spots.push(Spot { hash, keys: Keys::One(key, value) });
        let Some(nearest) = nearest else {
            self.root = spot;
            return;
        };
        let bit = 1 << (hash ^ self.spots[nearest].hash).ilog2();
        let (mut node, mut above) = (self.root, None);
        while let Some(at) = node.as_fork() {
            let fork = &self.forks[at];
            if fork.bit < bit {
                break;
            }
            let side = fork.side(hash);
            above = Some((at, side));
            node = fork.sides[side];
        }
        let mut fork = Fork { bit, sides: [node; 2] };
        let side = fork.side(hash);
        fork.sides[side] = spot;
        let at = Node::fork(self.forks.len());
        self.forks.push(fork);
        self.hang(above, at);
    }

    /// Hangs `node` in the place of what is on that side of that fork, or at the top.
    #[inline]
    fn hang(&mut self, above: Option<(usize, usize)>, node: Node) {
        match above {
            None => self.root = node,
            Some((fork, side)) => self.forks[fork].sides[side] = node,
        }
    }

    /// Takes the spot with this hash out of the tree.
    #[inline]
    fn take_spot(&mut self, hash: u64) {
        let (mut node, mut above, mut last) = (self.root, None, None);
        while let Some(at) = node.as_fork() {
            let fork = &self.forks[at];
            let side = fork.side(hash);
            (above, last) = (last, Some((at, side)));
            node = fork.sides[side];
        }
        let left = last.map_or(Node::NONE, |(fork, side)| self.forks[fork].sides[1 - side]);
        self.hang(above, left);
    }

    pub(crate) fn remove(&mut self, place: Place) {
        let (Ok(at), Some(spot)) = (place.at, self.spot(place.hash)) else { return };
        match &mut self.spots[spot].keys {
            Keys::Many(run) if run.len() > 1 => self.shared.remove(run, at),
            _ => {
                self.take_spot(place.hash);
                self.spots[spot].keys = Keys::None;
            }
        }
    }
}

/// The entries at one spot.
enum Alike<'a, V> {
    One([(Eterm, V); 1]),
    Many(&'a [(Eterm, V)]),
}

impl<V> core::ops::Deref for Alike<'_, V> {
    type Target = [(Eterm, V)];
    fn deref(&self) -> &Self::Target {
        match self {
            Self::One(one) => one,
            Self::Many(all) => all,
        }
    }
}

/// Says which of two entries comes first.
pub(crate) trait Rank<T> {
    /// So many beside each other are put in order at once, which takes no more than a few looks at each.
    const AT_ONCE: usize = 1;

    /// Whether `right` comes before `left`. `None` if `walk` stops before that is known: it is asked again then.
    fn is_before<W: Walk>(&mut self, right: &T, left: &T, walk: &mut W) -> Option<bool>;

    /// Puts [`Rank::AT_ONCE`] in order, or fewer. Those of one rank stay as they came.
    fn sort(&mut self, _: &mut [T]) {}
}

/// In the exact order of the keys.
#[derive(Default)]
pub(crate) struct ByKey(Option<Box<Comparison>>);

impl<V> Rank<(Eterm, V)> for ByKey {
    #[inline]
    fn is_before<W: Walk>(&mut self, right: &(Eterm, V), left: &(Eterm, V), walk: &mut W) -> Option<bool> {
        Some(term::order_with(right.0, left.0, &mut self.0, walk)?.is_lt())
    }
}

/// Puts entries in order, by merges, a little at a time. Those of one rank stay as they came. They are in [`Runs`],
/// which can have those of others before them.
pub(crate) struct Sorting<R = ByKey> {
    /// In runs of `width`, each in order, which `to` gets by twos.
    from: Run,
    to: Run,
    width: usize,
    /// The two that are merged, and how far.
    start: usize,
    left: usize,
    right: usize,
    rank: R,
}

impl<R: Default> Sorting<R> {
    /// For `n` entries, all of which are to be pushed.
    pub(crate) fn new<T: Copy>(runs: &mut Runs<T>, n: usize) -> Self
    where
        R: Rank<T>,
    {
        let (mut from, mut to) = (runs.make(n), runs.make(n));
        // They change places after each pass: in the end all is in the first one.
        if n > R::AT_ONCE && ((n - 1) / R::AT_ONCE).ilog2().is_multiple_of(2) {
            (from, to) = (to, from);
        }
        Self { from, to, width: 0, start: 0, left: 0, right: 0, rank: R::default() }
    }
}

impl<R> Sorting<R> {
    /// Before the first [`Sorting::step`].
    #[inline]
    pub(crate) fn push<T: Copy>(&mut self, runs: &mut Runs<T>, entry: T) {
        runs.put(&mut self.from, entry);
    }

    /// Whether all is in order now; `None` if `walk` stops before the next entry has its place.
    pub(crate) fn step<T: Copy, W: Walk>(&mut self, runs: &mut Runs<T>, walk: &mut W) -> Option<bool>
    where
        R: Rank<T>,
    {
        const STRETCH: usize = 64;
        let all = self.from.len();
        if self.width == 0 {
            if R::AT_ONCE > 1 && self.left < all {
                let some = self.left..all.min(self.left + R::AT_ONCE);
                self.left = some.end;
                walk.words(4 * some.len());
                self.rank.sort(&mut runs.of_mut(&self.from)[some]);
                return Some(false);
            }
            self.begin(R::AT_ONCE);
        }
        if self.width >= all {
            return Some(true);
        }
        let middle = all.min(self.start + self.width);
        let end = all.min(middle + self.width);
        let (mut left, mut right) = (self.left, self.right);
        if left < middle && right < end {
            let (from, to) = runs.apart(&self.from, &self.to);
            let (from, to) = (&from[..end], to);
            let mut put = 0;
            while left < middle && right < end && put < STRETCH && (put == 0 || walk.more()) {
                let Some(is_before) = self.rank.is_before(&from[right], &from[left], walk) else { break };
                to[put].write(from[if is_before { right } else { left }]);
                right += usize::from(is_before);
                left += usize::from(!is_before);
                put += 1;
            }
            // SAFETY: they were.
            unsafe { self.to.grew(put) };
            (self.left, self.right) = (left, right);
            if put == 0 {
                return None;
            }
            walk.words(put);
        } else if left < middle || right < end {
            let (at, end) = if left < middle { (&mut self.left, middle) } else { (&mut self.right, end) };
            let some = *at..end.min(*at + STRETCH);
            *at = some.end;
            walk.words(some.len());
            runs.copy(&mut self.to, &self.from, some);
        } else if end < all {
            walk.words(1);
            (self.start, self.left, self.right) = (end, end, all.min(end + self.width));
        } else {
            walk.words(1);
            core::mem::swap(&mut self.from, &mut self.to);
            self.begin(2 * self.width);
        }
        Some(false)
    }

    fn begin(&mut self, width: usize) {
        self.to.clear();
        (self.width, self.start, self.left, self.right) = (width, 0, 0, width.min(self.from.len()));
    }

    /// What there is, once all is in order.
    pub(crate) fn sorted(&self) -> &Run {
        &self.from
    }

    /// The same, of which it is the end. All goes that was made after it.
    pub(crate) fn finish<T: Copy>(self, runs: &mut Runs<T>) -> Run {
        debug_assert!(!self.to.is_before(&self.from));
        runs.give_back(self.to);
        self.from
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::heap::{make_float, make_tuple, HeapFrag};
    use crate::scope::Free;

    /// Keys in no order, of which some are equal but not the same word, and 1 is not 1.0.
    fn keys(h: &mut HeapFrag) -> Vec<Eterm> {
        (0..200)
            .map(|i| {
                let n = Eterm::small(i * 37 % 60);
                match i % 3 {
                    0 => n,
                    1 => make_float(h, (i * 37 % 60) as f64),
                    _ => make_tuple(h, &[n, Eterm::NIL]),
                }
            })
            .collect()
    }

    #[test]
    fn a_table_by_keys_has_each_once_whatever_they_hash_to() {
        let mut h = HeapFrag::new();
        let keys = keys(&mut h);
        let spreads: [fn(u64) -> u64; 3] = [|_| 0, |hash| hash % 3, |hash| hash];
        for spread in spreads {
            let hash = |key: Eterm| spread(term::hash_term(key, 0));
            let mut table = Keyed::default();
            let mut model: Vec<(Eterm, usize)> = Vec::new();
            for (i, &key) in keys.iter().enumerate() {
                let had = model.iter().position(|&(other, _)| term::eq_exact(other, key));
                let place = table.find(key, None, 0, spread, &mut Free).unwrap();
                assert!(table.glimpse(key, hash(key)).is_none_or(|seen| seen == place));
                assert_eq!(table.get_mut(place).copied(), had.map(|at| model[at].1));
                if i % 5 == 4 {
                    table.remove(place);
                    had.map(|at| model.remove(at));
                } else {
                    assert_eq!(table.put(place, key, i), had.is_none());
                    match had {
                        Some(at) => model[at] = (key, i),
                        None => model.push((key, i)),
                    }
                }
            }
            for &key in &keys {
                let had = model.iter().find(|entry| term::eq_exact(entry.0, key));
                let place = table.find(key, None, 0, spread, &mut Free).unwrap();
                assert_eq!(table.get_mut(place).copied(), had.map(|entry| entry.1));
            }
        }
    }

    #[test]
    fn a_sort_by_merges_is_stable() {
        let mut h = HeapFrag::new();
        let keys = keys(&mut h);
        for n in [0, 1, 2, 3, 7, 64, 65, 200] {
            let mut expected: Vec<_> = keys[..n].iter().copied().zip(0..).collect();
            let mut runs = Runs::new();
            let mut sorting = Sorting::<ByKey>::new(&mut runs, n);
            expected.iter().for_each(|&entry: &(Eterm, usize)| sorting.push(&mut runs, entry));
            while !sorting.step(&mut runs, &mut Free).unwrap() {}
            expected.sort_by(|a, b| term::cmp_exact(a.0, b.0));
            let sorted = sorting.finish(&mut runs);
            assert_eq!(runs.of(&sorted), expected);
        }
    }
}
