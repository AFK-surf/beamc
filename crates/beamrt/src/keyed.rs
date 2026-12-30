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
    /// The spots before this one are of tables that this one is within.
    from: usize,
    len: usize,
    /// How far the look for a large key has got.
    seeking: Option<Box<Seeking>>,
}

/// What a table has to know again that another one was within.
pub(crate) struct Outer {
    root: Node,
    forks: usize,
    spots: usize,
    shared: Option<Run>,
    from: usize,
    len: usize,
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
        Self { root: Node::NONE, forks: Row::new(), spots: Row::new(), shared: Runs::new(), from: 0, len: 0, seeking: None }
    }
}

impl<V: Copy> Keyed<V> {
    #[cfg(test)]
    pub(crate) fn pieces(&self) -> usize {
        self.forks.pieces() + self.spots.pieces() + self.shared.pieces()
    }

    pub(crate) fn len(&self) -> usize {
        self.len
    }

    /// Begins another table, which is done with before this one goes on.
    pub(crate) fn nest(&mut self) -> Outer {
        let (forks, spots) = (self.forks.len(), self.spots.len());
        Outer {
            root: core::mem::replace(&mut self.root, Node::NONE),
            forks,
            spots,
            shared: self.shared.mark(),
            from: core::mem::replace(&mut self.from, spots),
            len: core::mem::take(&mut self.len),
        }
    }

    /// Goes on with the table before.
    pub(crate) fn unnest(&mut self, outer: Outer) {
        self.forks.truncate(outer.forks);
        self.spots.truncate(outer.spots);
        self.shared.back_to(outer.shared);
        (self.root, self.from, self.len) = (outer.root, outer.from, outer.len);
    }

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
            self.len += 1;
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
        self.len += usize::from(place.at.is_err());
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

    /// Takes the spot out of the tree to which `side` leads.
    #[inline]
    fn take_spot(&mut self, side: impl Fn(&Fork) -> usize) -> Option<usize> {
        if self.root == Node::NONE {
            return None;
        }
        let (mut node, mut above, mut last) = (self.root, None, None);
        while let Some(at) = node.as_fork() {
            let fork = &self.forks[at];
            let side = side(fork);
            (above, last) = (last, Some((at, side)));
            node = fork.sides[side];
        }
        let left = last.map_or(Node::NONE, |(fork, side)| self.forks[fork].sides[1 - side]);
        self.hang(above, left);
        Some(node.0 / 2)
    }

    pub(crate) fn remove(&mut self, place: Place) {
        let (Ok(at), Some(spot)) = (place.at, self.spot(place.hash)) else { return };
        match &mut self.spots[spot].keys {
            Keys::Many(run) if run.len() > 1 => self.shared.remove(run, at),
            _ => {
                self.take_spot(|fork| fork.side(place.hash));
                self.spots[spot].keys = Keys::None;
            }
        }
        self.len -= 1;
    }

    /// All entries, in no order.
    pub(crate) fn iter(&self) -> impl Iterator<Item = (Eterm, V)> + '_ {
        self.spots.iter_from(self.from).flat_map(|spot| {
            let (one, many) = match &spot.keys {
                &Keys::One(key, value) => (Some((key, value)), [].as_slice()),
                Keys::Many(run) => (None, self.shared.of(run)),
                Keys::None => (None, [].as_slice()),
            };
            one.into_iter().chain(many.iter().copied())
        })
    }

    pub(crate) fn first_hash(&self) -> Option<u64> {
        if self.root == Node::NONE {
            return None;
        }
        let mut node = self.root;
        while let Some(fork) = node.as_fork() {
            node = self.forks[fork].sides[0];
        }
        Some(self.spots[node.0 / 2].hash)
    }

    /// Takes those that hash to the least: the first of them, and all if there are more.
    pub(crate) fn pop_first(&mut self) -> Option<(u64, (Eterm, V), Option<Run>)> {
        let at = self.take_spot(|_| 0)?;
        let spot = &mut self.spots[at];
        let hash = spot.hash;
        let (first, all) = match core::mem::replace(&mut spot.keys, Keys::None) {
            Keys::One(key, value) => ((key, value), None),
            Keys::Many(run) => (self.shared.of(&run)[0], Some(run).filter(|run| run.len() > 1)),
            Keys::None => return None,
        };
        self.len -= all.as_ref().map_or(1, Run::len);
        Some((hash, first, all))
    }

    /// Those of [`Keyed::pop_first`].
    pub(crate) fn all_of(&self, run: &Run) -> &[(Eterm, V)] {
        self.shared.of(run)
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

/// Puts entries in the exact order of their keys, by merges, a little at a time. They are in [`Runs`], which can
/// have those of other tables before them.
pub(crate) struct Sorting {
    /// In runs of `width`, each in order, which `to` gets by twos.
    from: Run,
    to: Run,
    width: usize,
    /// The two that are merged, and how far.
    start: usize,
    left: usize,
    right: usize,
    open: Option<Box<Comparison>>,
}

impl Sorting {
    /// For `n` entries, all of which are to be pushed.
    pub(crate) fn new<V: Copy>(runs: &mut Runs<(Eterm, V)>, n: usize) -> Self {
        let (mut from, mut to) = (runs.make(n), runs.make(n));
        // They change places after each pass: in the end all is in the first one.
        if n > 1 && (n - 1).ilog2() % 2 == 0 {
            (from, to) = (to, from);
        }
        Self { from, to, width: 0, start: 0, left: 0, right: 0, open: None }
    }

    /// Before the first [`Sorting::step`].
    pub(crate) fn push<V: Copy>(&mut self, runs: &mut Runs<(Eterm, V)>, key: Eterm, value: V) {
        runs.put(&mut self.from, (key, value));
    }

    /// Whether all is in order now; `None` if `walk` stops before the next entry has its place.
    pub(crate) fn step<V: Copy, W: Walk>(&mut self, runs: &mut Runs<(Eterm, V)>, walk: &mut W) -> Option<bool> {
        const COPIED: usize = 64;
        let all = self.from.len();
        if self.width == 0 {
            self.begin(1);
        }
        if self.width >= all {
            return Some(true);
        }
        let middle = all.min(self.start + self.width);
        let end = all.min(middle + self.width);
        if self.left < middle && self.right < end {
            let from = runs.of(&self.from);
            let (left, right) = (from[self.left], from[self.right]);
            if term::order_with(right.0, left.0, &mut self.open, walk)?.is_lt() {
                runs.put(&mut self.to, right);
                self.right += 1;
            } else {
                runs.put(&mut self.to, left);
                self.left += 1;
            }
        } else if self.left < middle || self.right < end {
            let (at, end) = if self.left < middle { (&mut self.left, middle) } else { (&mut self.right, end) };
            let some = *at..end.min(*at + COPIED);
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
    pub(crate) fn finish<V: Copy>(self, runs: &mut Runs<(Eterm, V)>) -> Run {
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
                assert_eq!(table.len(), model.len());
            }
            model.sort_by(|a, b| hash(a.0).cmp(&hash(b.0)).then_with(|| term::cmp_exact(a.0, b.0)));
            let mut all: Vec<_> = table.iter().collect();
            all.sort_by_key(|entry| model.iter().position(|other| other == entry));
            assert_eq!(all, model);
            let mut left = model.as_slice();
            while let Some((hash_of_all, first, all)) = table.pop_first() {
                let n = all.as_ref().map_or(1, Run::len);
                assert!(all.is_none_or(|all| n > 1 && *table.all_of(&all) == left[..n]));
                assert_eq!((hash_of_all, first), (hash(left[0].0), left[0]));
                left = &left[n..];
                assert_eq!((table.len(), table.first_hash()), (left.len(), left.first().map(|next| hash(next.0))));
            }
            assert!(left.is_empty());
        }
    }

    #[test]
    fn a_sort_by_merges_is_stable() {
        let mut h = HeapFrag::new();
        let keys = keys(&mut h);
        for n in [0, 1, 2, 3, 7, 64, 65, 200] {
            let mut expected: Vec<_> = keys[..n].iter().copied().zip(0..).collect();
            let mut runs = Runs::new();
            let mut sorting = Sorting::new(&mut runs, n);
            expected.iter().for_each(|&(key, i): &(Eterm, usize)| sorting.push(&mut runs, key, i));
            while !sorting.step(&mut runs, &mut Free).unwrap() {}
            expected.sort_by(|a, b| term::cmp_exact(a.0, b.0));
            let sorted = sorting.finish(&mut runs);
            assert_eq!(runs.of(&sorted), expected);
        }
    }
}
