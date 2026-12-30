//! Values by their keys, for a builtin that makes a table of terms of its own.

use crate::scope::Walk;
use crate::term::{self, Comparison, Eterm, Hashing};
use std::cmp::Ordering;
use std::collections::BTreeMap;

/// In the order of what the keys hash to, and where that is the same in the exact order of the keys.
///
/// Only [`Keyed::find`] goes through keys, and it changes no entry: so it can stop at a large one.
pub(crate) struct Keyed<V> {
    spots: BTreeMap<u64, Spot<V>>,
    len: usize,
    /// How far the look for a large key has got.
    seeking: Option<Box<Seeking>>,
}

enum Seeking {
    Hash(Hashing),
    /// It is or belongs from `low` up to `high` among those of its hash, and is compared with the one in the middle.
    Among { hash: u64, low: usize, high: usize, open: Option<Comparison> },
}

impl Seeking {
    fn among(hash: u64, all: usize) -> Self {
        Self::Among { hash, low: 0, high: all, open: None }
    }
}

enum Spot<V> {
    One(Eterm, V),
    Many(Vec<(Eterm, V)>),
}

/// Where a key is, or where it belongs if it is not there. Good until the table is changed.
#[derive(Clone, Copy, PartialEq, Debug)]
pub(crate) struct Place {
    hash: u64,
    at: Result<usize, usize>,
}

/// The keys at one spot, if there are any.
struct Keys<'a, V>(Option<&'a Spot<V>>);

impl<V> Keys<'_, V> {
    fn len(&self) -> usize {
        match self.0 {
            None => 0,
            Some(Spot::One(..)) => 1,
            Some(Spot::Many(all)) => all.len(),
        }
    }

    fn key(&self, at: usize) -> Eterm {
        match self.0 {
            Some(Spot::Many(all)) => all[at].0,
            Some(Spot::One(key, _)) => *key,
            None => unreachable!("there is no key here"),
        }
    }
}

impl<V> Default for Keyed<V> {
    fn default() -> Self {
        Self { spots: BTreeMap::new(), len: 0, seeking: None }
    }
}

impl<V> Keyed<V> {
    pub(crate) fn len(&self) -> usize {
        self.len
    }

    /// Where `key` is, which has this `hash`, if a quick look settles it.
    #[inline]
    pub(crate) fn glimpse(&self, key: Eterm, hash: u64) -> Option<Place> {
        let at = match self.spots.get(&hash) {
            None => Err(0),
            Some(Spot::One(other, _)) => match term::order_at_a_look(*other, key, true)? {
                Ordering::Less => Err(1),
                Ordering::Equal => Ok(0),
                Ordering::Greater => Err(0),
            },
            Some(Spot::Many(_)) => return None,
        };
        Some(Place { hash, at })
    }

    /// Where `key` is, if [`Keyed::glimpse`] does not say. Without a `hash` it is what `spread` makes of
    /// [`term::hash_term`] with this `seed`. `None` if `walk` stops before that is known: it is then asked for the
    /// same key again.
    pub(crate) fn find<W: Walk>(&mut self, key: Eterm, hash: Option<u64>, seed: u64, spread: fn(u64) -> u64, walk: &mut W) -> Option<Place> {
        let seeking = match (self.seeking.take(), hash) {
            (Some(seeking), _) => *seeking,
            (None, Some(hash)) => Seeking::among(hash, self.at(hash).len()),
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
                    seeking = Seeking::among(hash, self.at(hash).len());
                }
                Seeking::Among { hash, low, high, open } => {
                    if low == high {
                        break Some(Place { hash: *hash, at: Err(*low) });
                    }
                    let middle = (*low + *high) / 2;
                    let other = self.at(*hash).key(middle);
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

    fn at(&self, hash: u64) -> Keys<'_, V> {
        Keys(self.spots.get(&hash))
    }

    pub(crate) fn get_mut(&mut self, place: Place) -> Option<&mut V> {
        let at = place.at.ok()?;
        match self.spots.get_mut(&place.hash)? {
            Spot::One(_, value) => Some(value),
            Spot::Many(all) => all.get_mut(at).map(|(_, value)| value),
        }
    }

    /// Whether `key` was not there.
    pub(crate) fn put(&mut self, place: Place, key: Eterm, value: V) -> bool {
        use std::collections::btree_map::Entry;
        let spot = match self.spots.entry(place.hash) {
            Entry::Vacant(spot) => {
                spot.insert(Spot::One(key, value));
                self.len += 1;
                return true;
            }
            Entry::Occupied(spot) => spot.into_mut(),
        };
        match (spot, place.at) {
            (Spot::One(had, old), Ok(_)) => (*had, *old) = (key, value),
            (Spot::Many(all), Ok(at)) => all[at] = (key, value),
            (Spot::Many(all), Err(at)) => {
                crate::scope::crowd(all.len());
                all.insert(at, (key, value));
            }
            (spot, Err(at)) => {
                if let Spot::One(had, old) = core::mem::replace(spot, Spot::Many(Vec::with_capacity(2))) {
                    let Spot::Many(all) = spot else { unreachable!() };
                    all.push((had, old));
                    all.insert(at, (key, value));
                }
            }
        }
        self.len += usize::from(place.at.is_err());
        place.at.is_err()
    }

    pub(crate) fn remove(&mut self, place: Place) {
        let Ok(at) = place.at else { return };
        match self.spots.get_mut(&place.hash) {
            Some(Spot::Many(all)) if all.len() > 1 => drop(all.remove(at)),
            Some(_) => drop(self.spots.remove(&place.hash)),
            None => return,
        }
        self.len -= 1;
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = (Eterm, &V)> {
        self.spots.values().flat_map(|spot| {
            let (one, many) = match spot {
                Spot::One(key, value) => (Some((*key, value)), [].as_slice()),
                Spot::Many(all) => (None, all.as_slice()),
            };
            one.into_iter().chain(many.iter().map(|(key, value)| (*key, value)))
        })
    }

    pub(crate) fn first_hash(&self) -> Option<u64> {
        self.spots.first_key_value().map(|(&hash, _)| hash)
    }

    /// Takes those that hash to the least: the first of them, and all if there are more.
    pub(crate) fn pop_first(&mut self) -> Option<(u64, (Eterm, V), Vec<(Eterm, V)>)>
    where
        V: Copy,
    {
        let (hash, spot) = self.spots.pop_first()?;
        let (first, all) = match spot {
            Spot::One(key, value) => ((key, value), Vec::new()),
            Spot::Many(all) => (all[0], if all.len() > 1 { all } else { Vec::new() }),
        };
        self.len -= all.len().max(1);
        Some((hash, first, all))
    }
}

/// Puts entries in the exact order of their keys, by merges, a little at a time.
pub(crate) struct Sorting<V> {
    /// In runs of `width`, each in order, which `to` gets by twos.
    from: Vec<(Eterm, V)>,
    to: Vec<(Eterm, V)>,
    width: usize,
    /// The two that are merged, and how far.
    start: usize,
    left: usize,
    right: usize,
    open: Option<Comparison>,
}

impl<V: Copy> Sorting<V> {
    pub(crate) fn new() -> Self {
        Self::of(Vec::new())
    }

    pub(crate) fn of(entries: Vec<(Eterm, V)>) -> Self {
        Self { from: entries, to: Vec::new(), width: 0, start: 0, left: 0, right: 0, open: None }
    }

    /// Before the first [`Sorting::step`].
    pub(crate) fn push(&mut self, key: Eterm, value: V) {
        self.from.push((key, value));
    }

    /// Whether all is in order now; `None` if `walk` stops before the next entry has its place.
    pub(crate) fn step<W: Walk>(&mut self, walk: &mut W) -> Option<bool> {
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
            let (left, right) = (self.from[self.left], self.from[self.right]);
            if term::order_with(right.0, left.0, &mut self.open, walk)?.is_lt() {
                self.to.push(right);
                self.right += 1;
            } else {
                self.to.push(left);
                self.left += 1;
            }
        } else if self.left < middle {
            let some = self.left..middle.min(self.left + COPIED);
            self.left = some.end;
            walk.words(some.len());
            self.to.extend_from_slice(&self.from[some]);
        } else if self.right < end {
            let some = self.right..end.min(self.right + COPIED);
            self.right = some.end;
            walk.words(some.len());
            self.to.extend_from_slice(&self.from[some]);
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
    pub(crate) fn finish(&mut self) -> std::vec::IntoIter<(Eterm, V)> {
        core::mem::take(&mut self.from).into_iter()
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
            assert!(table.iter().map(|(key, &value)| (key, value)).eq(model.iter().copied()));
            let mut left = model.as_slice();
            while let Some((hash_of_all, first, all)) = table.pop_first() {
                let n = all.len().max(1);
                assert!(all.is_empty() || all == left[..n]);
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
            let mut sorting = Sorting::new();
            expected.iter().for_each(|&(key, i): &(Eterm, usize)| sorting.push(key, i));
            while !sorting.step(&mut Free).unwrap() {}
            expected.sort_by(|a, b| term::cmp_exact(a.0, b.0));
            assert!(sorting.finish().eq(expected), "{n}");
        }
    }
}
