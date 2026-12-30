//! What a process does with maps. A quick look at the keys is enough for most, and is all there is then.
//!
//! Where it is not, the place of a key is looked for first, a turn at a time ([`Locating`]), and only once that is
//! known the map is read or changed, with no key gone through again. What puts keys in order or has to hash all of
//! them is given to a [`Building`]. Of more than one key each is done with before the next: a turn that is over
//! leaves the map so far, and how many keys it has.

use super::*;
use crate::bif::{charge, set_trap, take_trap, Exc, BIF_MAP_KEYS};
use crate::process::Process;
use crate::scope::PER_RED;
use crate::term::{equal_with, order_with, Comparison, Hashing, Turn};

/// The value of `k` in `m`, if it has that.
#[inline]
pub(crate) fn find(p: &mut Process, m: Eterm, k: Eterm) -> Result<Option<Eterm>, Exc> {
    let mut glance = Glance::new();
    match look_up(&mut glance, m, k) {
        Some(value) => Ok(value),
        None => Ok(change(p, glance, m, k, What::Find)?.map(|(value, _)| value)),
    }
}

/// `M#{K => V}`, or with `exact` `M#{K := V}`, which is none if `K` is absent.
pub(crate) fn update(p: &mut Process, m: Eterm, k: Eterm, v: Eterm, exact: bool) -> Result<Option<Eterm>, Exc> {
    let mut glance = Glance::new();
    match put_one(p, &mut glance, m, k, v, exact) {
        Some(updated) => Ok(updated),
        None => Ok(change(p, glance, m, k, What::Put(v, exact))?.map(|(_, map)| map)),
    }
}

/// The value of `k` in `m`, and `m` without it.
pub(crate) fn take(p: &mut Process, m: Eterm, k: Eterm) -> Result<Option<(Eterm, Eterm)>, Exc> {
    let mut glance = Glance::new();
    match take_one(p, &mut glance, m, k) {
        Some(taken) => Ok(taken),
        None => change(p, glance, m, k, What::Take),
    }
}

/// Gives `found` the values of the `n` keys of `m`, by their numbers, or returns the first that is absent.
#[inline]
pub(crate) fn get_all(
    p: &mut Process,
    m: Eterm,
    n: usize,
    key: impl Fn(&Process, usize) -> Eterm,
    mut found: impl FnMut(usize, Eterm),
) -> Result<Option<Eterm>, Exc> {
    let mut glance = Glance::new();
    let flat = flat_parts(m);
    for i in 0..n {
        let k = key(p, i);
        let value = match flat {
            Some((keys, values)) => glance.index(keys, k).map(|at| at.map(|at| Eterm(values[at]))),
            None => look_up_in_tree(&mut glance, m, k),
        };
        match value {
            Some(Some(value)) => found(i, value),
            Some(None) => return Ok(Some(k)),
            None => return get_rest(p, glance, m, i..n, &key, &mut found),
        }
    }
    Ok(None)
}

#[cold]
#[inline(never)]
fn get_rest(
    p: &mut Process,
    glance: Glance,
    m: Eterm,
    keys: core::ops::Range<usize>,
    key: &dyn Fn(&Process, usize) -> Eterm,
    found: &mut dyn FnMut(usize, Eterm),
) -> Result<Option<Eterm>, Exc> {
    let mut editing = Editing::go_on(p, m, glance);
    for i in keys.start + editing.values.len()..keys.end {
        let k = key(p, i);
        let value = editing.next(p, k, What::Find, |_, glance, m| Some(look_up(glance, m, k)?.map(|value| (value, m))));
        match value {
            Some(Some((value, _))) => editing.values.push(value),
            Some(None) => return Ok(Some(k)),
            None => return Err(set_trap(p, BIF_MAP_KEYS, editing)),
        }
    }
    for (i, &value) in keys.zip(&editing.values) {
        found(i, value);
    }
    Ok(None)
}

/// Applies an update of a map in the order of `pairs`. With `exact` it returns the first key that is absent.
pub(crate) fn put_all(p: &mut Process, m: Eterm, pairs: &[(Eterm, Eterm)], exact: bool) -> Result<Result<Eterm, Eterm>, Exc> {
    if p.trap.is_some() {
        return put_rest(p, Glance::new(), m, 0, pairs, exact);
    }
    let mut glance = Glance::new();
    let (mut map, mut done) = (m, 0);
    if flat_parts(m).is_some() {
        match put_many_flat(p, &mut glance, m, pairs, exact) {
            Some(Ok(some)) => (map, done) = some,
            Some(Err(key)) => return Ok(Err(key)),
            None => return put_rest(p, glance, m, 0, pairs, exact),
        }
    }
    for &(key, value) in &pairs[done..] {
        match put_one(p, &mut glance, map, key, value, exact) {
            Some(Some(more)) => map = more,
            Some(None) => return Ok(Err(key)),
            None => return put_rest(p, glance, map, done, pairs, exact),
        }
        done += 1;
    }
    Ok(Ok(map))
}

#[cold]
#[inline(never)]
fn put_rest(p: &mut Process, glance: Glance, map: Eterm, done: usize, pairs: &[(Eterm, Eterm)], exact: bool) -> Result<Result<Eterm, Eterm>, Exc> {
    let mut editing = Editing::go_on(p, map, glance);
    editing.done = editing.done.max(done);
    while let Some(&(key, value)) = pairs.get(editing.done) {
        let put = editing.next(p, key, What::Put(value, exact), |p, glance, m| {
            Some(put_one(p, glance, m, key, value, exact)?.map(|map| (Eterm::NIL, map)))
        });
        match put {
            Some(Some((_, map))) => editing.map = map,
            Some(None) => return Ok(Err(key)),
            None => return Err(set_trap(p, BIF_MAP_KEYS, editing)),
        }
        editing.done += 1;
    }
    Ok(Ok(editing.map))
}

/// What is done with a key.
#[derive(Clone, Copy)]
enum What {
    Find,
    /// Puts a value, or with `true` only in the place of another one.
    Put(Eterm, bool),
    Take,
}

/// The value the key had and the map there is after it, or nothing if the key is absent. What is not asked for is `[]`
/// or the map as it was.
type Done = Option<(Eterm, Eterm)>;

/// What is done with a large key, or with one of many.
#[cold]
#[inline(never)]
fn change(p: &mut Process, glance: Glance, m: Eterm, k: Eterm, what: What) -> Result<Done, Exc> {
    let mut editing = Editing::go_on(p, m, glance);
    match editing.step(p, k, what) {
        Some(done) => Ok(done),
        None => Err(set_trap(p, BIF_MAP_KEYS, editing)),
    }
}

/// Something with some keys that has gone some way.
struct Editing {
    /// The map so far.
    map: Eterm,
    /// So many keys were put.
    done: usize,
    /// The values that were found.
    values: Vec<Eterm>,
    /// How far the next key has got.
    step: Option<Step>,
}

enum Step {
    Locating(Locating),
    /// The map there will be, of which the key had this value.
    Building(Box<Building>, Eterm),
}

impl Editing {
    /// Goes on where the turn before was over, or begins, after a `glance`.
    fn go_on(p: &mut Process, map: Eterm, glance: Glance) -> Self {
        charge(p, (glance.gone() / PER_RED) as i64);
        take_trap::<Self>(p, BIF_MAP_KEYS).map_or_else(|| Self { map, done: 0, values: Vec::new(), step: None }, |editing| *editing)
    }

    /// The next of many keys, by a `quick` look if that is enough; `None` if the turn is over before it is done with.
    fn next(&mut self, p: &mut Process, k: Eterm, what: What, quick: impl Fn(&mut Process, &mut Glance, Eterm) -> Option<Done>) -> Option<Done> {
        if self.step.is_none() {
            if p.ctx.reds_left <= 0 {
                return None;
            }
            let mut glance = Glance::new();
            let done = quick(p, &mut glance, self.map);
            charge(p, 1 + (glance.gone() / PER_RED) as i64);
            if done.is_some() {
                return done;
            }
        }
        self.step(p, k, what)
    }

    fn step(&mut self, p: &mut Process, k: Eterm, what: What) -> Option<Done> {
        let m = self.map;
        let mut step = match self.step.take() {
            Some(step) => step,
            None => match what {
                What::Put(v, false) if !is_searched(m) => Step::Building(Building::with(m, k, v), Eterm::NIL),
                _ => Step::Locating(Locating::new(m, k, matches!(what, What::Put(_, false)))),
            },
        };
        loop {
            step = match step {
                Step::Building(mut building, value) => match building.go_on(p) {
                    // (What is not a list is always proper.)
                    Ok(Some(map)) => return Some(Some((value, map))),
                    _ => {
                        self.step = Some(Step::Building(building, value));
                        return None;
                    }
                },
                Step::Locating(mut locating) => {
                    let Some(mut known) = locating.go_on(&mut Turn::new(p)) else {
                        self.step = Some(Step::Locating(locating));
                        return None;
                    };
                    let there = known.at.and_then(|at| locating.entry(at));
                    match (what, there) {
                        (What::Find, there) => return Some(there.map(|(_, value)| (value, m))),
                        (What::Take | What::Put(_, true), None) => return Some(None),
                        (What::Take, Some((there, value))) => {
                            let is_small_after = is_hamt(m) && size(m) - 1 <= FLAT_MAX;
                            if is_searched(m) && !is_small_after {
                                return take_one(p, &mut known, m, k);
                            }
                            Step::Building(Building::without(m, there), value)
                        }
                        (What::Put(v, exact), _) => {
                            let is_tree_after = !is_hamt(m) && there.is_none() && size(m) == FLAT_MAX;
                            if is_searched(m) && !is_tree_after {
                                return Some(put_one(p, &mut known, m, k, v, exact)?.map(|map| (Eterm::NIL, map)));
                            }
                            Step::Building(Building::with(m, k, v), Eterm::NIL)
                        }
                    }
                }
            }
        }
    }
}

/// Whether `m` is a map as they are made at run time, which are changed at one place. A literal need not be in order,
/// or may be large and no tree, and a node of a tree is no map but for some that debug.
fn is_searched(m: Eterm) -> bool {
    match flat_parts(m) {
        Some((keys, _)) => keys.len() <= FLAT_MAX && has_ordered_flat_parts(m),
        None => is_hamt(m),
    }
}

/// Where a key is, once that is known.
struct Known {
    hash: u64,
    at: Option<usize>,
    /// Before how many keys of a flat map it belongs, if it is not there.
    place: usize,
    /// The hash of the key that is in its place.
    there: u64,
}

impl Knows for Known {
    fn hash(&mut self, _: Eterm) -> Option<u64> {
        Some(self.hash)
    }
    fn hash_there(&mut self, _: Eterm) -> Option<u64> {
        Some(self.there)
    }
    fn index(&mut self, _: &[u64], _: Eterm) -> Option<Option<usize>> {
        Some(self.at)
    }
    fn among(&mut self, _: &[[u64; 2]], _: Eterm) -> Option<Option<usize>> {
        Some(self.at)
    }
    fn is_there(&mut self, _: Eterm, _: Eterm) -> Option<bool> {
        Some(self.at.is_some())
    }
    fn place(&mut self, _: &[u64], _: Eterm) -> Option<usize> {
        Some(self.place)
    }
    fn takes(&mut self, _: usize) -> bool {
        true
    }
    // (With the place nobody asks for these.)
    fn equal(&mut self, _: Eterm, _: Eterm) -> Option<bool> {
        None
    }
    fn order(&mut self, _: Eterm, _: Eterm) -> Option<Ordering> {
        None
    }
}

/// A look for the place of a key in a map.
struct Locating {
    map: Eterm,
    key: Eterm,
    /// Whether it is to be put there if it is absent.
    put: bool,
    entries: Among,
    stage: Stage,
    known: Known,
}

/// The entries that can have the key.
enum Among {
    Flat(&'static [u64], &'static [u64]),
    Tree(Place),
}

enum Stage {
    Hash(Box<Hashing>),
    /// Whether it is this one.
    At(usize, Option<Box<Comparison>>),
    /// It belongs after so many and before so many, and is compared with the one in the middle.
    Between(usize, usize, Option<Box<Comparison>>),
    There(Box<Hashing>),
}

impl Locating {
    fn new(map: Eterm, key: Eterm, put: bool) -> Self {
        let (entries, stage) = match flat_parts(map) {
            Some((keys, values)) => (Among::Flat(keys, values), Stage::At(0, None)),
            None => (Among::Tree(Place::Bucket(&[])), Stage::Hash(Box::new(Hashing::of(key, KEY_SEED)))),
        };
        Self { map, key, put, entries, stage, known: Known { hash: 0, at: None, place: 0, there: 0 } }
    }

    fn entry(&self, i: usize) -> Option<(Eterm, Eterm)> {
        match &self.entries {
            Among::Flat(keys, values) => Some((Eterm(*keys.get(i)?), Eterm(*values.get(i)?))),
            Among::Tree(place) => place.get(i),
        }
    }

    /// `None` if `walk` stops before the place is known: the next one goes on from there.
    fn go_on<W: Walk>(&mut self, walk: &mut W) -> Option<Known> {
        while walk.more() {
            match &mut self.stage {
                Stage::Hash(hashing) => {
                    self.known.hash = hashing.finish(walk)?;
                    self.entries = Among::Tree(place_of(self.map, self.known.hash));
                    self.stage = Stage::At(0, None);
                }
                Stage::At(at, open) => {
                    let i = *at;
                    let other = match &self.entries {
                        Among::Flat(keys, _) => keys.get(i).map(|&key| Eterm(key)),
                        Among::Tree(place) => place.get(i).map(|(key, _)| key),
                    };
                    let Some(other) = other else {
                        match &self.entries {
                            Among::Flat(keys, _) if self.put && keys.len() < FLAT_MAX => self.stage = Stage::Between(0, keys.len(), None),
                            Among::Tree(Place::Leaf(leaf)) if self.put => self.stage = Stage::There(Box::new(Hashing::of(leaf.head(), KEY_SEED))),
                            _ => return Some(self.is_known()),
                        }
                        continue;
                    };
                    if equal_with(other, self.key, open, walk)? {
                        self.known.at = Some(i);
                        return Some(self.is_known());
                    }
                    self.stage = Stage::At(i + 1, None);
                }
                Stage::Between(low, high, open) => {
                    let Among::Flat(keys, _) = &self.entries else { return None };
                    if low == high {
                        self.known.place = *low;
                        return Some(self.is_known());
                    }
                    let middle = (*low + *high) / 2;
                    if order_with(Eterm(keys[middle]), self.key, open, walk)?.is_lt() {
                        *low = middle + 1;
                    } else {
                        *high = middle;
                    }
                }
                Stage::There(hashing) => {
                    self.known.there = hashing.finish(walk)?;
                    return Some(self.is_known());
                }
            }
        }
        None
    }

    fn is_known(&self) -> Known {
        Known { ..self.known }
    }
}

/// Where the entries of a map come from.
pub(crate) enum MapInput {
    List(Eterm),
    /// A list of keys and the value of them all.
    Keys(Eterm, Eterm),
    Merge(Box<[Entries; 2]>),
    /// The entries of a map without one that has this key, and one more.
    Changed(Entries, Option<Eterm>, Option<(Eterm, Eterm)>),
}

impl MapInput {
    fn next(&mut self) -> Result<Option<(Eterm, Eterm)>, Exc> {
        match self {
            Self::List(list) => {
                if list.is_nil() {
                    return Ok(None);
                }
                if !list.is_cons() {
                    return Err(Exc::badarg());
                }
                let item = list.head();
                if !item.is_tuple() || item.header() != term::TUPLE_2_HEADER {
                    return Err(Exc::badarg());
                }
                *list = list.tail();
                Ok(Some((item.word_term(0), item.word_term(1))))
            }
            Self::Keys(list, value) => {
                if list.is_nil() {
                    return Ok(None);
                }
                if !list.is_cons() {
                    return Err(Exc::badarg());
                }
                let key = list.head();
                *list = list.tail();
                Ok(Some((key, *value)))
            }
            Self::Merge(cursors) => Ok(cursors[0].next().or_else(|| cursors[1].next())),
            Self::Changed(entries, without, more) => {
                let mut next = entries.next();
                // (No other key is the same word.)
                if without.is_some() && next.map(|(key, _)| key) == *without {
                    *without = None;
                    next = entries.next();
                }
                Ok(next.or_else(|| more.take()))
            }
        }
    }
}

/// A map that is made of entries of which later ones replace those before.
pub(crate) struct Building {
    source: MapInput,
    /// What the source gave last, if the turn was over before its key had its place.
    given: Option<(Eterm, Eterm)>,
    builder: MapBuilder,
}

impl Building {
    pub(crate) fn new(source: MapInput) -> Self {
        Self { source, given: None, builder: MapBuilder::default() }
    }

    fn with(m: Eterm, k: Eterm, v: Eterm) -> Box<Self> {
        Box::new(Self::new(MapInput::Changed(Entries::new(m), None, Some((k, v)))))
    }

    fn without(m: Eterm, key: Eterm) -> Box<Self> {
        Box::new(Self::new(MapInput::Changed(Entries::new(m), Some(key), None)))
    }

    /// The map; `None` if the turn is over before that is made.
    pub(crate) fn go_on(&mut self, p: &mut Process) -> Result<Option<Eterm>, Exc> {
        while let Some((key, value)) = self.given.take().map_or_else(|| self.source.next(), |given| Ok(Some(given)))? {
            let mut room = term::A_LOOK;
            if self.builder.insert_at_a_look(key, value, &mut room).is_none() && self.builder.insert(key, value, &mut Turn::new(p)).is_none() {
                self.given = Some((key, value));
                return Ok(None);
            }
            charge(p, 1 + ((term::A_LOOK - room) / PER_RED) as i64);
            if p.ctx.reds_left <= 0 {
                return Ok(None);
            }
        }
        let budget = p.ctx.reds_left.max(1) as usize;
        let (work, map) = self.builder.step(p, budget);
        charge(p, work as i64);
        Ok(map)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A large literal map is given a key that it has and then ones that it has not, in as small turns as there can be.
    #[test]
    fn a_large_literal_is_updated_in_turns_like_a_map_made_at_run_time() {
        let mut p = Process::new(1, crate::process::Entry::Rust(None), crate::process::MIN_HEAP_SIZE, crate::asm_ctx::alloc_stack(64 * 1024));
        let large = |p: &mut Process, i: i64| {
            let words: Vec<_> = (0..500).map(|at| Eterm::small(if at == 499 { i } else { at })).collect();
            crate::heap::make_tuple(p, &words)
        };
        let entries: Vec<_> = (0..300)
            .map(|i| (if i % 3 == 0 { large(&mut p, i) } else { Eterm::small(i) }, Eterm::small(-i)))
            .collect();
        let literal = leak_literal_flat(&mut p, &entries);
        let runtime = from_pairs(&mut p, &entries);
        // (The first one is there twice, and so is one that is not in the map.)
        let there = [large(&mut p, 297), Eterm::small(1), large(&mut p, 297)];
        let new = [large(&mut p, 1000), Eterm::small(1001), large(&mut p, 1000)];
        let with_values = |keys: &[Eterm]| -> Vec<_> { keys.iter().zip(5000..).map(|(&key, value)| (key, Eterm::small(value))).collect() };
        for keys in [there.to_vec(), new.to_vec(), [there, new].concat(), [new, there].concat()] {
            let pairs = with_values(&keys);
            let defined = pairs.iter().fold(runtime, |map, &(key, value)| crate::map::put(&mut p, map, key, value));
            for reds in [1, 50, 4000] {
                for exact in [false, true] {
                    let mut turns = 0;
                    let put = loop {
                        p.ctx.reds_left = reds;
                        turns += 1;
                        match put_all(&mut p, literal, &pairs, exact) {
                            Err(e) if e.is_trap() => assert!(p.ctx.reds_left > -200, "{} in a turn", reds - p.ctx.reds_left),
                            Err(_) => panic!("refused"),
                            Ok(put) => break put,
                        }
                    };
                    assert!(turns > 1 || reds > 50, "{turns}");
                    match pairs.iter().find(|pair| exact && crate::map::get(runtime, pair.0).is_none()) {
                        Some(&(absent, _)) => assert_eq!(put.unwrap_err(), absent),
                        None => {
                            let put = put.unwrap();
                            assert!(size(put) == size(defined) && term::eq_exact(put, defined));
                        }
                    }
                }
            }
            // One by one.
            let mut map = literal;
            for &(key, value) in &pairs {
                map = loop {
                    p.ctx.reds_left = 1;
                    match update(&mut p, map, key, value, false) {
                        Err(e) if e.is_trap() => {}
                        Err(_) => panic!("refused"),
                        Ok(put) => break put.unwrap(),
                    }
                };
            }
            assert!(term::eq_exact(map, defined));
        }
    }
}
