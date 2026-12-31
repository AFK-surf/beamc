//! What a process does with maps. A quick look at the keys is enough for most, and is all there is then.
//!
//! Where it is not, the place of a key is looked for first, a turn at a time ([`Locating`]), and only once that is
//! known the map is read or changed, with no key gone through again. What puts keys in order or has to hash all of
//! them is given to a [`Building`]. Of more than one key each is done with before the next: a turn that is over
//! leaves the map so far, and how many keys it has. The next turn goes on from there, without another quick look.

use super::*;
use crate::bif::{budget_chunk, charge, set_trap, take_trap, Exc, BIF_MAP_KEYS};
use crate::process::Process;
use crate::scope::{Paced, PER_RED};
use crate::term::{equal_with, order_with, Comparison, Hashing, Turn};
use core::mem::MaybeUninit;

/// The value of `k` in `m`, if it has that.
#[inline]
pub(crate) fn find(p: &mut Process, m: Eterm, k: Eterm) -> Result<Option<Eterm>, Exc> {
    let mut glance = Glance::new();
    if p.trap.is_none() {
        if let Some(value) = look_up(&mut glance, m, k) {
            glance.settle(p);
            return Ok(value);
        }
    }
    Ok(change(p, glance, m, k, What::Find)?.map(|(value, _)| value))
}

/// `M#{K => V}`, or with `exact` `M#{K := V}`, which is none if `K` is absent.
#[inline]
pub(crate) fn update(p: &mut Process, m: Eterm, k: Eterm, v: Eterm, exact: bool) -> Result<Option<Eterm>, Exc> {
    let mut glance = Glance::new();
    if p.trap.is_none() {
        if let Some(updated) = put_one(p, &mut glance, m, k, v, exact) {
            glance.settle(p);
            return Ok(updated);
        }
    }
    Ok(change(p, glance, m, k, What::Put(v, exact))?.map(|(_, map)| map))
}

/// The value of `k` in `m`, and `m` without it.
pub(crate) fn take(p: &mut Process, m: Eterm, k: Eterm) -> Result<Option<(Eterm, Eterm)>, Exc> {
    let mut glance = Glance::new();
    if p.trap.is_none() {
        if let Some(taken) = take_one(p, &mut glance, m, k) {
            glance.settle(p);
            return Ok(taken);
        }
    }
    change(p, glance, m, k, What::Take)
}

/// Writes the values of the `n` keys of `m` into `values`, by their numbers, or returns the first that is absent. With no
/// `values` it is only asked whether all are there.
#[inline]
pub(crate) fn get_all(
    p: &mut Process,
    m: Eterm,
    n: usize,
    key: impl Fn(&Process, usize) -> Eterm,
    values: &mut [MaybeUninit<Eterm>],
) -> Result<Option<Eterm>, Exc> {
    let mut glance = Glance::new();
    if p.trap.is_some() {
        return get_rest(p, glance, m, 0..n, &key, values);
    }
    let flat = flat_parts(m);
    let mut absent = None;
    for i in 0..n {
        let k = key(p, i);
        let value = match flat {
            Some((keys, values)) => glance.index(keys, k).map(|at| at.map(|at| Eterm(values[at]))),
            None => look_up_in_tree(&mut glance, m, k),
        };
        match value {
            Some(Some(value)) => {
                if let Some(to) = values.get_mut(i) {
                    to.write(value);
                }
            }
            Some(None) => {
                absent = Some(k);
                break;
            }
            None => return get_rest(p, glance, m, i..n, &key, values),
        }
    }
    glance.settle(p);
    Ok(absent)
}

/// The same of those `keys` whose values are not there yet, or from where the turn before was over.
#[cold]
#[inline(never)]
fn get_rest(
    p: &mut Process,
    glance: Glance,
    m: Eterm,
    keys: core::ops::Range<usize>,
    key: &dyn Fn(&Process, usize) -> Eterm,
    values: &mut [MaybeUninit<Eterm>],
) -> Result<Option<Eterm>, Exc> {
    let mut editing = Editing::go_on(p, m, glance);
    if editing.done < keys.start {
        editing.done = keys.start;
        // SAFETY: those before were written.
        editing.values.extend(values.iter().take(keys.start).map(|value| unsafe { value.assume_init() }));
    }
    while editing.done < keys.end {
        let k = key(p, editing.done);
        let value = editing.next(p, k, What::Find, |_, glance, m| Some(look_up(glance, m, k)?.map(|value| (value, m))));
        match value {
            Some(Some(_)) if values.is_empty() => {}
            Some(Some((value, _))) => editing.values.push(value),
            Some(None) => return Ok(Some(k)),
            None => return Err(set_trap(p, BIF_MAP_KEYS, editing)),
        }
        editing.done += 1;
    }
    for (to, &value) in values.iter_mut().zip(&editing.values) {
        to.write(value);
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
            Some(Err(key)) => {
                glance.settle(p);
                return Ok(Err(key));
            }
            None => return put_rest(p, glance, m, 0, pairs, exact),
        }
    }
    let mut absent = None;
    for &(key, value) in &pairs[done..] {
        match put_one(p, &mut glance, map, key, value, exact) {
            Some(Some(more)) => map = more,
            Some(None) => {
                absent = Some(key);
                break;
            }
            None => return put_rest(p, glance, map, done, pairs, exact),
        }
        done += 1;
    }
    glance.settle(p);
    Ok(absent.map_or(Ok(map), Err))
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
    /// So many keys are done with.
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
                    let Some(known) = locating.go_on(Turn::new(p).walk()) else {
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
                                return Some(Some(remove_known(p, &known, m, k)?));
                            }
                            Step::Building(Building::without(m, there), value)
                        }
                        (What::Put(v, exact), _) => {
                            let is_tree_after = !is_hamt(m) && there.is_none() && size(m) == FLAT_MAX;
                            if is_searched(m) && !is_tree_after {
                                return Some(put_known(p, &known, m, k, v, exact).map(|map| (Eterm::NIL, map)));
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

/// [`put_one`] into a map that [`is_searched`], and does not become a tree by that.
fn put_known<A: TermAlloc + ?Sized>(a: &mut A, known: &Known, m: Eterm, k: Eterm, v: Eterm, exact: bool) -> Option<Eterm> {
    if is_hamt(m) {
        return hamt_update(a, &mut By::Known(known), m, k, v, known.hash, exact)?;
    }
    match known.at {
        Some(i) => Some(replace_at(a, m, flat_vals(m), i, v)),
        None => (!exact).then(|| insert_at(a, flat_keys(m), flat_vals(m), known.place, k, v)),
    }
}

/// [`take_one`] of a key that is in such a map, which a tree stays after that.
fn remove_known<A: TermAlloc + ?Sized>(a: &mut A, known: &Known, m: Eterm, k: Eterm) -> Option<(Eterm, Eterm)> {
    if is_hamt(m) {
        return hamt_take(a, &mut By::Known(known), m, k, known.hash)?;
    }
    let removed = known.at?;
    Some((Eterm(flat_vals(m)[removed]), without_entry(a, m, removed)))
}

/// [`find`] for whoever cannot stop, where a quick look was not enough.
#[cold]
#[inline(never)]
pub(super) fn find_at_once(m: Eterm, k: Eterm) -> Option<Eterm> {
    let (locating, known) = located_at_once(m, k, false)?;
    Some(locating.entry(known.at?)?.1)
}

/// [`Locating`] to its end. Nobody sees what comes of it in a scope that ends with it.
fn located_at_once(m: Eterm, k: Eterm, put: bool) -> Option<(Locating, Known)> {
    if !crate::scope::admit(core::iter::once(k)) {
        return None;
    }
    let mut locating = Locating::new(m, k, put);
    let known = locating.go_on(&mut Paced::free())?;
    Some((locating, known))
}

/// The same for [`put`].
#[cold]
#[inline(never)]
pub(super) fn put_at_once(a: &mut dyn TermAlloc, m: Eterm, k: Eterm, v: Eterm) -> Eterm {
    if is_searched(m) {
        let Some((_, known)) = located_at_once(m, k, true) else { return m };
        if is_hamt(m) || known.at.is_some() || size(m) < FLAT_MAX {
            return put_known(a, &known, m, k, v, false).unwrap_or(m);
        }
    }
    let mut pairs = entries(m);
    pairs.push((k, v));
    build::from_all(a, &pairs)
}

/// The same for [`remove`].
#[cold]
#[inline(never)]
pub(super) fn remove_at_once(a: &mut dyn TermAlloc, m: Eterm, k: Eterm) -> Eterm {
    let Some((locating, known)) = located_at_once(m, k, false) else { return m };
    let Some((there, _)) = known.at.and_then(|at| locating.entry(at)) else { return m };
    if is_searched(m) && (!is_hamt(m) || size(m) - 1 > FLAT_MAX) {
        return remove_known(a, &known, m, k).map_or(m, |(_, map)| map);
    }
    let mut pairs = entries(m);
    pairs.retain(|pair| pair.0 != there);
    build::from_all(a, &pairs)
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
    fn go_on(&mut self, walk: &mut Paced) -> Option<Known> {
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
    builder: MapBuilder,
}

impl Building {
    /// With `looked` a quick look at the entries was not enough, if they are few.
    pub(crate) fn new(source: MapInput, looked: bool) -> Self {
        Self { source, builder: MapBuilder::new(looked) }
    }

    fn with(m: Eterm, k: Eterm, v: Eterm) -> Box<Self> {
        Box::new(Self::new(MapInput::Changed(Entries::new(m), None, Some((k, v))), false))
    }

    fn without(m: Eterm, key: Eterm) -> Box<Self> {
        Box::new(Self::new(MapInput::Changed(Entries::new(m), Some(key), None), false))
    }

    /// The map; `None` if the turn is over before that is made.
    pub(crate) fn go_on(&mut self, p: &mut Process) -> Result<Option<Eterm>, Exc> {
        let mut steps = 0;
        while let Some((key, value)) = self.source.next()? {
            self.builder.push(key, value);
            if budget_chunk(p, &mut steps) {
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

    /// Keys of a large literal are found from where the turn before was over: however short the turns are, a key or a
    /// part of one is done with in each.
    #[test]
    fn keys_are_found_in_turns_of_any_length() {
        const N: i64 = 2048;
        let mut p = Process::new(1, crate::process::Entry::Rust(None), crate::process::MIN_HEAP_SIZE, crate::asm_ctx::alloc_stack(64 * 1024));
        let entries: Vec<_> = (0..N).map(|i| (Eterm::small(i), Eterm::small(-i))).collect();
        let literal = leak_literal_flat(&mut p, &entries);
        for last in [N - 1, N] {
            let keys = [N - 3, N - 2, 5, N - 1, last].map(Eterm::small);
            for reds in [1, 50, 64, 65, 4000] {
                for wanted in [true, false] {
                    let mut turns = 0;
                    let mut values;
                    let absent = loop {
                        p.ctx.reds_left = reds;
                        turns += 1;
                        assert!(turns < 200, "{turns} turns of {reds}");
                        // (What the turn before wrote here is gone.)
                        values = [MaybeUninit::new(Eterm::NIL); 5];
                        let to = if wanted { &mut values[..] } else { &mut [] };
                        match get_all(&mut p, literal, keys.len(), |_, i| keys[i], to) {
                            Err(e) if e.is_trap() => {}
                            Err(_) => panic!("refused"),
                            Ok(absent) => break absent,
                        }
                    };
                    assert!(p.trap.is_none() && (turns > 1) == (reds < 100), "{turns} turns of {reds}");
                    assert_eq!(absent, (last == N).then_some(keys[4]));
                    if wanted && absent.is_none() {
                        assert!(values.iter().zip(keys).all(|(value, key)| unsafe { value.assume_init() } == Eterm::small(-key.as_small().unwrap())));
                    }
                }
                let mut turns = 0;
                loop {
                    p.ctx.reds_left = reds;
                    turns += 1;
                    assert!(turns < 200, "{turns} turns of {reds}");
                    match find(&mut p, literal, keys[4]) {
                        Err(e) if e.is_trap() => {}
                        found => break assert_eq!(found.ok(), Some((last != N).then_some(Eterm::small(-last)))),
                    }
                }
            }
        }
    }

    /// A quick look is charged for what it went through, however many keys it was for, and not for more.
    #[test]
    fn a_quick_look_at_a_large_literal_is_charged_for() {
        const N: i64 = 2048;
        const ALL: i64 = N / 64;
        let mut p = Process::new(1, crate::process::Entry::Rust(None), crate::process::MIN_HEAP_SIZE, crate::asm_ctx::alloc_stack(64 * 1024));
        let entries: Vec<_> = (0..N).map(|i| (Eterm::small(i), Eterm::small(-i))).collect();
        let literal = leak_literal_flat(&mut p, &entries);
        let small = from_pairs(&mut p, &entries[..8]);
        let cost = |p: &mut Process, m: Eterm, keys: &[i64]| {
            p.ctx.reds_left = 4000;
            let mut values = vec![MaybeUninit::uninit(); keys.len()];
            let absent = get_all(p, m, keys.len(), |_, i| Eterm::small(keys[i]), &mut values).ok().expect("in one turn");
            assert_eq!(absent, keys.iter().find(|&&key| key >= N).map(|&key| Eterm::small(key)));
            4000 - p.ctx.reds_left
        };
        for n in 1..5 {
            let many = |key| vec![key; n];
            // (Each that no quick look is left for costs one more.)
            let slack = n as i64;
            assert!((0..=slack).contains(&cost(&mut p, literal, &many(0))));
            let last = ALL * n as i64;
            assert!((last..=last + slack).contains(&cost(&mut p, literal, &many(N - 1))));
            let mut absent = many(N - 1);
            absent[n - 1] = N;
            assert!((last..=last + slack).contains(&cost(&mut p, literal, &absent)));
            assert_eq!(cost(&mut p, small, &many(7)), 0);
        }
        for (key, all) in [(0, 0), (N / 2, ALL / 2), (N - 1, ALL), (N, ALL)] {
            p.ctx.reds_left = 4000;
            assert!(find(&mut p, literal, Eterm::small(key)).is_ok());
            assert_eq!(4000 - p.ctx.reds_left, all);
        }
    }

    /// Paced long keys are looked at once before a map is made of them, and that is charged for.
    #[test]
    fn few_long_keys_are_looked_at_once_only() {
        let mut p = Process::new(1, crate::process::Entry::Rust(None), crate::process::MIN_HEAP_SIZE, crate::asm_ctx::alloc_stack(64 * 1024));
        let keys: Vec<_> = (0..16u8).map(|i| crate::heap::make_binary(&mut p, &[vec![0; 20_000], vec![i * 7 % 16]].concat())).collect();
        let pairs: Vec<_> = keys.iter().map(|&key| (key, Eterm::NIL)).collect();
        let mut builder = MapBuilder::new(true);
        pairs.iter().for_each(|&(key, value)| builder.push(key, value));
        let (work, map) = builder.step(&mut p, usize::MAX);
        let whole = |p: &mut Process, name: &str, args: &[Eterm]| {
            p.ctx.reds_left = 1_000_000;
            let made = crate::bif::call_entry(p, crate::bif::every_entry().into_iter().find(|entry| format!("{}:{}", entry.module, entry.name) == name).expect(name), args);
            assert!(term::eq_exact(made.ok().expect("a map"), map.expect("a map")));
            1_000_000 - p.ctx.reds_left
        };
        let list: Vec<_> = pairs.iter().map(|&(key, value)| crate::heap::make_tuple(&mut p, &[key, value])).collect();
        let (list, keys) = (crate::heap::make_list(&mut p, &list), crate::heap::make_list(&mut p, &keys));
        for used in [whole(&mut p, "maps:from_list", &[list]), whole(&mut p, "maps:from_keys", &[keys, Eterm::NIL])] {
            // (The quick look takes 64 at most. Each entry is worth something, too.)
            assert!((work as i64..=work as i64 + 64 + 4).contains(&used), "{used} for {work}");
        }
    }
}
