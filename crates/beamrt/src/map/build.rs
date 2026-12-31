//! A map of entries that come in any order, a turn at a time.
//!
//! They are kept as they come: no more is done with a few whose keys take next to no time to be compared. Others are
//! hashed and put in the order of the digits of that, which is the one of a HAMT, so keys that are equal are beside
//! each other then. Of these the last one stays. What there is then is written from the first to the last.

use super::*;
use crate::keyed::{Rank, Sorting};
use crate::pieces::{Row, Runs};
use crate::scope::{Paced, PER_RED};
use crate::term::{equal_with, Comparison, Hashing};

/// An entry, and before it what its key hashes to, mostly by the digits of that ([`path_of`]).
type Hashed = (u64, Eterm, Eterm);

#[derive(Default)]
struct ByPath;

impl Rank<Hashed> for ByPath {
    const AT_ONCE: usize = 128;

    #[inline]
    fn is_before(&mut self, right: &Hashed, left: &Hashed, _: &mut Paced) -> Option<bool> {
        Some(right.0 < left.0)
    }

    /// They are put with those that have the same first digit, and then in the order of the others. (If one digit has
    /// them all, that takes as many steps as each of them has others before it, which are few enough.)
    fn sort(&mut self, some: &mut [Hashed]) {
        let digit = |entry: &Hashed| path_slot(entry.0, 0) as usize;
        let mut places = [0u8; 32];
        some.iter().for_each(|entry| places[digit(entry)] += 1);
        let mut before = 0;
        for place in &mut places {
            before += core::mem::replace(place, before);
        }
        let mut by_digit = [(0, Eterm::NIL, Eterm::NIL); Self::AT_ONCE];
        for &entry in &*some {
            let place = &mut places[digit(&entry)];
            by_digit[usize::from(*place)] = entry;
            *place += 1;
        }
        for (at, &entry) in by_digit[..some.len()].iter().enumerate() {
            let mut to = at;
            while to > 0 && entry.0 < some[to - 1].0 {
                some[to] = some[to - 1];
                to -= 1;
            }
            some[to] = entry;
        }
    }
}

/// Makes a map of what it is given. Of equal keys the last one counts.
#[derive(Default)]
pub(crate) struct MapBuilder {
    given: Row<(Eterm, Eterm)>,
    /// Those before are of the maps that this one is within.
    from: usize,
    making: Option<Box<Making>>,
    /// Whether a quick look at few entries is known not to be enough.
    looked: bool,
}

struct Making {
    hashed: Runs<Hashed>,
    sorting: Sorting<ByPath>,
    stage: Stage,
}

// (It is in a box.)
#[allow(clippy::large_enum_variant)]
enum Stage {
    /// So many are, and this is of the next one.
    Hash(usize, Option<Hashing>),
    Sort,
    Alike(Alike),
    Small(Runs<(Eterm, Eterm)>, Sorting),
    Large(Large),
}

/// Leaves the last one of those that have equal keys.
#[derive(Default)]
struct Alike {
    /// What comes before this one is done with, and so many of them stay, which are at the beginning now.
    next: usize,
    kept: usize,
    /// Those before this one hash to the same as the next one.
    end: usize,
    same: Option<Box<Same>>,
}

/// Those that hash to the same, if there are more.
struct Same {
    entries: Runs<(Eterm, Eterm)>,
    sorting: Sorting,
    pushed: usize,
    /// So many are in their places.
    done: usize,
    open: Option<Box<Comparison>>,
}

/// Writes a HAMT.
#[derive(Default)]
struct Large {
    /// So many there are.
    all: usize,
    next: usize,
    /// Those before this one belong into one bucket, which has the first so many.
    end: usize,
    bucket: Option<(Eterm, usize)>,
    /// The path of the entry before.
    previous: u64,
    /// The nodes from the root to the one that has the entry before.
    nodes: Vec<Node>,
    depth: usize,
}

#[derive(Default)]
struct Node {
    bitmap: u32,
    children: Vec<Eterm>,
}

fn path_shared(a: u64, b: u64) -> usize {
    ((a ^ b).leading_zeros() - (64 - PATH_BITS)) as usize / BITS as usize
}

/// The digits of a hash, the lowest first.
#[inline]
fn path_of(hash: u64) -> u64 {
    /// One bit of each digit, which has five.
    const LOW: u64 = {
        let (mut bits, mut digit) = (0, 0);
        while digit < MAX_DEPTH {
            bits |= 1 << (digit * BITS);
            digit += 1;
        }
        bits
    };
    // All bits the other way round, and then those of each digit again.
    let turned = hash.reverse_bits() >> (64 - PATH_BITS);
    (turned & LOW) << 4 | (turned & LOW << 1) << 2 | turned & LOW << 2 | (turned & LOW << 3) >> 2 | (turned & LOW << 4) >> 4
}

fn path_slot(path: u64, depth: usize) -> u32 {
    ((path >> (PATH_BITS as usize - (depth + 1) * BITS as usize)) & 31) as u32
}

impl MapBuilder {
    pub(crate) fn new(looked: bool) -> Self {
        Self { looked, ..Self::default() }
    }

    #[cfg(test)]
    pub(crate) fn pieces(&self) -> usize {
        self.given.pieces()
    }

    /// Begins another map, which is done with before this one goes on.
    pub(crate) fn nest(&mut self) -> usize {
        core::mem::replace(&mut self.from, self.given.len())
    }

    /// Goes on with the map before, for which [`MapBuilder::nest`] gave this.
    pub(crate) fn unnest(&mut self, outer: usize) {
        self.given.truncate(self.from);
        (self.from, self.making) = (outer, None);
    }

    /// How many entries it was given.
    pub(crate) fn len(&self) -> usize {
        self.given.len() - self.from
    }

    #[inline]
    pub(crate) fn push(&mut self, key: Eterm, value: Eterm) {
        debug_assert!(self.making.is_none());
        self.given.push((key, value));
    }

    /// Goes on with the map once all was given, for about `budget` reductions: how many it took, and the map if that is all.
    pub(crate) fn step(&mut self, out: &mut dyn TermAlloc, budget: usize) -> (usize, Option<Eterm>) {
        let n = self.len();
        let given = self.given.iter_from(self.from);
        let making = match &mut self.making {
            Some(making) => making,
            making => {
                if n <= FLAT_MAX && !self.looked {
                    let mut few = [(Eterm::NIL, Eterm::NIL); FLAT_MAX];
                    few.iter_mut().zip(given).for_each(|(to, &entry)| *to = entry);
                    let mut glance = Glance::new();
                    if let Some(map) = flat_from_pairs(out, &mut glance, &few[..n]) {
                        return (1 + n / 8 + (glance.gone() / PER_RED) as usize, Some(map));
                    }
                }
                let mut hashed = Runs::new();
                let sorting = Sorting::new(&mut hashed, n);
                making.insert(Box::new(Making { hashed, sorting, stage: Stage::Hash(0, None) }))
            }
        };
        let mut walk = Paced::new(budget.max(1).saturating_mul(WORDS_PER_RED));
        let map = making.go_on(out, n, |at| self.given[self.from + at], &mut walk);
        (walk.gone().div_ceil(WORDS_PER_RED), map)
    }
}

/// A map of all `pairs`, at once: for whoever makes no more than a few terms, or cannot stop. Nobody sees the one of a scope that ends with it.
pub(super) fn from_all(out: &mut dyn TermAlloc, pairs: &[(Eterm, Eterm)]) -> Eterm {
    if !crate::scope::admit(pairs.iter().map(|pair| pair.0)) {
        return empty(out);
    }
    let mut builder = MapBuilder::default();
    pairs.iter().for_each(|&(key, value)| builder.push(key, value));
    match builder.step(out, usize::MAX).1 {
        Some(map) => map,
        None => empty(out),
    }
}

/// The tree of more than [`FLAT_MAX`] entries whose keys are known to differ, with the hash of each.
pub(super) fn tree_of(out: &mut dyn TermAlloc, entries: &[Hashed]) -> Eterm {
    let (mut hashed, mut walk) = (Runs::new(), Paced::free());
    let mut sorting = Sorting::<ByPath>::new(&mut hashed, entries.len());
    entries.iter().for_each(|&(hash, key, value)| sorting.push(&mut hashed, (path_of(hash), key, value)));
    while sorting.step(&mut hashed, &mut walk) != Some(true) {}
    let mut large = Large { all: entries.len(), ..Large::default() };
    loop {
        if let Some(tree) = large.go_on(out, hashed.of(sorting.sorted()), &mut walk) {
            return tree;
        }
    }
}

/// The map of `pairs` if all their keys hashed to the same.
#[cfg(all(test, not(target_arch = "wasm32")))]
pub(crate) fn from_colliding(out: &mut dyn TermAlloc, pairs: &[(Eterm, Eterm)]) -> Eterm {
    let mut hashed = Runs::new();
    let mut sorting = Sorting::new(&mut hashed, pairs.len());
    pairs.iter().for_each(|&(key, value)| sorting.push(&mut hashed, (path_of(7), key, value)));
    let making = Some(Box::new(Making { hashed, sorting, stage: Stage::Sort }));
    let mut builder = MapBuilder { making, ..MapBuilder::default() };
    pairs.iter().for_each(|&pair| builder.given.push(pair));
    builder.step(out, usize::MAX).1.expect("a map")
}

impl Making {
    fn go_on(&mut self, out: &mut dyn TermAlloc, n: usize, given: impl Fn(usize) -> (Eterm, Eterm), walk: &mut Paced) -> Option<Eterm> {
        let Self { hashed, sorting, stage } = self;
        loop {
            *stage = match stage {
                Stage::Hash(done, open) => {
                    while *done < n {
                        let (key, value) = given(*done);
                        let hash = hash_with(key, open, walk)?;
                        sorting.push(hashed, (path_of(hash), key, value));
                        *done += 1;
                        if !walk.more() {
                            return None;
                        }
                    }
                    Stage::Sort
                }
                Stage::Sort => {
                    while !sorting.step(hashed, walk)? {
                        if !walk.more() {
                            return None;
                        }
                    }
                    Stage::Alike(Alike::default())
                }
                Stage::Alike(alike) => {
                    let entries = hashed.of_mut(sorting.sorted());
                    alike.go_on(entries, walk)?;
                    let entries = &entries[..alike.kept];
                    if entries.len() > FLAT_MAX {
                        Stage::Large(Large { all: entries.len(), ..Large::default() })
                    } else {
                        let mut few = Runs::new();
                        let mut by_key = Sorting::new(&mut few, entries.len());
                        entries.iter().for_each(|&(_, key, value)| by_key.push(&mut few, (key, value)));
                        Stage::Small(few, by_key)
                    }
                }
                Stage::Small(few, by_key) => {
                    while !by_key.step(few, walk)? {
                        if !walk.more() {
                            return None;
                        }
                    }
                    return Some(make_flat(out, few.of(by_key.sorted())));
                }
                Stage::Large(large) => return large.go_on(out, &hashed.of(sorting.sorted())[..large.all], walk),
            };
            if !walk.more() {
                return None;
            }
        }
    }
}

/// The hash of `key`, of which `open` is what is still to be gone through.
#[inline]
fn hash_with(key: Eterm, open: &mut Option<Hashing>, walk: &mut Paced) -> Option<u64> {
    if open.is_none() {
        let mut room = term::A_LOOK;
        let hash = term::hash_at_a_look(key, KEY_SEED, &mut room);
        let gone = term::A_LOOK - room;
        walk.took(gone + 8 * WORD);
        if hash.is_some() {
            return hash;
        }
    }
    let hash = open.get_or_insert_with(|| Hashing::of(key, KEY_SEED)).finish(walk)?;
    *open = None;
    Some(hash)
}

/// Goes on with `end` up to where the path is another one than at `at`; `None` if `walk` stops before that.
fn alike_up_to(entries: &[Hashed], at: usize, end: &mut usize, walk: &mut Paced) -> Option<()> {
    *end = (*end).max(at + 1);
    while entries.get(*end).is_some_and(|entry| entry.0 == entries[at].0) {
        *end += 1;
        if !walk.goes(1) {
            return None;
        }
    }
    Some(())
}

impl Alike {
    fn go_on(&mut self, entries: &mut [Hashed], walk: &mut Paced) -> Option<()> {
        while self.next < entries.len() {
            // Most are alone.
            let some = &entries[self.next..entries.len().min(self.next + 64)];
            let alone = some.windows(2).take_while(|two| two[0].0 != two[1].0).count();
            if alone > 1 {
                if self.kept != self.next {
                    entries.copy_within(self.next..self.next + alone, self.kept);
                }
                (self.kept, self.next) = (self.kept + alone, self.next + alone);
                if !walk.goes(alone) {
                    return None;
                }
            }
            alike_up_to(entries, self.next, &mut self.end, walk)?;
            if self.end - self.next == 1 {
                entries[self.kept] = entries[self.next];
                self.kept += 1;
            } else {
                self.kept = self.same(entries, walk)?;
                self.same = None;
            }
            self.next = self.end;
            if !walk.goes(1) && self.next < entries.len() {
                return None;
            }
        }
        Some(())
    }

    /// Those that hash to the same are put in the exact order of their keys, too.
    #[cold]
    #[inline(never)]
    fn same(&mut self, entries: &mut [Hashed], walk: &mut Paced) -> Option<usize> {
        // (So many were given. How many keys they are is known at the end: a bucket is made for those that are left.)
        let n = self.end - self.next;
        let Same { entries: same, sorting, pushed, done, open } = &mut **self.same.get_or_insert_with(|| {
            let mut entries = Runs::new();
            let sorting = Sorting::new(&mut entries, n);
            Box::new(Same { entries, sorting, pushed: 0, done: 0, open: None })
        });
        while *pushed < n {
            let (_, key, value) = entries[self.next + *pushed];
            sorting.push(same, (key, value));
            *pushed += 1;
            if !walk.goes(1) {
                return None;
            }
        }
        while !sorting.step(same, walk)? {
            if !walk.more() {
                return None;
            }
        }
        let same = same.of(sorting.sorted());
        let path = entries[self.next].0;
        while let Some(&(key, value)) = same.get(*done) {
            let last = match same.get(*done + 1) {
                Some(next) => !equal_with(key, next.0, open, walk)?,
                None => true,
            };
            if last {
                entries[self.kept] = (path, key, value);
                self.kept += 1;
            }
            *done += 1;
            if !walk.more() && *done < n {
                return None;
            }
        }
        Some(self.kept)
    }
}

impl Large {
    /// What an entry takes ([`Paced::goes`]), with its part of the nodes.
    const ENTRY: usize = 16;

    fn go_on(&mut self, out: &mut dyn TermAlloc, entries: &[Hashed], walk: &mut Paced) -> Option<Eterm> {
        while let Some(&(path, key, value)) = entries.get(self.next) {
            alike_up_to(entries, self.next, &mut self.end, walk)?;
            // (No others share as many digits with the first one as there are.)
            let before = if self.next == 0 { 0 } else { path_shared(self.previous, path) };
            let (depth, child) = if self.end - self.next == 1 {
                let after = entries.get(self.end).map_or(0, |next| path_shared(path, next.0));
                self.close(out, before);
                (before.max(after), heap::make_cons(out, key, value))
            } else {
                let bucket = self.fill_bucket(out, &entries[self.next..self.end], walk)?;
                self.close(out, before);
                // Such a node is only valid below all digits.
                (MAX_DEPTH as usize - 1, bucket)
            };
            while self.depth <= depth {
                if self.nodes.len() == self.depth {
                    self.nodes.push(Node::default());
                }
                self.depth += 1;
            }
            self.nodes[depth].push(path_slot(path, depth), child);
            (self.previous, self.next) = (path, self.end);
            if !walk.goes(Self::ENTRY) {
                return None;
            }
        }
        self.close(out, 0);
        let root = self.nodes.first()?;
        Some(emit_node(out, root.bitmap, &root.children, Some(self.all)))
    }

    #[cold]
    #[inline(never)]
    fn fill_bucket(&mut self, out: &mut dyn TermAlloc, entries: &[Hashed], walk: &mut Paced) -> Option<Eterm> {
        let (node, written) = self.bucket.get_or_insert_with(|| (alloc_collision(out, entries.len()), 0));
        while let Some(&(_, key, value)) = entries.get(*written) {
            // SAFETY: it was allocated for all of them, and nobody else has it yet.
            unsafe {
                let to = node.boxed_ptr().add(2 + 2 * *written);
                *to = key.0;
                *to.add(1) = value.0;
            }
            *written += 1;
            if !walk.goes(1) && *written < entries.len() {
                return None;
            }
        }
        let node = *node;
        self.bucket = None;
        Some(node)
    }

    /// Writes the nodes that are deeper than so, each of which the one above it gets.
    fn close(&mut self, out: &mut dyn TermAlloc, depth: usize) {
        while self.depth > depth + 1 {
            self.depth -= 1;
            let node = &mut self.nodes[self.depth];
            let child = emit_node(out, node.bitmap, &node.children, None);
            node.bitmap = 0;
            node.children.clear();
            self.nodes[self.depth - 1].push(path_slot(self.previous, self.depth - 1), child);
        }
    }
}

impl Node {
    #[inline]
    fn push(&mut self, slot: u32, child: Eterm) {
        debug_assert!(self.bitmap < 1 << slot);
        self.bitmap |= 1 << slot;
        self.children.push(child);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::heap::HeapFrag;

    /// The same map, in the smallest turns and all at once, as one that is made of the hashes in another way: keys that
    /// come twice, 1 beside 1.0, hashes that are the same, and few keys that came often.
    #[test]
    fn a_map_is_the_same_whatever_its_keys_hash_to_and_however_long_a_turn_is() {
        let mut h = HeapFrag::new();
        let wide: Vec<_> = (0..700).map(Eterm::small).collect();
        let spreads: [fn(u64) -> u64; 4] = [|hash| hash, |hash| hash % 3, |_| 7, |hash| ((hash % 5) << 55) | (hash % 40)];
        for (n, distinct) in [(33, 33), (40, 20), (64, 33), (400, 150)] {
            let entries: Vec<_> = (0..n)
                .map(|i| {
                    let at = i * 7 % distinct;
                    let key = match at % 4 {
                        0 => Eterm::small(at),
                        1 => heap::make_float(&mut h, (at - 1) as f64),
                        2 => heap::make_tuple(&mut h, &[Eterm::small(at), Eterm::NIL]),
                        _ => {
                            let mut words = wide.clone();
                            words[699] = Eterm::small(at);
                            heap::make_tuple(&mut h, &words)
                        }
                    };
                    (key, Eterm::small(i))
                })
                .collect();
            let mut expected: Vec<(Eterm, Eterm)> = Vec::new();
            for &(key, value) in &entries {
                match expected.iter_mut().find(|entry| term::eq_exact(entry.0, key)) {
                    Some(entry) => entry.1 = value,
                    None => expected.push((key, value)),
                }
            }
            assert_eq!(expected.len(), distinct as usize);
            for spread in spreads {
                let expected = if expected.len() > FLAT_MAX {
                    let mut hashed: Vec<_> = expected.iter().map(|&(key, value)| (spread(key_hash(key)) & ((1 << PATH_BITS) - 1), key, value)).collect();
                    hashed.sort_by(|a, b| term::cmp_exact(a.1, b.1));
                    build_hamt(&mut h, &mut hashed, 0, true)
                } else {
                    from_pairs(&mut h, &expected)
                };
                let mut whole = None;
                for budget in [usize::MAX, 4000, 8, 7, 3, 1] {
                    let mut hashed = Runs::new();
                    let mut sorting = Sorting::<ByPath>::new(&mut hashed, entries.len());
                    entries.iter().for_each(|&(key, value)| sorting.push(&mut hashed, (path_of(spread(key_hash(key))), key, value)));
                    let making = Some(Box::new(Making { hashed, sorting, stage: Stage::Sort }));
                    let mut builder = MapBuilder { making, ..MapBuilder::default() };
                    entries.iter().for_each(|&entry| builder.given.push(entry));
                    let (mut turns, mut all) = (0, 0);
                    let made = loop {
                        turns += 1;
                        let (used, map) = builder.step(&mut h, budget);
                        // (What is begun is done with: two keys are compared at a look, then in steps of as many words,
                        // 128 entries are put in order at once, and what is not all of a reduction counts as one.
                        // Together that is 1/300 of a turn at most.)
                        assert!(used <= budget.saturating_add(beamc_core::abi::CONTEXT_REDS as usize / 300), "{used} of {budget}");
                        all += used;
                        if let Some(map) = map {
                            break map;
                        }
                    };
                    assert!(if budget == usize::MAX { turns == 1 } else { turns > 1 || budget > 8 }, "{turns}");
                    // It is the same work in however many turns, of which each counts what it began.
                    let whole = *whole.get_or_insert(all);
                    assert!((whole..whole + turns).contains(&all), "{all} of {whole} in {turns} turns of {budget}");
                    assert_eq!(size(made), distinct as usize);
                    assert!(same_nodes(made, expected));
                }
            }
            let whole = from_pairs(&mut h, &entries);
            assert!(term::eq_exact(whole, from_pairs(&mut h, &expected)));
        }
    }

    /// Whether they have the same entries in the same places.
    fn same_nodes(a: Eterm, b: Eterm) -> bool {
        meta(a) == meta(b)
            && a.payload().len() == b.payload().len()
            && match (node_entries(a), node_entries(b)) {
                (NodeEntries::Children(a), NodeEntries::Children(b)) => a.iter().zip(b).all(|(&a, &b)| {
                    let (a, b) = (Eterm(a), Eterm(b));
                    if a.is_cons() || b.is_cons() { term::eq_exact(a, b) } else { same_nodes(a, b) }
                }),
                _ => a.payload().iter().zip(b.payload()).all(|(&a, &b)| term::eq_exact(Eterm(a), Eterm(b))),
            }
    }
}
