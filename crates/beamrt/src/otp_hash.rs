//! The portable Erlang term hashes. Runtime tables use their own hash function.

use crate::bif::{BifResult, Exc};
use crate::process::Process;
use crate::map::{node_entries, NodeEntries};
use crate::scope;
use crate::term::{boxed_view, local_ref_words, BoxedView, Eterm, InlineStack, Refused};
use std::cmp::Reverse;
use std::collections::BinaryHeap;
use std::num::Wrapping;

type Word = Wrapping<u32>;
const GOLDEN: Word = Wrapping(0x9e37_79b9);
const PRIMES: [u32; 15] = [
    268440163, 268439161, 268435459, 268436141, 268438633, 268437017, 268438039, 268437511,
    268439627, 268440479, 268440577, 268440581, 268440593, 268440611, 268440629,
];

fn word(x: impl Into<u32>) -> Word {
    Wrapping(x.into())
}

fn atom_hash(term: Eterm) -> Word {
    let mut hash = 0u32;
    if let Some(name) = crate::atom::name(term.atom_id()) {
        for character in name.chars() {
            let mut utf8 = [0; 4];
            let latin = character as u8;
            let bytes = if u32::from(character) <= 255 {
                core::slice::from_ref(&latin)
            } else {
                character.encode_utf8(&mut utf8).as_bytes()
            };
            for &byte in bytes {
                hash = (hash << 4).wrapping_add(u32::from(byte));
                let high = hash & 0xf000_0000;
                hash ^= high ^ (high >> 24);
            }
        }
    }
    word(hash)
}

fn mix(mut a: Word, mut b: Word, mut c: Word) -> (Word, Word, Word) {
    for (left, up, right) in [(13, 8, 13), (12, 16, 5), (3, 10, 15)] {
        a = (a - b - c) ^ (c >> left);
        b = (b - c - a) ^ (a << up);
        c = (c - a - b) ^ (b >> right);
    }
    (a, b, c)
}

fn pair(hash: Word, x: Word, y: Word, factor: u32) -> Word {
    let base = GOLDEN * word(factor);
    mix(base + x, base + y, hash).2
}

fn block_hash(hash: Word, bytes: &[u8]) -> Word {
    let mut state = (GOLDEN, GOLDEN, hash);
    let (blocks, tail) = bytes.as_chunks::<12>();
    hash_blocks(&mut state, blocks);
    finish_blocks(state, tail, bytes.len())
}

fn hash_blocks((a, b, hash): &mut (Word, Word, Word), blocks: &[[u8; 12]]) {
    let get = |b: &[u8]| {
        word(u32::from_le_bytes(
            b.try_into().expect("four bytes of a hash block"),
        ))
    };
    for block in blocks {
        *a += get(&block[..4]);
        *b += get(&block[4..8]);
        *hash += get(&block[8..]);
        (*a, *b, *hash) = mix(*a, *b, *hash);
    }
}

/// Ends a [`block_hash`] of `len` bytes whose last `tail.len() < 12` bytes are `tail`.
fn finish_blocks((mut a, mut b, mut hash): (Word, Word, Word), tail: &[u8], len: usize) -> Word {
    hash += word(len as u32);
    for (index, &byte) in tail.iter().enumerate() {
        match index {
            0..=3 => a += word(byte) << (8 * index),
            4..=7 => b += word(byte) << (8 * (index - 4)),
            _ => hash += word(byte) << (8 * (index - 7)),
        }
    }
    mix(a, b, hash).2
}

fn number_id(term: Eterm) -> u64 {
    if term.is_local_pid() {
        term.pid_id()
    } else if term.is_local_port() {
        term.port_id()
    } else if term.is_boxed() {
        match boxed_view(term) {
            BoxedView::LocalRef => u64::from(local_ref_words(term).0[0]) & 0x3ffff,
            BoxedView::Resource(header) => {
                // The term owns this magic reference throughout hashing.
                unsafe {
                    (*(header as *const crate::nif::resource::ResourceHdr)).ref_id & 0x3ffff
                }
            }
            BoxedView::ExtPort { id, .. } => id,
            BoxedView::ExtPid { id, .. } => u64::from(id),
            BoxedView::ExtRef { words, .. } => u64::from(words[0]),
            _ => 0,
        }
    } else {
        0
    }
}

fn float_bits(term: Eterm) -> (u32, u32) {
    let value = term.float_value();
    let bits = if value == 0.0 { 0 } else { value.to_bits() };
    ((bits >> 32) as u32, bits as u32)
}

fn magnitude(term: Eterm, small: &[u64; 1]) -> (&[u64], bool) {
    if let Some(value) = term.as_small() {
        (small, value < 0)
    } else if let BoxedView::Bignum { neg, limbs } = boxed_view(term) {
        (limbs, neg)
    } else {
        (&[], false)
    }
}

/// Bytes of a binary hashed between budget checks; longer binaries hash a chunk per task.
const HASH_CHUNK: usize = 12 * 1024;
const _: () = assert!(HASH_CHUNK.is_multiple_of(12));
// [`crate::binary::to_bytes`] gives a scope any binary up to this size.
const _: () = assert!(HASH_CHUNK < crate::scope::WIDE_BYTES);

/// [`binary_hash`] of a binary over `HASH_CHUNK` bytes, a chunk at a time.
struct BinaryHash {
    term: Eterm,
    done: usize,
    end: usize,
    legacy: bool,
    state: (Word, Word, Word),
}

impl BinaryHash {
    fn new(hash: Word, term: Eterm, legacy: bool) -> Self {
        let whole = (crate::binary::bit_size(term) / 8) as usize;
        let (end, state) = if legacy {
            (whole, (hash, GOLDEN, GOLDEN))
        } else {
            // ERTS hashes the low 32 bits' worth of bytes.
            (whole & u32::MAX as usize, (GOLDEN, GOLDEN, GOLDEN * word(13u32) + hash))
        };
        Self {
            term,
            done: 0,
            end,
            legacy,
            state,
        }
    }

    /// Hashes the next chunk: the hash once the binary is done, else `None`.
    fn step(&mut self) -> Option<Word> {
        let n = (self.end - self.done).min(HASH_CHUNK);
        let mut buf = [0; HASH_CHUNK];
        let bytes = crate::bulk::bytes_at(self.term, self.done, &mut buf[..n]);
        self.done += n;
        let last = self.done == self.end;
        if self.legacy {
            self.state.0 = bytes
                .iter()
                .fold(self.state.0, |h, &b| h * word(PRIMES[0]) + word(b));
            if !last {
                return None;
            }
            let bits = crate::binary::bit_size(self.term);
            let (whole, extra) = (bits / 8, (bits % 8) as u32);
            let mut hash = self.state.0;
            if extra != 0 {
                let last = word(self.last_bits(extra));
                hash = (hash * word(PRIMES[0]) + last) * word(PRIMES[11]) + word(extra);
            }
            return Some(hash * word(PRIMES[3]) + word(whole as u32));
        }
        let (blocks, tail) = bytes.as_chunks::<12>();
        hash_blocks(&mut self.state, blocks);
        if !last {
            debug_assert!(tail.is_empty());
            return None;
        }
        let hash = finish_blocks(self.state, tail, self.end);
        let extra = (crate::binary::bit_size(self.term) % 8) as u32;
        Some(if extra == 0 {
            hash
        } else {
            pair(hash, word(extra), word(self.last_bits(extra)), 15)
        })
    }

    /// The trailing `extra < 8` bits, right-aligned.
    fn last_bits(&self, extra: u32) -> u32 {
        let (base, off, size) = crate::binary::parts(self.term);
        crate::binary::read_bits(base, off + size - u64::from(extra), extra) as u32
    }
}

fn binary_hash(hash: Word, term: Eterm, legacy: bool) -> Word {
    let bits = crate::binary::bit_size(term);
    let bytes = crate::binary::as_bytes(term).map_or_else(
        || std::borrow::Cow::Owned(crate::binary::to_bytes(term)),
        std::borrow::Cow::Borrowed,
    );
    let whole = (bits / 8) as usize;
    let extra = (bits % 8) as u32;
    if legacy {
        let mut hash = bytes[..whole]
            .iter()
            .fold(hash, |h, &b| h * word(PRIMES[0]) + word(b));
        if extra != 0 {
            let last = word(bytes[whole] >> (8 - extra));
            hash = (hash * word(PRIMES[0]) + last) * word(PRIMES[11]) + word(extra);
        }
        hash * word(PRIMES[3]) + word(whole as u32)
    } else {
        let base = GOLDEN * word(13u32) + hash;
        if bits == 0 {
            return base;
        }
        let hash = block_hash(base, &bytes[..whole & u32::MAX as usize]);
        if extra == 0 {
            hash
        } else {
            pair(hash, word(extra), word(bytes[whole] >> (8 - extra)), 15)
        }
    }
}

#[derive(Clone, Copy)]
enum Task {
    Term(Eterm),
    Terms(&'static [u64]),
    /// The entries of a map or of a node of one, from the one with this number on.
    Entries(Eterm, usize),
    RecordDefinition(Eterm, usize, Word),
    RecordSort(Eterm, Word),
    RecordRanks(Eterm, usize, Word),
    RecordFields(Eterm, usize),
    RecordValues(Eterm, usize),
    Finish(Word, Word),
    EndPair,
    EndMap {
        parent: Word,
        header: Word,
        outer_xor: Word,
        legacy: bool,
    },
}

// RECORD_EXT can supply the field names at runtime. Both hashes visit values in
// atom-id order. Legacy phash also visits ranks in definition order and
// field names in atom-id order.
// A heap lets us sort incrementally without moving an entire run at once.
struct RecordOrder {
    pending: BinaryHeap<Reverse<(u32, u32)>>,
    by_atom: Vec<u32>,
    rank: Vec<u32>,
}

impl RecordOrder {
    fn new(n: usize, legacy: bool) -> Result<Self, Refused> {
        let rank_len = if legacy { n } else { 0 };
        if n > scope::WIDE && !scope::has_room_for::<u32>(n.saturating_mul(3).saturating_add(rank_len)) {
            return Err(Refused);
        }
        let mut order = Self { pending: BinaryHeap::new(), by_atom: Vec::new(), rank: Vec::new() };
        order.pending.try_reserve_exact(n).map_err(|_| Refused)?;
        order.by_atom.try_reserve_exact(n).map_err(|_| Refused)?;
        order.rank.try_reserve_exact(rank_len).map_err(|_| Refused)?;
        Ok(order)
    }
}

struct Hash {
    // While hashing a record’s values,
    // other records can be nested, in the same LIFO order as the tasks.
    orders: Vec<RecordOrder>,
    stack: InlineStack<Task>,
    /// Comes before what is on the stack.
    binary: Option<BinaryHash>,
    value: Word,
    xor_pairs: Word,
    legacy: bool,
}

impl Hash {
    fn new(term: Eterm, legacy: bool) -> Self {
        Self {
            orders: Vec::new(),
            stack: InlineStack::with(Task::Term(term)),
            binary: None,
            value: word(0u32),
            xor_pairs: word(0u32),
            legacy,
        }
    }

    /// Only an exhausted stack completes a hash. Refusal discards the
    /// partial accumulator and cannot be mistaken for a final value.
    fn step(&mut self) -> Result<Option<usize>, Refused> {
        if let Some(binary) = &mut self.binary {
            let before = binary.done;
            let value = binary.step();
            let hashed = binary.done - before;
            if let Some(value) = value {
                self.value = value;
                self.binary = None;
            }
            return Ok(Some(hashed));
        }
        let Some(task) = self.stack.pop() else { return Ok(None) };
        match task {
            Task::Term(term) => return self.term(term).map(Some),
            Task::Terms(terms) => {
                let simple = terms.iter().take(scope::WIDE).take_while(|&&term| Eterm(term).is_immed()).count();
                let (simple, rest) = terms.split_at(simple);
                for &term in simple {
                    self.term(Eterm(term))?;
                }
                let mut hashed = simple.len() * BYTES_PER_STEP;
                if let Some((&first, rest)) = rest.split_first() {
                    self.terms(rest)?;
                    hashed += self.term(Eterm(first))?;
                }
                return Ok(Some(hashed));
            }
            Task::Entries(node, next) => return self.entry(node, next).map(Some),
            Task::RecordDefinition(..) | Task::RecordSort(..) | Task::RecordRanks(..)
            | Task::RecordFields(..) | Task::RecordValues(..) => return self.record_step(task).map(Some),
            Task::Finish(prime, value) => self.value = self.value * prime + value,
            Task::EndPair => {
                self.xor_pairs ^= self.value;
                self.value = word(0u32);
            }
            Task::EndMap {
                parent,
                header,
                outer_xor,
                legacy,
            } => {
                let combined = pair(header, self.xor_pairs, word(0u32), 19);
                self.value = if legacy {
                    parent * word(PRIMES[12]) + word(PRIMES[13]) + combined
                } else {
                    combined
                };
                self.xor_pairs = outer_xor;
                self.legacy = legacy;
            }
        }
        Ok(Some(0))
    }

    fn terms(&mut self, terms: &'static [u64]) -> Result<(), Refused> {
        if !terms.is_empty() {
            self.stack.push(Task::Terms(terms))?;
        }
        Ok(())
    }

    /// Begins with the entry or the node that has the number `index` in `node`.
    fn entry(&mut self, node: Eterm, index: usize) -> Result<usize, Refused> {
        let (count, key, value) = match node_entries(node) {
            NodeEntries::Flat(keys, values) => (keys.len(), keys[index], values[index]),
            NodeEntries::Collision(entries) => (entries.len(), entries[index][0], entries[index][1]),
            NodeEntries::Children(children) => {
                let child = Eterm(children[index]);
                if index + 1 < children.len() {
                    self.stack.push(Task::Entries(node, index + 1))?;
                }
                if !child.is_cons() {
                    self.stack.push(Task::Entries(child, 0))?;
                    return Ok(0);
                }
                (0, child.head().0, child.tail().0)
            }
        };
        if index + 1 < count {
            self.stack.push(Task::Entries(node, index + 1))?;
        }
        self.stack.push(Task::EndPair)?;
        self.stack.push(Task::Term(Eterm(value)))?;
        self.term(Eterm(key))
    }

    fn term(&mut self, term: Eterm) -> Result<usize, Refused> {
        if term.is_map() {
            self.map(term)?;
        } else if term.is_cons() {
            return self.list(term);
        } else if term.is_bitstring() {
            let bytes = crate::binary::byte_size(term) as usize;
            if bytes > HASH_CHUNK {
                self.binary = Some(BinaryHash::new(self.value, term, self.legacy));
            } else {
                self.value = binary_hash(self.value, term, self.legacy);
                return Ok(bytes);
            }
        } else if term.is_tuple() {
            self.tuple(term.payload())?;
        } else if term.is_fun() {
            self.function(term)?;
        } else if term.is_record() {
            self.record(term)?;
        } else {
            if self.legacy {
                self.legacy_scalar(term);
            } else {
                self.modern_scalar(term);
            }
            if term.is_boxed() {
                return Ok(8 * term.arity());
            }
        }
        Ok(0)
    }

    fn tuple(&mut self, terms: &'static [u64]) -> Result<(), Refused> {
        let len = word(terms.len() as u32);
        if self.legacy {
            self.stack.push(Task::Finish(word(PRIMES[8]), len))?;
        } else {
            self.value = pair(self.value, len, word(0u32), 9);
        }
        self.terms(terms)
    }

    fn map(&mut self, term: Eterm) -> Result<(), Refused> {
        let size = crate::map::size(term);
        let parent = self.value;
        let legacy = self.legacy;
        let header = pair(
            if legacy { word(0u32) } else { parent },
            word(size as u32),
            word(0u32),
            16,
        );
        if size == 0 {
            self.value = if legacy {
                parent * word(PRIMES[12]) + word(PRIMES[13]) + header
            } else {
                header
            };
            return Ok(());
        }
        self.stack.push(Task::EndMap {
            parent,
            header,
            outer_xor: self.xor_pairs,
            legacy,
        })?;
        self.value = word(0u32);
        self.xor_pairs = word(0u32);
        self.legacy = false;
        self.stack.push(Task::Entries(term, 0))
    }

    fn list(&mut self, mut list: Eterm) -> Result<usize, Refused> {
        let mut bytes = 0;
        let mut chunk = 0u32;
        let mut count = 0;
        while list.is_cons() {
            let head = list.head();
            let Some(byte) = head.as_small().and_then(|value| u8::try_from(value).ok()) else {
                break;
            };
            if self.legacy {
                self.value = self.value * word(PRIMES[1]) + word(byte);
            } else {
                chunk = chunk << 8 | u32::from(byte);
                count += 1;
                if count == 4 {
                    self.value = pair(self.value, word(chunk), word(0u32), 4);
                    chunk = 0;
                    count = 0;
                }
            }
            bytes += 1;
            list = list.tail();
            // Modern byte-list groups have four bytes. Resume between
            // groups, keeping the legacy tail marker for the last group.
            if bytes == HASH_CHUNK && list.is_cons() {
                self.stack.push(Task::Term(list))?;
                return Ok(bytes);
            }
        }
        if count > 0 {
            self.value = pair(self.value, word(chunk), word(0u32), 4);
        }
        if list.is_cons() {
            let tail = list.tail();
            if self.legacy && !tail.is_cons() {
                self.stack.push(Task::Finish(word(PRIMES[7]), word(0u32)))?;
            }
            self.stack.push(Task::Term(tail))?;
            self.stack.push(Task::Term(list.head()))?;
        } else {
            if self.legacy {
                self.stack.push(Task::Finish(word(PRIMES[7]), word(0u32)))?;
            }
            self.stack.push(Task::Term(list))?;
        }
        Ok(bytes)
    }

    fn function(&mut self, term: Eterm) -> Result<(), Refused> {
        let legacy = self.legacy;
        let h = self.value;
        match boxed_view(term) {
            BoxedView::Export {
                module,
                function,
                arity,
            } => {
                let arity = word(u32::from(arity));
                let module = atom_hash(module);
                let function = atom_hash(function);
                self.value = if legacy {
                    ((h * word(PRIMES[10]) + arity) * word(PRIMES[0]) + module) * word(PRIMES[0])
                        + function
                } else {
                    pair(pair(h, arity, module, 1), function, word(0u32), 14)
                };
            }
            BoxedView::Fun { id, free } => {
                let entry = id.entry();
                let module = atom_hash(Eterm(entry.module));
                self.value = if legacy {
                    (((h * word(PRIMES[9]) + word(entry.num_free)) * word(PRIMES[0]) + module)
                        * word(PRIMES[1])
                        + word(entry.index))
                        * word(PRIMES[1])
                        + word(entry.uniq)
                } else {
                    pair(
                        pair(h, word(entry.num_free), module, 1),
                        word(entry.index),
                        word(entry.uniq),
                        1,
                    )
                };
                self.terms(&term.payload()[1..1 + free.len()])?;
            }
            _ => {}
        }
        Ok(())
    }

    fn record(&mut self, term: Eterm) -> Result<(), Refused> {
        let size = crate::record::field_count(term);
        let mut definition = pair(word(0u32), word((3 + size) as u32), word(0u32), 9);
        for atom in record_identity(term) {
            definition = modern_atom(definition, atom);
        }
        scope::push(&mut self.orders, RecordOrder::new(size, self.legacy)?)?;
        self.stack.push(Task::RecordDefinition(term, 0, definition))
    }

    // One task visits at most one field. Only values can contain another
    // term to traverse. Queue it above the continuation, never recurse.
    fn record_step(&mut self, task: Task) -> Result<usize, Refused> {
        use crate::record::{field, field_count, value};
        match task {
            Task::RecordDefinition(t, i, mut definition) => {
                let n = field_count(t);
                if i < n {
                    let atom = field(t, i);
                    definition = modern_atom(definition, atom);
                    let order = self.orders.last_mut().unwrap();
                    order.pending.push(Reverse((atom.atom_id(), i as u32)));
                    if self.legacy {
                        order.rank.push(0);
                    }
                    self.stack.push(Task::RecordDefinition(t, i + 1, definition))?;
                    return Ok(field_cost(atom));
                }
                self.stack.push(Task::RecordSort(t, definition))?;
            }
            Task::RecordSort(t, definition) => {
                let order = self.orders.last_mut().unwrap();
                if let Some(Reverse((_, i))) = order.pending.pop() {
                    if self.legacy {
                        order.rank[i as usize] = order.by_atom.len() as u32;
                    }
                    order.by_atom.push(i);
                    self.stack.push(Task::RecordSort(t, definition))?;
                    // Each removal descends at most the height of the heap.
                    return Ok(BYTES_PER_STEP * field_count(t).ilog2() as usize);
                }
                order.pending = BinaryHeap::new();
                if self.legacy {
                    self.stack.push(Task::RecordRanks(t, 0, definition))?;
                } else {
                    self.value = pair(self.value, word(field_count(t) as u32), definition, 23);
                    self.stack.push(Task::RecordValues(t, 0))?;
                }
            }
            Task::RecordRanks(t, i, definition) => {
                let order = self.orders.last_mut().unwrap();
                if let Some(&rank) = order.rank.get(i) {
                    self.legacy_scalar(Eterm::small(i64::from(rank)));
                    self.stack.push(Task::RecordRanks(t, i + 1, definition))?;
                } else {
                    // OTP stores the field order as a tuple, even at arity zero.
                    self.value = self.value * word(PRIMES[8]) + word(i as u32);
                    self.legacy_scalar(Eterm::small(i64::from(definition.0)));
                    for atom in record_identity(t) {
                        self.legacy_scalar(atom);
                    }
                    self.stack.push(Task::RecordFields(t, 0))?;
                }
            }
            Task::RecordFields(t, i) => {
                let order = self.orders.last().unwrap();
                if let Some(&index) = order.by_atom.get(i) {
                    let atom = field(t, index as usize);
                    self.legacy_scalar(atom);
                    self.stack.push(Task::RecordFields(t, i + 1))?;
                    return Ok(field_cost(atom));
                }
                self.value = self.value * word(PRIMES[8]) + word(i as u32 + 5);
                self.stack.push(Task::RecordValues(t, 0))?;
            }
            Task::RecordValues(t, i) => {
                let order = self.orders.last().unwrap();
                if let Some(&index) = order.by_atom.get(i) {
                    let large = order.by_atom.len() > scope::WIDE;
                    self.stack.push(Task::RecordValues(t, i + 1))?;
                    self.stack.push(Task::Term(value(t, index as usize)))?;
                    if large {
                        return Ok(BYTES_PER_STEP * RECORD_VALUE_RANDOM_STEPS);
                    }
                } else {
                    self.orders.pop();
                    if self.legacy {
                        self.value = self.value * word(PRIMES[14]) + word(i as u32 + 1);
                    }
                }
            }
            _ => unreachable!(),
        }
        Ok(0)
    }

    fn legacy_scalar(&mut self, term: Eterm) {
        let h = self.value;
        self.value = if term.is_integer() {
            let small = [term.as_small().unwrap_or_default().unsigned_abs()];
            let (limbs, negative) = magnitude(term, &small);
            let mut hash = h;
            for (index, &limb) in limbs.iter().enumerate() {
                let len = if index + 1 == limbs.len() && limb >> 32 == 0 {
                    4
                } else {
                    8
                };
                hash = legacy_bytes(hash, &limb.to_le_bytes()[..len], 2);
            }
            hash * word(PRIMES[if negative { 3 } else { 2 }])
        } else if term.is_atom() {
            h * word(PRIMES[0]) + atom_hash(term)
        } else if term.is_nil() {
            h * word(PRIMES[2]) + word(1u32)
        } else if term.is_float() {
            let (high, low) = float_bits(term);
            h * word(PRIMES[5]) + word(high ^ low)
        } else {
            let id = number_id(term);
            let (low, high) = (id as u32, (id >> 32) as u32);
            if term.is_pid() {
                legacy_bytes(h, &low.to_le_bytes(), 5) * word(PRIMES[5])
            } else {
                let h = if high != 0 && term.is_port() {
                    legacy_bytes(h, &high.to_le_bytes(), 11)
                } else {
                    h
                };
                legacy_bytes(h, &low.to_le_bytes(), 9) * word(PRIMES[9])
            }
        };
    }

    fn modern_scalar(&mut self, term: Eterm) {
        let mut h = self.value;
        let zero = word(0u32);
        if term.is_integer() {
            let small = term.as_small();
            if let Some(value) = small.filter(|&value| (-(1 << 27)..(1 << 27)).contains(&value)) {
                if value < 0 {
                    h = pair(h, word(value.unsigned_abs() as u32), zero, 1);
                }
                h = pair(h, word(value as u32), zero, 1);
            } else {
                let small = [small.unwrap_or_default().unsigned_abs()];
                let (limbs, negative) = magnitude(term, &small);
                for &limb in limbs {
                    h = pair(
                        h,
                        word(limb as u32),
                        word((limb >> 32) as u32),
                        if negative { 10 } else { 11 },
                    );
                }
            }
        } else if term.is_atom() {
            h = modern_atom(h, term);
        } else if term.is_nil() {
            h = if h == zero {
                word(3_468_870_702u32)
            } else {
                pair(h, word(2u32), zero, 2)
            };
        } else if term.is_float() {
            let (high, low) = float_bits(term);
            h = pair(h, word(high), word(low), 12);
        } else {
            let value = number_id(term);
            h = if term.is_pid() {
                pair(h, word(value as u32), zero, 5)
            } else if term.is_port() {
                pair(h, word(value as u32), word((value >> 32) as u32), 6)
            } else {
                pair(h, word(value as u32), zero, 7)
            };
        }
        self.value = h;
    }
}

fn record_identity(t: Eterm) -> [Eterm; 3] {
    [crate::record::module(t), crate::record::name(t), Eterm::from_bool(crate::record::exported(t))]
}

fn modern_atom(h: Word, atom: Eterm) -> Word {
    let value = atom_hash(atom);
    if h.0 == 0 { value } else { pair(h, value, word(0u32), 3) }
}

// Every field includes one atom lookup. A long name also pays for its bytes.
fn field_cost(atom: Eterm) -> usize {
    crate::atom::name(atom.atom_id()).map_or(0, str::len) + BYTES_PER_STEP * (ELEMS_PER_RED - 1)
}

fn legacy_bytes(hash: Word, bytes: &[u8], prime: usize) -> Word {
    bytes
        .iter()
        .fold(hash, |h, &byte| h * word(PRIMES[prime - 1]) + word(byte))
}

use crate::bif::{BIF_HASH as HASH_TRAP, ELEMS_PER_RED};

/// Bytes hashed in the time of a step.
const BYTES_PER_STEP: usize = crate::bif_apps::IODATA_BYTES_PER_RED / ELEMS_PER_RED;

/// Extra steps for a random-order value read in a large record (`> scope::WIDE` fields).
/// Calibrated from 1,048,576-field `phash`/`phash2` (~122 ns/value on the cold tail),
/// minus the two base steps for `RecordValues` and `Term`.
const RECORD_VALUE_RANDOM_NS: u64 = 122;
const RECORD_VALUE_RANDOM_STEPS: usize =
    (crate::work::reds_for_ns(RECORD_VALUE_RANDOM_NS * ELEMS_PER_RED as u64) as usize)
        .saturating_sub(2);
const _: () = assert!(RECORD_VALUE_RANDOM_STEPS > 0);

fn hash(p: &mut Process, args: &[Eterm], legacy: bool) -> BifResult {
    let range = if let Some(term) = args.get(1) {
        term.as_small()
            .filter(|&value| (1..=(1i64 << 32)).contains(&value))
            .ok_or_else(Exc::badarg)? as u64
    } else {
        1 << 27
    };
    let mut hash = crate::bif::take_trap::<Hash>(p, HASH_TRAP)
        .map_or_else(|| Hash::new(args[0], legacy), |state| *state);
    let mut steps = 0;
    while let Some(bytes) = hash.step()? {
        steps += 1 + bytes / BYTES_PER_STEP;
        if steps >= ELEMS_PER_RED {
            crate::bif::charge(p, (steps / ELEMS_PER_RED) as i64);
            steps %= ELEMS_PER_RED;
            if p.ctx.reds_left.get() <= 0 && !(hash.binary.is_none() && hash.stack.is_empty()) {
                return Err(crate::bif::set_trap(p, HASH_TRAP, hash));
            }
        }
    }
    let value = u64::from(hash.value.0) % range + u64::from(legacy);
    Ok(Eterm::small(value as i64))
}

pub(crate) fn phash(p: &mut Process, args: &[Eterm]) -> BifResult {
    hash(p, args, true)
}

pub(crate) fn phash2(p: &mut Process, args: &[Eterm]) -> BifResult {
    hash(p, args, false)
}

/// Unreduced portable hash for the synchronous NIF API.
pub(crate) fn phash2_raw(term: Eterm) -> Result<u32, Refused> {
    let mut hash = Hash::new(term, false);
    // A synchronous NIF has no BIF continuation. Poll the scope instead.
    let mut steps = 0;
    while let Some(bytes) = hash.step()? {
        steps += 1 + bytes / BYTES_PER_STEP;
        if steps >= scope::WIDE {
            if !scope::pass(steps) {
                return Err(Refused);
            }
            steps = 0;
        }
    }
    Ok(hash.value.0)
}
