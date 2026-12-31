//! The portable Erlang term hashes. Runtime tables use their own hash function.

use crate::bif::{BifResult, Exc};
use crate::process::Process;
use crate::term::{boxed_view, local_ref_words, BoxedView, Eterm};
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

enum Task {
    Term(Eterm),
    Binary(Box<BinaryHash>),
    Finish(Word, Word),
    EndPair,
    EndMap {
        parent: Word,
        header: Word,
        outer_xor: Word,
        legacy: bool,
    },
}

struct Hash {
    stack: Vec<Task>,
    value: Word,
    xor_pairs: Word,
    legacy: bool,
}

impl Hash {
    fn new(term: Eterm, legacy: bool) -> Self {
        Self {
            stack: vec![Task::Term(term)],
            value: word(0u32),
            xor_pairs: word(0u32),
            legacy,
        }
    }

    /// Runs `task`; returns the bytes it hashed (an integer of a list of bytes is one).
    fn step(&mut self, task: Task) -> usize {
        match task {
            Task::Term(term) => return self.term(term),
            Task::Binary(mut binary) => {
                let before = binary.done;
                let value = binary.step();
                let hashed = binary.done - before;
                match value {
                    Some(value) => self.value = value,
                    None => self.stack.push(Task::Binary(binary)),
                }
                return hashed;
            }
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
        0
    }

    fn term(&mut self, term: Eterm) -> usize {
        if term.is_map() {
            self.map(term);
        } else if term.is_cons() {
            return self.list(term);
        } else if term.is_bitstring() {
            let bytes = crate::binary::byte_size(term) as usize;
            if bytes > HASH_CHUNK {
                let binary = BinaryHash::new(self.value, term, self.legacy);
                self.stack.push(Task::Binary(Box::new(binary)));
            } else {
                self.value = binary_hash(self.value, term, self.legacy);
                return bytes;
            }
        } else if term.is_tuple() {
            self.sequence(term.arity(), term.tuple_elems());
        } else if term.is_fun() {
            self.function(term);
        } else if term.is_record() {
            self.record(term);
        } else {
            if self.legacy {
                self.legacy_scalar(term);
            } else {
                self.modern_scalar(term);
            }
            if term.is_boxed() {
                return 8 * term.arity();
            }
        }
        0
    }

    fn sequence(&mut self, len: usize, terms: &[Eterm]) {
        if self.legacy {
            self.stack
                .push(Task::Finish(word(PRIMES[8]), word(len as u32)));
        } else {
            self.value = pair(self.value, word(len as u32), word(0u32), 9);
        }
        if crate::scope::pass_wide(terms.len()) {
            self.stack.extend(terms.iter().rev().copied().map(Task::Term));
        }
    }

    fn map(&mut self, term: Eterm) {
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
            return;
        }
        self.stack.push(Task::EndMap {
            parent,
            header,
            outer_xor: self.xor_pairs,
            legacy,
        });
        self.value = word(0u32);
        self.xor_pairs = word(0u32);
        self.legacy = false;
        if !crate::scope::pass_wide(2 * size) {
            return;
        }
        crate::map::for_each(term, &mut |key, value| {
            self.stack
                .extend([Task::EndPair, Task::Term(value), Task::Term(key)]);
        });
    }

    fn list(&mut self, mut list: Eterm) -> usize {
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
        }
        if count > 0 {
            self.value = pair(self.value, word(chunk), word(0u32), 4);
        }
        if list.is_cons() {
            let tail = list.tail();
            if self.legacy && !tail.is_cons() {
                self.stack.push(Task::Finish(word(PRIMES[7]), word(0u32)));
            }
            self.stack
                .extend([Task::Term(tail), Task::Term(list.head())]);
        } else {
            if self.legacy {
                self.stack.push(Task::Finish(word(PRIMES[7]), word(0u32)));
            }
            self.stack.push(Task::Term(list));
        }
        bytes
    }

    fn function(&mut self, term: Eterm) {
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
                self.stack
                    .extend(free.iter().rev().copied().map(Task::Term));
            }
            _ => {}
        }
    }

    fn record(&mut self, term: Eterm) {
        let size = crate::record::field_count(term);
        let fields: Vec<Eterm> = (0..size).map(|i| crate::record::field(term, i)).collect();
        let exported = Eterm::from_bool(crate::record::exported(term));
        let (module, name) = (crate::record::module(term), crate::record::name(term));
        let definition = [module, name, exported]
            .into_iter()
            .chain(fields.iter().copied());
        let mut hash = Hash::new(Eterm::NIL, false);
        hash.stack.clear();
        let keys: Vec<_> = definition.collect();
        hash.sequence(keys.len(), &keys);
        while let Some(task) = hash.stack.pop() {
            hash.step(task);
        }
        if self.legacy {
            // OTP keeps the definition's keys in atom index order.
            let mut by_atom: Vec<usize> = (0..size).collect();
            by_atom.sort_by_key(|&i| fields[i].atom_id());
            let fields_sorted = by_atom;
            self.stack
                .push(Task::Finish(word(PRIMES[14]), word(size as u32 + 1)));
            self.stack.extend(
                fields_sorted
                    .iter()
                    .rev()
                    .map(|&index| Task::Term(crate::record::value(term, index))),
            );
            self.stack
                .push(Task::Finish(word(PRIMES[8]), word(size as u32 + 5)));
            self.stack.extend(
                fields_sorted
                    .iter()
                    .rev()
                    .map(|&index| Task::Term(fields[index])),
            );
            self.stack.extend([
                Task::Term(exported),
                Task::Term(name),
                Task::Term(module),
                Task::Term(Eterm::small(i64::from(hash.value.0))),
            ]);
            if size == 0 {
                self.stack.push(Task::Term(Eterm::NIL));
            } else {
                let mut order = vec![0; size];
                for (index, &field) in fields_sorted.iter().enumerate() {
                    order[field] = index;
                }
                self.stack
                    .push(Task::Finish(word(PRIMES[8]), word(size as u32)));
                self.stack.extend(
                    order
                        .into_iter()
                        .rev()
                        .map(|index| Task::Term(Eterm::small(index as i64))),
                );
            }
        } else {
            self.value = pair(self.value, word(size as u32), hash.value, 23);
            self.stack.extend(
                (0..size)
                    .rev()
                    .map(|index| Task::Term(crate::record::value(term, index))),
            );
        }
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
            let value = atom_hash(term);
            h = if h == zero {
                value
            } else {
                pair(h, value, zero, 3)
            };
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

fn legacy_bytes(hash: Word, bytes: &[u8], prime: usize) -> Word {
    bytes
        .iter()
        .fold(hash, |h, &byte| h * word(PRIMES[prime - 1]) + word(byte))
}

use crate::bif::{BIF_HASH as HASH_TRAP, ELEMS_PER_RED};

/// Bytes hashed in the time of a step.
const BYTES_PER_STEP: usize = crate::bif_apps::IODATA_BYTES_PER_RED / ELEMS_PER_RED;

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
    while let Some(task) = hash.stack.pop() {
        steps += 1 + hash.step(task) / BYTES_PER_STEP;
        if steps >= ELEMS_PER_RED {
            crate::bif::charge(p, (steps / ELEMS_PER_RED) as i64);
            steps %= ELEMS_PER_RED;
            if p.ctx.reds_left <= 0 && !hash.stack.is_empty() {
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
pub(crate) fn phash2_raw(term: Eterm) -> u32 {
    let mut hash = Hash::new(term, false);
    while let Some(task) = hash.stack.pop() {
        hash.step(task);
    }
    hash.value.0
}
