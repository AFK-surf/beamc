//! The hash of a term within this instance: the same for equal terms (`=:=`), wherever they are.
//!
//! [`hash_quick`] does what is small and not deep. The rest is for a [`Hashing`], which has all that it still
//! has to go through on a stack of its own, and so can stop after any part and go on from there.

use super::*;
use crate::map::{node_entries, NodeEntries};

/// Bitstrings that take more time are hashed by a [`Hashing`] ([`scope::WORD`]).
pub(super) const SHORT: u64 = scope::WIDE_BYTES as u64;
pub(crate) const A_LOOK: u64 = SHORT;

#[inline]
pub(super) fn mix(h: u64, v: u64) -> u64 {
    let x = (h ^ v).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    x ^ (x >> 29)
}

#[inline(never)]
fn hash_atom_into(mut h: u64, id: u32) -> u64 {
    let n = atom::name(id).unwrap_or("");
    h = mix(h, 0xA7);
    let (words, tail) = n.as_bytes().as_chunks::<8>();
    for &word in words {
        h = mix(h, u64::from_le_bytes(word));
    }
    if !tail.is_empty() {
        let mut word = [0; 8];
        word[..tail.len()].copy_from_slice(tail);
        h = mix(h, u64::from_le_bytes(word));
    }
    mix(h, n.len() as u64)
}

#[inline]
fn hash_tuple_header(h: u64, subtag: u64, arity: usize) -> u64 {
    mix(h, subtag | ((arity as u64) << 8))
}

#[inline]
fn hash_ref(mut h: u64, words: &[u32; 5], len: usize) -> u64 {
    let len = ref_effective_len(words, len);
    h = mix(h, abi::HDR_REF | ((len as u64) << 8));
    for &word in &words[..len] {
        h = mix(h, word as u64);
    }
    h
}

/// Of a number: all of its words.
#[inline]
fn hash_payload(h: u64, t: Eterm) -> u64 {
    t.payload().iter().fold(hash_tuple_header(h, t.subtag(), t.arity()), |h, &word| mix(h, word))
}

/// What a bitstring's hash begins with, before what it holds.
#[inline]
fn hash_bitstring_header(h: u64, bits: u64) -> u64 {
    mix(mix(h, abi::HDR_HEAP_BIN), bits)
}

/// `bits` that begin at bit `off` of `base`, by the 64 from there.
#[inline]
fn hash_bits(mut h: u64, base: *const u8, off: u64, bits: u64) -> u64 {
    if off.is_multiple_of(8) {
        if bits == 0 {
            return h;
        }
        // SAFETY: parts identifies a live binary and these bytes lie wholly within its view.
        let bytes = unsafe {
            core::slice::from_raw_parts(base.add((off / 8) as usize), (bits / 8) as usize)
        };
        let (words, tail) = bytes.as_chunks::<8>();
        for &word in words {
            h = mix(h, u64::from_le_bytes(word));
        }
        if !tail.is_empty() || !bits.is_multiple_of(8) {
            let mut word = [0; 8];
            word[..tail.len()].copy_from_slice(tail);
            let remaining = (bits % 8) as u32;
            if remaining != 0 {
                let last =
                    crate::binary::read_bits(base, off + bits - u64::from(remaining), remaining);
                word[tail.len()] = (last << (8 - remaining)) as u8;
            }
            h = mix(h, u64::from_le_bytes(word));
        }
    } else {
        let mut i = 0;
        while i < bits {
            let n = (bits - i).min(64) as u32;
            let word = crate::binary::read_bits(base, off + i, n) << (64 - n);
            h = mix(h, u64::from_le_bytes(word.to_be_bytes()));
            i += u64::from(n);
        }
    }
    h
}

/// VM-local structural 64-bit hash: equal (`=:=`) terms hash equally regardless of heap location.
/// Immediate atoms use their interned IDs, which are stable within the VM.
/// The explicit work stack spills for deep terms, so nesting cannot overflow the OS stack.
pub fn hash_term(t: Eterm, seed: u64) -> u64 {
    finalize_hash(hash_term_raw(t, seed))
}

#[inline]
pub(super) fn finalize_hash(hash: u64) -> u64 {
    // Shards and HAMT levels use the low bits. Mix the upper half into them.
    let wide = u128::from(hash) * 0x9E37_79B9_7F4A_7C15_u128;
    (wide as u64) ^ ((wide >> 64) as u64)
}

#[inline]
fn hash_term_raw(t: Eterm, seed: u64) -> u64 {
    match hash_quick(t, seed, &mut { SHORT }) {
        Ok(h) => h,
        Err(left) => left.finish(),
    }
}

/// [`hash_term`] if a quick look settles it, of which `room` is what it may go through ([`A_LOOK`]) and has left.
#[inline(never)]
pub(crate) fn hash_at_a_look(t: Eterm, seed: u64, room: &mut u64) -> Option<u64> {
    if t.is_immed() {
        return Some(finalize_hash(hash_immediate(t, seed)));
    }
    hash_quick(t, seed, room).ok().map(finalize_hash)
}

/// [`Hashing::go_on`] in a scope with a limit, by whoever cannot stop and come back.
pub(crate) fn hash_metered(hashing: &mut Hashing, gone: u64) -> Option<u64> {
    hashing.go_on(Meter::having_gone(gone).paced())
}

#[inline]
fn first_hash(seed: u64) -> u64 {
    seed ^ 0xA076_1D64_78BD_642F
}

#[inline]
fn hash_immediate(t: Eterm, seed: u64) -> u64 {
    mix(first_hash(seed), t.0)
}

/// The hash of `t`, but for [`finalize_hash`], or what is left of a term that is large or deep. It takes from `room`
/// what it goes through ([`scope::WORD`]).
#[inline(always)]
pub(super) fn hash_quick(t: Eterm, seed: u64, room: &mut u64) -> Result<u64, Left> {
    let init = first_hash(seed);
    hash_quick_from(t, init, init, room)
}

/// The same after what has come to `from`.
#[inline(always)]
fn hash_quick_from(t: Eterm, init: u64, from: u64, room: &mut u64) -> Result<u64, Left> {
    if t.is_immed() {
        return Ok(mix(from, t.0));
    }
    let had = *room;
    let left = |term, siblings, h, room: u64| Left { term, siblings, init, h, gone: had - room };
    if t.is_tuple() {
        let mut words = t.payload();
        let much = words.len() as u64 * scope::WORD;
        if much > *room {
            return Err(left(t, &[], from, had));
        }
        *room -= much;
        let mut h = hash_tuple_header(from, abi::HDR_TUPLE, words.len());
        while let Some((&word, rest)) = words.split_first() {
            let child = Eterm(word);
            if child.is_immed() {
                h = mix(h, word);
            } else {
                let short = if child.is_bitstring() { hash_short(h, child, room) } else { None };
                let Some(next) = short else {
                    return Err(left(child, rest, h, *room));
                };
                h = next;
            }
            words = rest;
        }
        return Ok(h);
    }
    if t.is_bitstring() {
        return hash_short(from, t, room).ok_or_else(|| left(t, &[], from, had));
    }
    Err(left(t, &[], from, had))
}

impl Glance {
    /// [`hash_term`] of a term that is small and not deep.
    #[inline]
    pub(crate) fn hash(&mut self, t: Eterm, seed: u64) -> Option<u64> {
        hash_at_a_look(t, seed, self.room())
    }

    /// The same of a term of any depth.
    #[inline(always)]
    pub(crate) fn hash_deep(&mut self, t: Eterm, seed: u64) -> Option<u64> {
        match hash_quick(t, seed, self.room()) {
            Ok(h) => Some(finalize_hash(h)),
            Err(left) => self.hash_left(left),
        }
    }

    #[inline(never)]
    fn hash_left(&mut self, left: Left) -> Option<u64> {
        match left.hash_last(self.room()) {
            Ok(h) => Some(finalize_hash(h)),
            Err(left) => self.go_on(|walk| left.hashing().finish(walk)),
        }
    }
}

/// Goes through a bitstring if it takes no more than there is `room` for.
#[inline]
fn hash_short(h: u64, term: Eterm, room: &mut u64) -> Option<u64> {
    let (base, off, bits) = crate::binary::parts(term);
    *room = room.checked_sub(if off.is_multiple_of(8) { bits / 8 } else { bits })?;
    Some(hash_bits(hash_bitstring_header(h, bits), base, off, bits))
}

/// Where a quick look came to something large or deep.
#[derive(Clone, Copy)]
pub(super) struct Left {
    term: Eterm,
    siblings: &'static [u64],
    init: u64,
    h: u64,
    gone: u64,
}

impl Left {
    /// Goes on as long as each that is not quick to hash is the last one of the one before: the hash, or what is
    /// left then.
    fn hash_last(mut self, room: &mut u64) -> Result<u64, Self> {
        while self.siblings.is_empty() {
            if self.term.is_cons() {
                let (mut list, mut h, mut left) = (self.term, self.h, *room);
                while list.is_cons() {
                    let head = list.head();
                    if !head.is_immed() || left < 2 * scope::WORD {
                        break;
                    }
                    left -= 2 * scope::WORD;
                    h = mix(mix(h, 0x11), head.0);
                    list = list.tail();
                }
                (self.term, self.h, *room) = (list, h, left);
                if list.is_cons() {
                    break;
                }
            }
            let t = self.term;
            // (These are of a few words.)
            if t.has_subtag(abi::HDR_FLOAT) {
                return Ok(hash_payload(self.h, t));
            }
            if t.has_subtag(abi::HDR_REF) {
                let (words, len) = local_ref_words(t);
                return Ok(hash_ref(self.h, &words, len));
            }
            match hash_quick_from(t, self.init, self.h, room) {
                Err(left) if left.term != t => self = left,
                settled => return settled,
            }
        }
        Err(self)
    }

    pub(super) fn hashing(self) -> Hashing {
        let Self { term, siblings, init, h, .. } = self;
        Hashing { stack: InlineStack::new(), cur: Some(term), siblings, init, h, map_acc: 0 }
    }

    #[inline(never)]
    fn finish(self) -> u64 {
        let gone = self.gone;
        let mut hashing = self.hashing();
        let h = match scope::confined() {
            None => hashing.go_on(&mut Paced::free()),
            Some(confined) => (confined.hash)(&mut hashing, gone),
        };
        // (Nobody sees what a scope that ends gives up with.)
        h.unwrap_or(hashing.h)
    }
}

#[derive(Clone, Copy)]
enum HashFrame {
    Term(Eterm),
    Terms(&'static [u64]),
    /// A bitstring of which so many bits were gone through.
    Bits(Eterm, u64),
    MapEntries(NodeEntries),
    MapValue(Eterm),
    MapPair(u64),
    // Pair hashes are combined without depending on entry order or HAMT shape.
    // Save the enclosing map's partial sum while hashing this nested map.
    MapEnd {
        base: u64,
        size: u64,
        outer_acc: u64,
    },
}

#[inline]
fn defer_hash_siblings(stack: &mut InlineStack<HashFrame>, words: &mut &'static [u64]) {
    if !words.is_empty() {
        stack.push(HashFrame::Terms(core::mem::take(words)));
    }
}

/// The hash of a term that has gone some way.
pub(crate) struct Hashing {
    stack: InlineStack<HashFrame>,
    /// Comes next, and then these.
    cur: Option<Eterm>,
    siblings: &'static [u64],
    /// What the hash of each key and value begins with.
    init: u64,
    h: u64,
    map_acc: u64,
}

impl Hashing {
    pub(crate) fn of(t: Eterm, seed: u64) -> Self {
        let init = first_hash(seed);
        Left { term: t, siblings: &[], init, h: init, gone: 0 }.hashing()
    }

    /// The hash ([`hash_term`]) as [`Hashing::go_on`].
    pub(crate) fn finish(&mut self, walk: &mut Paced) -> Option<u64> {
        self.go_on(walk).map(finalize_hash)
    }

    /// The hash, but for [`finalize_hash`]; `None` if `walk` stops before all was gone through: the next one goes
    /// on from there.
    pub(crate) fn go_on(&mut self, walk: &mut Paced) -> Option<u64> {
        let Self { stack, init, .. } = self;
        let init = *init;
        let (mut cur, mut siblings, mut h, mut map_acc) = (self.cur.take(), self.siblings, self.h, self.map_acc);
        loop {
            if !walk.more() {
                (self.cur, self.siblings, self.h, self.map_acc) = (cur, siblings, h, map_acc);
                return None;
            }
            let term = if let Some(x) = cur.take() {
                x
            } else if let Some((&first, rest)) = siblings.split_first() {
                siblings = rest;
                if Eterm(first).is_immed() {
                    walk.words(1);
                    h = mix(h, first);
                    continue;
                }
                Eterm(first)
            } else {
                match stack.pop() {
                    Some(HashFrame::Term(x)) => x,
                    Some(HashFrame::Terms(words)) => {
                        siblings = words;
                        continue;
                    }
                    Some(HashFrame::Bits(term, from)) => {
                        let (base, off, bits) = crate::binary::parts(term);
                        let n = (bits - from).min(scope::STRETCH_BITS);
                        walk.took_bits(n, off.is_multiple_of(8));
                        h = hash_bits(h, base, off + from, n);
                        if from + n != bits {
                            stack.push(HashFrame::Bits(term, from + n));
                        }
                        continue;
                    }
                    Some(HashFrame::MapEntries(entries)) => {
                        walk.words(2);
                        let (key, value) = match entries {
                            NodeEntries::Flat(keys, values) => {
                                let (Some((&k, keys)), Some((&v, values))) =
                                    (keys.split_first(), values.split_first())
                                else {
                                    continue;
                                };
                                if !keys.is_empty() {
                                    stack.push(HashFrame::MapEntries(NodeEntries::Flat(keys, values)));
                                }
                                (Eterm(k), Eterm(v))
                            }
                            NodeEntries::Collision(entries) => {
                                let Some((&[k, v], rest)) = entries.split_first() else {
                                    continue;
                                };
                                if !rest.is_empty() {
                                    stack.push(HashFrame::MapEntries(NodeEntries::Collision(rest)));
                                }
                                (Eterm(k), Eterm(v))
                            }
                            NodeEntries::Children(children) => {
                                let Some((&child, rest)) = children.split_first() else {
                                    continue;
                                };
                                if !rest.is_empty() {
                                    stack.push(HashFrame::MapEntries(NodeEntries::Children(rest)));
                                }
                                let child = Eterm(child);
                                if !child.is_cons() {
                                    stack.push(HashFrame::MapEntries(node_entries(child)));
                                    continue;
                                }
                                (child.head(), child.tail())
                            }
                        };
                        stack.push(HashFrame::MapValue(value));
                        h = init;
                        cur = Some(key);
                        continue;
                    }
                    Some(HashFrame::MapValue(value)) => {
                        stack.push(HashFrame::MapPair(h));
                        h = init;
                        cur = Some(value);
                        continue;
                    }
                    Some(HashFrame::MapPair(key_hash)) => {
                        map_acc = map_acc.wrapping_add(
                            (key_hash ^ h.rotate_left(17)).wrapping_mul(0x9E37_79B9_7F4A_7C15),
                        );
                        continue;
                    }
                    Some(HashFrame::MapEnd {
                        base,
                        size,
                        outer_acc,
                    }) => {
                        h = base ^ map_acc ^ size;
                        map_acc = outer_acc;
                        continue;
                    }
                    None => return Some(h),
                }
            };
            if term.is_immed() {
                walk.words(1);
                h = mix(h, term.0);
                continue;
            }
            if term.is_cons() {
                // Fast loop along flat spines of immediate heads without pushing to the stack.
                let mut list = term;
                loop {
                    walk.words(2);
                    h = mix(h, 0x11);
                    let hd = list.head();
                    let tl = list.tail();
                    if hd.is_immed() {
                        h = mix(h, hd.0);
                        if tl.is_cons() && walk.more() {
                            list = tl;
                            continue;
                        }
                        cur = Some(tl);
                        break;
                    } else {
                        defer_hash_siblings(stack, &mut siblings);
                        stack.push(HashFrame::Term(tl));
                        cur = Some(hd);
                        break;
                    }
                }
                continue;
            }
            walk.words(1);
            let hdr = term.header();
            let st = header_subtag(hdr);
            match st {
                abi::HDR_TUPLE | abi::HDR_EXPORT => {
                    let payload = term.payload();
                    h = hash_tuple_header(h, st, payload.len());
                    if !payload.is_empty() {
                        defer_hash_siblings(stack, &mut siblings);
                        siblings = payload;
                    }
                }
                abi::HDR_EXT_PID => {
                    // Hash identically to local immediate PIDs without depending on mutable
                    // `(local_node, local_creation)` so keys stay valid across `net_kernel:start`.
                    let (_, id, serial, _) = ext_pid_parts(term);
                    let id = ((serial as u64) << 32) | id as u64;
                    h = mix(h, Eterm::from_pid(id).0);
                }
                abi::HDR_EXT_PORT => {
                    let (_, id, _) = ext_port_parts(term);
                    h = mix(h, Eterm::from_port(id).0);
                }
                abi::HDR_EXT_REF => {
                    let (_, _, words, len) = ext_ref_parts(term);
                    h = hash_ref(h, &words, len);
                }
                abi::HDR_REF => {
                    let (words, len) = local_ref_words(term);
                    h = hash_ref(h, &words, len);
                }
                abi::HDR_NATIVE_RECORD => {
                    let n = crate::record::field_count(term);
                    h = mix(h, st | ((n as u64) << 8));
                    h = hash_atom_into(h, crate::record::module(term).atom_id());
                    h = hash_atom_into(h, crate::record::name(term).atom_id());
                    h = mix(h, u64::from(crate::record::exported(term)));
                    for i in 0..n {
                        h = hash_atom_into(h, crate::record::field(term, i).atom_id());
                    }
                    if n > 0 {
                        defer_hash_siblings(stack, &mut siblings);
                        siblings = crate::record::values(term);
                    }
                }
                abi::HDR_MAP => {
                    let n = crate::map::size(term);
                    h = mix(h, st | ((n as u64) << 8));
                    if n != 0 {
                        defer_hash_siblings(stack, &mut siblings);
                        stack.push(HashFrame::MapEnd {
                            base: h,
                            size: n as u64,
                            outer_acc: map_acc,
                        });
                        stack.push(HashFrame::MapEntries(node_entries(term)));
                        map_acc = 0;
                    }
                }
                abi::HDR_FUN => {
                    let fe_ptr = term.word(0) as *const FunEntry;
                    let fe = unsafe { &*fe_ptr };
                    h = mix(h, st | ((term.arity() as u64) << 8));
                    h = hash_atom_into(h, Eterm(fe.module).atom_id());
                    h = mix(h, ((fe.index as u64) << 32) | fe.uniq as u64);
                    let u16 = crate::program::fun_entry_uniq16(fe);
                    h = mix(h, u64::from_le_bytes(u16[0..8].try_into().unwrap()));
                    h = mix(h, u64::from_le_bytes(u16[8..16].try_into().unwrap()));
                    h = mix(h, fe.arity as u64);
                    let free = &term.payload()[1..];
                    if !free.is_empty() {
                        defer_hash_siblings(stack, &mut siblings);
                        siblings = free;
                    }
                }
                abi::HDR_REFC_BIN | abi::HDR_HEAP_BIN | abi::HDR_SUB_BIN => {
                    let (base, off, bits) = crate::binary::parts(term);
                    h = hash_bitstring_header(h, bits);
                    if bits > 8 * SHORT {
                        defer_hash_siblings(stack, &mut siblings);
                        stack.push(HashFrame::Bits(term, 0));
                    } else {
                        walk.took_bits(bits, off.is_multiple_of(8));
                        h = hash_bits(h, base, off, bits);
                    }
                }
                abi::HDR_RESOURCE_BIN => {
                    let (words, len) = resource_ref_words(term);
                    h = hash_ref(h, &words, len);
                }
                _ => {
                    // Bignums, floats: raw payload identity.
                    walk.words(term.arity());
                    h = hash_payload(h, term);
                }
            }
        }
    }
}
