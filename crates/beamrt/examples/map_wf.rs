//! `map_wf`: whether the maps a probed run held are well formed (`U-RT-MAP`, the order and hash
//! premises of `FullRepr.flatMap` / `.hamtMap`), judged by beamrt's own functions. `tools/machev-probe/probe.py` copies the words of
//! every map argument and result out of the running process; this program puts them back at the
//! same addresses and runs `term::cmp_exact`, `map::key_hash` (`hash_term`) and `map::get` on them.
//!
//! * a flat map outside the literal area: its keys strictly increase in `cmp_exact` order; in the
//!   literal area (the compiler keeps the source order): they are distinct;
//! * a HAMT map: a node's bitmap has one bit per child; each key lies at the digits of its hash
//!   (5 bits a level, a collision node after 12 levels); the root's size is the number of keys;
//! * every map: its words are the layout `FullRepr.flatMap` / `.hamtMap` describe (header arity,
//!   small `x << 2 | kind` meta word), and `map::get` finds each key's own value word.
//!
//! Two things the copied words cannot decide, and a map that depends on one is undecided, not accepted:
//! memory the probe did not copy (each map is judged twice, with that memory all zeros and all ones;
//! the answers must agree), and an atom no `A` line names (created at run time after the probe last
//! read beamrt's table: its name, which orders and hashes it, is not known here). Every run first
//! shows, on maps built for it, that the rules alone would accept both.
//!
//! Input (stdin), one record a line, numbers in hex:
//! `A <name bytes>` the program's atoms in order, then those created at run time; `L <start> <end>` a
//! literal area; `M <address> <bytes>` memory; `T <label> <map term>` a map in that memory; `E` judge the `T`s since
//! the last `E`, then drop their memory.
//! Output: a line for each map that is not well formed (`BAD`) or not decided (`UNDECIDED`), then `#MAPWF ...` counts. Every map judged
//! well formed is also changed in ways that break it (two keys, two children, a bitmap bit, the size)
//! and must then be refused.
//! Exit: 0 all well formed; 3 one is not; 2 an unreadable input, or a change that was not refused.

#[cfg(target_os = "linux")]
fn main() {
    linux::main();
}

#[cfg(not(target_os = "linux"))]
fn main() {
    eprintln!("map_wf: maps memory at fixed addresses, on Linux only");
    std::process::exit(2);
}

#[cfg(target_os = "linux")]
mod linux {
    use beamc_core::abi::{self, HDR_MAP};
    use beamrt::term::{cmp_exact, header, header_arity, header_subtag, Eterm};
    use beamrt::{atom, heap, map};
    use std::cmp::Ordering;
    use std::collections::{BTreeMap, BTreeSet};
    use std::io::BufRead;

    const PAGE: usize = 4096;
    /// What memory the probe did not copy holds, in turn.
    const UNCOPIED: [u8; 2] = [0x00, 0xFF];

    fn stop(message: impl std::fmt::Display) -> ! {
        println!("map_wf: {message}");
        std::process::exit(2);
    }

    /// The memory and the maps of one term, as the probe copied them.
    #[derive(Default)]
    struct Copied {
        memory: Vec<(usize, Vec<u8>)>,
        maps: Vec<(String, Eterm)>,
    }

    impl Copied {
        fn mapped(&self, uncopied: u8) -> Memory {
            let mut memory = Memory::default();
            for (at, bytes) in &self.memory {
                memory.put(*at, bytes, uncopied);
            }
            memory
        }
    }

    /// Pages mapped at the addresses of the probed process, unmapped on drop.
    #[derive(Default)]
    struct Memory {
        pages: BTreeSet<usize>,
    }

    impl Memory {
        fn put(&mut self, address: usize, bytes: &[u8], uncopied: u8) {
            for page in (address / PAGE..(address + bytes.len()).div_ceil(PAGE)).map(|p| p * PAGE) {
                if !self.pages.insert(page) {
                    continue;
                }
                // SAFETY: `MAP_FIXED_NOREPLACE` maps the page only where nothing is mapped.
                let at = unsafe {
                    libc::mmap(
                        page as *mut libc::c_void,
                        PAGE,
                        libc::PROT_READ | libc::PROT_WRITE,
                        libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_FIXED_NOREPLACE,
                        -1,
                        0,
                    )
                };
                if at as usize != page {
                    stop(format_args!("the page {page:#x} is taken in this process: run again"));
                }
                unsafe { core::ptr::write_bytes(page as *mut u8, uncopied, PAGE) };
            }
            // SAFETY: the loop mapped every page of the range, writable, owned by this program.
            unsafe { core::ptr::copy_nonoverlapping(bytes.as_ptr(), address as *mut u8, bytes.len()) };
        }
    }

    impl Drop for Memory {
        fn drop(&mut self) {
            for &page in &self.pages {
                unsafe { libc::munmap(page as *mut libc::c_void, PAGE) };
            }
        }
    }

    #[derive(Default)]
    struct Shape {
        flat: bool,
        literal: bool,
        keys: usize,
        nodes: usize,
        collisions: usize,
        /// Addresses of the root's or an inner node's first two child words.
        children: Vec<usize>,
    }

    /// Why a map is not well formed.
    enum Fault {
        Words(String),
        /// These keys are out of order, or this one is not where its hash puts it: an answer that rests
        /// on the names of the atoms in them.
        Keys(String, Vec<Eterm>),
    }

    impl From<String> for Fault {
        fn from(why: String) -> Self {
            Fault::Words(why)
        }
    }

    enum Verdict {
        WellFormed(Shape),
        Bad(String),
        Undecided(&'static str),
    }

    /// Whether one of `work` has an atom at or past `named`, at any depth.
    fn has_unnamed_atom(mut work: Vec<Eterm>, named: u32) -> bool {
        while let Some(t) = work.pop() {
            if t.is_atom() {
                if t.atom_id() >= named {
                    return true;
                }
            } else if t.is_cons() {
                work.extend([t.head(), t.tail()]);
            } else if t.is_boxed()
                && matches!(
                    header_subtag(t.header()),
                    abi::HDR_TUPLE | abi::HDR_MAP | abi::HDR_EXPORT | abi::HDR_EXT_PID | abi::HDR_EXT_PORT | abi::HDR_EXT_REF
                )
            {
                work.extend(t.payload().iter().map(|&w| Eterm(w)));
            }
        }
        false
    }

    /// The keys of a well-formed map.
    fn map_keys(m: Eterm) -> Vec<Eterm> {
        let (mut keys, mut work) = (Vec::new(), vec![m]);
        while let Some(n) = work.pop() {
            let (Ok((kind, x)), words) = (node(n), n.payload()) else { continue };
            match kind {
                0 => keys.extend(words[1..1 + x as usize].iter().map(|&w| Eterm(w))),
                3 => keys.extend(words[1..].iter().step_by(2).map(|&w| Eterm(w))),
                _ => {
                    for &w in &words[if kind == 2 { 2 } else { 1 }..] {
                        let child = Eterm(w);
                        if child.is_cons() { keys.push(child.head()) } else { work.push(child) }
                    }
                }
            }
        }
        keys
    }

    /// Judges every map of `copied` and puts `each` accepted one, still mapped, to the control.
    fn judge(copied: &Copied, named: u32, mut each: impl FnMut(&str, Eterm, &Shape)) -> Vec<Verdict> {
        let answers = |uncopied| -> Vec<Result<Shape, Fault>> {
            let _memory = copied.mapped(uncopied);
            copied.maps.iter().map(|&(_, m)| well_formed(m)).collect()
        };
        let first = answers(UNCOPIED[0]);
        let _memory = copied.mapped(UNCOPIED[1]);
        const UNNAMED: Verdict = Verdict::Undecided("a key has an atom whose name was not read");
        let mut verdicts = Vec::new();
        for (first, (label, m)) in first.into_iter().zip(&copied.maps) {
            verdicts.push(match (first, well_formed(*m)) {
                (Ok(_), Ok(_)) if has_unnamed_atom(map_keys(*m), named) => UNNAMED,
                (Ok(_), Ok(shape)) => {
                    each(label, *m, &shape);
                    Verdict::WellFormed(shape)
                }
                (Err(_), Err(Fault::Keys(_, keys))) if has_unnamed_atom(keys.clone(), named) => UNNAMED,
                (Err(_), Err(Fault::Words(why) | Fault::Keys(why, _))) => Verdict::Bad(why),
                _ => Verdict::Undecided("the answer depends on memory the probe did not copy"),
            });
        }
        verdicts
    }

    /// Two flat maps whose keys the rules alone would accept in the stored order, and that must come
    /// out undecided: a key whose bytes were not copied, and an atom the program does not name.
    fn undecided_when_unknown(named: u32) {
        const AT: usize = 0x3_1000_0000;
        let boxed = |at: usize| at as u64 + 2;
        let words = |ws: &[u64]| ws.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>();
        let small = |v: i64| Eterm::small(v).0;
        let flat = |k0: u64, k1: u64| words(&[header(HDR_MAP, 5), small(2 << 2), k0, k1, small(1), small(2)]);
        // <<"a">> copied in full, and an 8-byte binary of which only the header and size were
        let (known, unread) = (AT + 0x100, AT + 0x200);
        let bytes = Copied {
            memory: vec![
                (AT, flat(boxed(known), boxed(unread))),
                (known, words(&[header(abi::HDR_HEAP_BIN, 2), 8, u64::from(b'a')])),
                (unread, words(&[header(abi::HDR_HEAP_BIN, 2), 64])),
            ],
            maps: vec![(String::new(), Eterm(boxed(AT)))],
        };
        let atoms = |k0: u32, k1: u32| Copied {
            memory: vec![(AT, flat(Eterm::from_atom(k0).0, Eterm::from_atom(k1).0))],
            maps: vec![(String::new(), Eterm(boxed(AT)))],
        };
        // the same keys the other way round, which the rules alone refuse: no more decided
        if !matches!(judge(&atoms(0, named), named, |_, _, _| ())[..], [Verdict::Undecided(_)]) {
            stop("control: the map with an unnamed atom second is not undecided");
        }
        for (what, copied) in [("uncopied bytes", bytes), ("an unnamed atom", atoms(named, 0))] {
            {
                let _memory = copied.mapped(UNCOPIED[1]);
                if well_formed(copied.maps[0].1).is_err() {
                    stop(format_args!("control: the rules alone refuse the map with {what}"));
                }
            }
            if !matches!(judge(&copied, named, |_, _, _| ())[..], [Verdict::Undecided(_)]) {
                stop(format_args!("control: the map with {what} is not undecided"));
            }
        }
    }

    /// The kind and `x` of a map node whose header and meta words have the layout.
    fn node(m: Eterm) -> Result<(i64, i64), String> {
        if !m.is_boxed() || header_subtag(m.header()) != HDR_MAP || header_arity(m.header()) == 0 {
            return Err(format!("{:#x} is no map node", m.0));
        }
        let meta = m.word_term(0);
        if !meta.is_small() || meta.small_value() < 0 {
            return Err(format!("the meta word {:#x} is no small", meta.0));
        }
        Ok((meta.small_value() & 3, meta.small_value() >> 2))
    }

    fn want_arity(m: Eterm, words: usize) -> Result<(), String> {
        let arity = header_arity(m.header());
        if arity == words { Ok(()) } else { Err(format!("a node of {arity} words, its meta word says {words}")) }
    }

    fn found(m: Eterm, k: Eterm, v: Eterm) -> Result<(), String> {
        match map::get(m, k) {
            Some(x) if x.0 == v.0 => Ok(()),
            other => Err(format!("map::get of the key {:#x} gives {other:?}, its entry has {:#x}", k.0, v.0)),
        }
    }

    fn well_formed(m: Eterm) -> Result<Shape, Fault> {
        let mut shape = Shape { literal: heap::is_literal(m.ptr_addr()), ..Shape::default() };
        let (kind, x) = node(m)?;
        if kind == 0 {
            let n = x as usize;
            want_arity(m, 1 + 2 * n)?;
            let keys: Vec<Eterm> = (0..n).map(|i| m.word_term(1 + i)).collect();
            let mut sorted = keys.clone();
            if shape.literal {
                sorted.sort_by(|a, b| cmp_exact(*a, *b));
            }
            if let Some(i) = sorted.windows(2).position(|k| cmp_exact(k[0], k[1]) != Ordering::Less) {
                let why = format!("key {i} is not below the next one ({:#x}, {:#x})", sorted[i].0, sorted[i + 1].0);
                return Err(Fault::Keys(why, vec![sorted[i], sorted[i + 1]]));
            }
            for (i, &k) in keys.iter().enumerate() {
                found(m, k, m.word_term(1 + n + i))?;
            }
            shape.flat = true;
            shape.keys = n;
            shape.nodes = 1;
            return Ok(shape);
        }
        if kind != 2 {
            return Err(format!("a root of kind {kind}").into());
        }
        // (node, level, the hash digits above it)
        let mut work = vec![(m, 0u32, 0u64)];
        let at_digits = |k: Eterm, levels: u32, digits: u64| {
            let hash = map::key_hash(k) & (u64::MAX >> (64 - 5 * levels));
            if hash == digits {
                return Ok(());
            }
            Err(Fault::Keys(format!("the key {:#x} hashes to the digits {hash:#x}, it lies at {digits:#x}", k.0), vec![k]))
        };
        while let Some((n, level, digits)) = work.pop() {
            let (kind, x) = node(n)?;
            shape.nodes += 1;
            if level == 12 {
                if kind != 3 || x < 2 {
                    return Err(format!("a node of kind {kind} with {x} entries under all 12 levels").into());
                }
                want_arity(n, 1 + 2 * x as usize)?;
                shape.collisions += 1;
                for i in 0..x as usize {
                    let (k, v) = (n.word_term(1 + 2 * i), n.word_term(2 + 2 * i));
                    at_digits(k, 12, digits)?;
                    found(m, k, v)?;
                    shape.keys += 1;
                }
                continue;
            }
            let first = if level == 0 { 2 } else { 1 };
            if kind != if level == 0 { 2 } else { 1 } {
                return Err(format!("a node of kind {kind} at level {level}").into());
            }
            let bitmap = u32::try_from(x).map_err(|_| format!("the bitmap {x:#x} is over 32 bits"))?;
            want_arity(n, first + bitmap.count_ones() as usize)?;
            if bitmap.count_ones() > 1 && shape.children.is_empty() {
                shape.children = vec![n.ptr_addr() + 8 * (1 + first), n.ptr_addr() + 8 * (2 + first)];
            }
            for (i, bit) in (0..32u64).filter(|b| bitmap >> b & 1 == 1).enumerate() {
                let (child, path) = (n.word_term(first + i), digits | bit << (5 * level));
                if child.is_cons() {
                    at_digits(child.head(), level + 1, path)?;
                    found(m, child.head(), child.tail())?;
                    shape.keys += 1;
                } else {
                    work.push((child, level + 1, path));
                }
            }
        }
        let size = m.word_term(1);
        if !size.is_small() || size.small_value() != shape.keys as i64 {
            return Err(format!("the root's size word is {:#x}, it has {} keys", size.0, shape.keys).into());
        }
        Ok(shape)
    }

    /// Changes `m` in each way that breaks it, asks again, and undoes the change: how many ways there
    /// were, or the one that was accepted.
    fn refused_when_changed(m: Eterm, shape: &Shape) -> Result<usize, String> {
        let base = m.ptr_addr();
        let word = |at: usize| unsafe { *(at as *const u64) };
        let set = |at: usize, v: u64| unsafe { *(at as *mut u64) = v };
        let mut edits: Vec<(&str, Vec<(usize, u64)>)> = Vec::new();
        let swap = |a: usize, b: usize| vec![(a, word(b)), (b, word(a))];
        if shape.flat {
            let keys = base + 16;
            if shape.keys > 1 && shape.literal {
                edits.push(("the first key repeated", vec![(keys + 8, word(keys))]));
            } else if shape.keys > 1 {
                edits.push(("the first two keys swapped", swap(keys, keys + 8)));
            }
            edits.push(("one more key in the meta word", vec![(base + 8, word(base + 8) + (4 << 4))]));
        } else {
            if let [a, b] = shape.children[..] {
                edits.push(("two children swapped", swap(a, b)));
            }
            let bitmap = word(base + 8) >> 6;
            // the lowest child one slot further, the number of bits kept
            if let Some(bit) = (0..31).find(|b| bitmap >> b & 3 == 1) {
                edits.push(("a bitmap bit moved", vec![(base + 8, word(base + 8) ^ (3 << (6 + bit)))]));
            }
            edits.push(("the size one more", vec![(base + 16, word(base + 16) + (1 << 4))]));
        }
        for (what, edit) in &edits {
            let old: Vec<(usize, u64)> = edit.iter().map(|&(at, _)| (at, word(at))).collect();
            edit.iter().for_each(|&(at, v)| set(at, v));
            let accepted = well_formed(m).is_ok();
            old.iter().for_each(|&(at, v)| set(at, v));
            if accepted {
                return Err(what.to_string());
            }
        }
        Ok(edits.len())
    }

    pub fn main() {
        let hex = |s: &str| usize::from_str_radix(s, 16).unwrap_or_else(|_| stop(format_args!("not a number: {s}")));
        let bytes = |s: &str| -> Vec<u8> {
            s.as_bytes().chunks(2).map(|p| std::str::from_utf8(p).ok().and_then(|p| u8::from_str_radix(p, 16).ok()).unwrap_or_else(|| stop("odd bytes"))).collect()
        };
        let mut names: Vec<String> = Vec::new();
        let mut registered = false;
        let mut copied = Copied::default();
        let mut count: BTreeMap<&str, usize> = BTreeMap::new();
        let mut changes_refused = 0;
        for line in std::io::stdin().lock().lines() {
            let line = line.unwrap_or_else(|e| stop(e));
            let fields: Vec<&str> = line.split(' ').collect();
            if fields[0] != "A" && !registered {
                let names: Vec<&str> = names.iter().map(String::as_str).collect();
                if let Err(e) = atom::register_program_atoms(0, &names) {
                    stop(format_args!("the program's atoms do not register in order: {e:?}"));
                }
                registered = true;
                undecided_when_unknown(names.len() as u32);
            }
            match fields[..] {
                ["A", name] if !registered => names.push(String::from_utf8(bytes(name)).unwrap_or_else(|e| stop(e))),
                ["L", start, end] => heap::register_literal_area(hex(start), hex(end) - hex(start)),
                ["M", at, data] => copied.memory.push((hex(at), bytes(data))),
                ["T", label, term] => copied.maps.push((label.to_string(), Eterm(hex(term) as u64))),
                ["E"] => {
                    let copied = std::mem::take(&mut copied);
                    let verdicts = judge(&copied, names.len() as u32, |label, m, shape| match refused_when_changed(m, shape) {
                        Ok(n) => changes_refused += n,
                        Err(what) => stop(format_args!("control: {label} {:#x} still passes with {what}", m.0)),
                    });
                    for ((label, m), verdict) in copied.maps.iter().zip(verdicts) {
                        *count.entry("maps").or_default() += 1;
                        let shape = match verdict {
                            Verdict::WellFormed(shape) => shape,
                            Verdict::Bad(why) => {
                                *count.entry("bad").or_default() += 1;
                                println!("BAD {label} {:#x}: {why}", m.0);
                                continue;
                            }
                            Verdict::Undecided(why) => {
                                *count.entry("undecided").or_default() += 1;
                                println!("UNDECIDED {label} {:#x}: {why}", m.0);
                                continue;
                            }
                        };
                        let kind = match (shape.flat, shape.literal) {
                            (true, false) => "flat",
                            (true, true) => "flat_literal",
                            (false, _) => "hamt",
                        };
                        *count.entry(kind).or_default() += 1;
                        *count.entry("keys").or_default() += shape.keys;
                        *count.entry("nodes").or_default() += shape.nodes;
                        *count.entry("collisions").or_default() += shape.collisions;
                    }
                }
                _ => stop(format_args!("not a record: {}", &line[..line.len().min(80)])),
            }
        }
        if !copied.maps.is_empty() {
            stop("the input ends inside a term");
        }
        let of = |k: &str| count.get(k).copied().unwrap_or(0);
        println!(
            "#MAPWF maps={} flat={} flat_literal={} hamt={} nodes={} collisions={} keys={} changes_refused={} undecided={} bad={}",
            of("maps"), of("flat"), of("flat_literal"), of("hamt"), of("nodes"), of("collisions"), of("keys"), changes_refused, of("undecided"), of("bad")
        );
        std::process::exit(if of("bad") > 0 { 3 } else { 0 });
    }
}
