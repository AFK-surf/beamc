//! Sets of characters: what the classes, properties and case rules of PCRE stand for. A character is
//! a code point, or a byte where the text is not UTF-8.

use std::collections::BTreeMap;
use std::sync::Arc;
use regex_syntax::hir::{Class, ClassUnicode, ClassUnicodeRange, HirKind};

/// Ranges in order, with others between any two of them.
pub(super) type Ranges = Vec<(u32, u32)>;

/// The same for those that have it in common.
pub(super) type SharedRanges = Arc<[(u32, u32)]>;

/// The last character there is, and the last byte.
pub(super) const LAST: u32 = 0x10_FFFF;
pub(super) const LAST_BYTE: u32 = 0xFF;

const ASCII_WORD: &[(u32, u32)] = &[(0x30, 0x39), (0x41, 0x5A), (0x5F, 0x5F), (0x61, 0x7A)];
/// Horizontal and vertical space.
pub(super) const HORIZONTAL: &[(u32, u32)] =
    &[(9, 9), (0x20, 0x20), (0xA0, 0xA0), (0x1680, 0x1680), (0x180E, 0x180E), (0x2000, 0x200A), (0x202F, 0x202F), (0x205F, 0x205F), (0x3000, 0x3000)];
pub(super) const VERTICAL: &[(u32, u32)] = &[(0x0A, 0x0D), (0x85, 0x85), (0x2028, 0x2029)];

/// Characters that are written in several cases are all in these, a few thousand
/// (`every_letter_with_cases_is_where_they_are_looked_for`). Folding looks at each character it is
/// given, and there are sets of a million.
const CASED: &[(u32, u32)] = &[
    (0x41, 0x5A), (0x61, 0x7A), (0xB5, 0x587), (0x10A0, 0x10FF), (0x13A0, 0x13FD), (0x1C80, 0x1CBF), (0x1D79, 0x1D8E), (0x1E00, 0x1FFF),
    (0x2126, 0x2184), (0x24B6, 0x24E9), (0x2C00, 0x2D2D), (0xA640, 0xA7FF), (0xAB53, 0xABBF), (0xFB05, 0xFB06), (0xFF21, 0xFF5A),
    (0x10400, 0x104FB), (0x10570, 0x105BC), (0x10C80, 0x10CFF), (0x10D50, 0x10D85), (0x118A0, 0x118DF), (0x16E40, 0x16ED3), (0x1E900, 0x1E943),
];

/// The character at `at`, where one of more bytes than one begins, and the bytes it takes.
#[inline(always)]
pub(super) fn wide(bytes: &[u8], at: usize) -> (u32, usize) {
    // UTF-8, and `at` is where a character begins: what it says follows is there.
    let byte = |i: usize| u32::from(bytes[at + i]) & 0x3F;
    match bytes[at] {
        first @ ..0xE0 => ((u32::from(first) & 0x1F) << 6 | byte(1), 2),
        first @ ..0xF0 => ((u32::from(first) & 0xF) << 12 | byte(1) << 6 | byte(2), 3),
        first => ((u32::from(first) & 7) << 18 | byte(1) << 12 | byte(2) << 6 | byte(3), 4),
    }
}

/// The first 256 characters, a bit each.
pub(super) type Low = [u64; 4];

pub(super) struct Set {
    pub ranges: SharedRanges,
    /// Those of the first 256 characters that are in it.
    pub low: Low,
}

impl Set {
    pub(super) fn new(ranges: SharedRanges) -> Self {
        let mut low = [0; 4];
        for &(from, to) in ranges.iter().take_while(|range| range.0 < 256) {
            for c in from..=to.min(255) {
                low[c as usize / 64] |= 1 << (c % 64);
            }
        }
        Self { ranges, low }
    }

    #[inline(always)]
    pub(super) fn has(&self, c: u32) -> bool {
        match self.low.get(c as usize / 64) {
            Some(bits) => bits >> (c % 64) & 1 != 0,
            None => contains(&self.ranges, c),
        }
    }
}

/// Ranges that come one after the other. However many there are, putting them in order is no work
/// that is left to the end.
#[derive(Default)]
pub(super) struct Gathered {
    few: Ranges,
    /// Where each begins, and ends: they are tidy.
    many: BTreeMap<u32, u32>,
}

/// Ranges that are put in order at once.
const FEW: usize = 256;

impl Gathered {
    pub(super) fn add(&mut self, range: (u32, u32)) {
        self.few.push(range);
        if self.few.len() >= FEW {
            tidy(&mut self.few);
            // It pays only where they stay many.
            if self.few.len() >= FEW / 2 {
                self.join();
            }
        }
    }

    fn join(&mut self) {
        for (mut from, mut to) in self.few.drain(..) {
            while let Some((&a, &b)) = self.many.range(..=to.saturating_add(1)).next_back() {
                if b.saturating_add(1) < from {
                    break;
                }
                (from, to) = (from.min(a), to.max(b));
                self.many.remove(&a);
            }
            self.many.insert(from, to);
        }
    }

    /// How many there are, or a few more.
    pub(super) fn len(&self) -> usize {
        self.many.len() + self.few.len()
    }

    /// All of them, tidy.
    pub(super) fn finish(mut self) -> Ranges {
        if self.many.is_empty() {
            tidy(&mut self.few);
            return self.few;
        }
        self.join();
        self.many.into_iter().collect()
    }
}

/// Puts ranges in order and joins those that touch.
pub(super) fn tidy(ranges: &mut Ranges) {
    if ranges.array_windows().all(|[a, b]| a.1.saturating_add(1) < b.0) {
        return;
    }
    ranges.sort_unstable();
    let mut kept = 0;
    for i in 1..ranges.len() {
        let next = ranges[i];
        if next.0 <= ranges[kept].1.saturating_add(1) {
            ranges[kept].1 = ranges[kept].1.max(next.1);
        } else {
            kept += 1;
            ranges[kept] = next;
        }
    }
    ranges.truncate(kept + 1);
}

/// Adds tidy ranges to others.
pub(super) fn add(ranges: &mut Ranges, more: Ranges) {
    if ranges.is_empty() {
        *ranges = more;
        return;
    }
    let mut own = core::mem::take(ranges).into_iter().peekable();
    let mut more = more.into_iter().peekable();
    while let Some(next) = match (own.peek(), more.peek()) {
        (Some(a), Some(b)) if a <= b => own.next(),
        (Some(_), None) => own.next(),
        _ => more.next(),
    } {
        match ranges.last_mut() {
            Some(last) if next.0 <= last.1.saturating_add(1) => last.1 = last.1.max(next.1),
            _ => ranges.push(next),
        }
    }
}

/// The other characters up to `last`.
pub(super) fn others(ranges: &[(u32, u32)], last: u32) -> Ranges {
    let mut out = Vec::with_capacity(ranges.len() + 1);
    let mut from = 0;
    for &(a, b) in ranges {
        if a > last {
            break;
        }
        if a > from {
            out.push((from, a - 1));
        }
        from = b + 1;
    }
    if from <= last {
        out.push((from, last));
    }
    out
}

pub(super) fn common(a: &[(u32, u32)], b: &[(u32, u32)]) -> Ranges {
    let (mut i, mut j, mut out) = (0, 0, Vec::new());
    while let (Some(&x), Some(&y)) = (a.get(i), b.get(j)) {
        let (from, to) = (x.0.max(y.0), x.1.min(y.1));
        if from <= to {
            out.push((from, to));
        }
        if x.1 < y.1 { i += 1 } else { j += 1 }
    }
    out
}

pub(super) fn contains(ranges: &[(u32, u32)], c: u32) -> bool {
    let after = ranges.partition_point(|range| range.0 <= c);
    after > 0 && c <= ranges[after - 1].1
}

/// Adds the other cases of the letters among `ranges`: of ASCII ones alone, unless `unicode`.
pub(super) fn fold(ranges: &mut Ranges, unicode: bool) {
    if !unicode {
        for i in 0..ranges.len() {
            let (from, to) = ranges[i];
            for (first, last, other) in [(0x41, 0x5A, 0x20), (0x61, 0x7A, -0x20)] {
                let (a, b) = (from.max(first), to.min(last));
                if a <= b {
                    ranges.push((a.wrapping_add_signed(other), b.wrapping_add_signed(other)));
                }
            }
        }
        return tidy(ranges);
    }
    let cased = common(ranges, CASED);
    if cased.is_empty() {
        return;
    }
    let mut class = ClassUnicode::new(cased.into_iter().map(|(a, b)| ClassUnicodeRange::new(letter(a), letter(b))));
    class.try_case_fold_simple().expect("the case tables are there");
    ranges.extend(class.iter().map(|range| (range.start() as u32, range.end() as u32)));
    tidy(ranges);
}

fn letter(c: u32) -> char {
    char::from_u32(c).expect("no surrogate has cases")
}

/// The characters with the Unicode property `name`.
pub(super) fn property(name: &str) -> Option<Ranges> {
    let hir = regex_syntax::parse(&format!(r"\p{{{name}}}")).ok()?;
    match hir.into_kind() {
        HirKind::Class(Class::Unicode(class)) => Some(class.iter().map(|range| (range.start() as u32, range.end() as u32)).collect()),
        HirKind::Literal(one) => std::str::from_utf8(&one.0).ok()?.chars().next().map(|c| vec![(c as u32, c as u32)]),
        _ => None,
    }
}

fn properties(names: &[&str]) -> Ranges {
    let mut all: Ranges = names.iter().flat_map(|name| property(name).expect("a property Unicode has")).collect();
    tidy(&mut all);
    all
}

/// `\w`, `\d` and `\s`: of ASCII, or as Unicode has them with `ucp`.
pub(super) fn word(ucp: bool) -> Ranges {
    if ucp { properties(&["L", "N", "Mn", "Pc"]) } else { ASCII_WORD.to_vec() }
}

pub(super) fn digit(ucp: bool) -> Ranges {
    if ucp { properties(&["Nd"]) } else { vec![(0x30, 0x39)] }
}

pub(super) fn space(ucp: bool) -> Ranges {
    if !ucp {
        return vec![(9, 13), (0x20, 0x20)];
    }
    let mut all = properties(&["Z"]);
    all.extend(HORIZONTAL);
    all.extend(VERTICAL);
    tidy(&mut all);
    all
}

/// `\p{name}`, which `name` writes as PCRE does.
pub(super) fn pcre_property(name: &str) -> Option<Ranges> {
    Some(match name {
        "Any" => vec![(0, LAST)],
        "L&" => property("LC")?,
        "Xan" => properties(&["L", "N"]),
        "Xps" | "Xsp" => space(true),
        "Xwd" => word(true),
        "Xuc" => vec![(0x24, 0x24), (0x40, 0x40), (0x60, 0x60), (0xA0, 0xD7FF), (0xE000, LAST)],
        "Common" | "Inherited" => property(name)?,
        // A script has the characters that are used with it, too.
        _ => property(&format!("scx={name}")).or_else(|| property(name))?,
    })
}

/// What is to be seen, with `ucp`: neither space nor what is unassigned or controls; of what
/// formats, not what orders the text around it.
fn graphic(also: Ranges) -> Ranges {
    let mut not = properties(&["Z", "C"]);
    not = common(&not, &others(&also, LAST));
    let mut hidden = property("Cf").expect("a property Unicode has");
    hidden = common(&hidden, &others(&[(0x61C, 0x61C), (0x2066, 0x2069)], LAST));
    others(&common(&not, &others(&hidden, LAST)), LAST)
}

/// The class `[:name:]`.
pub(super) fn posix(name: &str, ucp: bool) -> Option<Ranges> {
    Some(match (name, ucp) {
        ("alnum", true) => properties(&["L", "N"]),
        ("alpha", true) => property("L")?,
        ("lower", true) => property("Ll")?,
        ("upper", true) => property("Lu")?,
        ("blank", true) => HORIZONTAL.to_vec(),
        ("cntrl", true) => property("Cc")?,
        ("graph", true) => common(&graphic(Vec::new()), &others(&[(0x180E, 0x180E)], LAST)),
        ("print", true) => graphic(properties(&["Zs"])),
        ("punct", true) => {
            let mut all = property("P")?;
            all.extend(posix(name, false)?);
            tidy(&mut all);
            all
        }
        ("xdigit", true) => vec![(0x30, 0x39), (0x41, 0x46), (0x61, 0x66), (0xFF10, 0xFF19), (0xFF21, 0xFF26), (0xFF41, 0xFF46)],
        ("alnum", _) => vec![(0x30, 0x39), (0x41, 0x5A), (0x61, 0x7A)],
        ("alpha", _) => vec![(0x41, 0x5A), (0x61, 0x7A)],
        ("lower", _) => vec![(0x61, 0x7A)],
        ("upper", _) => vec![(0x41, 0x5A)],
        ("blank", _) => vec![(9, 9), (0x20, 0x20)],
        ("cntrl", _) => vec![(0, 0x1F), (0x7F, 0x7F)],
        ("digit", _) => digit(ucp),
        ("space", _) => space(ucp),
        ("word", _) => word(ucp),
        ("ascii", _) => vec![(0, 0x7F)],
        ("graph", _) => vec![(0x21, 0x7E)],
        ("print", _) => vec![(0x20, 0x7E)],
        ("punct", _) => vec![(0x21, 0x2F), (0x3A, 0x40), (0x5B, 0x60), (0x7B, 0x7E)],
        ("xdigit", _) => vec![(0x30, 0x39), (0x41, 0x46), (0x61, 0x66)],
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_letter_with_cases_is_where_they_are_looked_for() {
        for (from, to) in others(CASED, LAST) {
            for (from, to) in common(&[(from, to)], &[(0, 0xD7FF), (0xE000, LAST)]) {
                let mut class = ClassUnicode::new([ClassUnicodeRange::new(letter(from), letter(to))]);
                class.try_case_fold_simple().unwrap();
                let folded: Ranges = class.iter().map(|range| (range.start() as u32, range.end() as u32)).collect();
                assert_eq!(folded, [(from, to)]);
            }
        }
    }

    #[test]
    fn sets_are_tidy() {
        let mut ranges = vec![(5, 6), (1, 2), (3, 3), (9, 12), (10, 11)];
        tidy(&mut ranges);
        assert_eq!(ranges, [(1, 3), (5, 6), (9, 12)]);
        assert_eq!(others(&ranges, 20), [(0, 0), (4, 4), (7, 8), (13, 20)]);
        assert_eq!(others(&others(&ranges, 20), 20), ranges);
        assert_eq!(others(&ranges, 10), [(0, 0), (4, 4), (7, 8)]);
        assert_eq!(common(&ranges, &[(2, 5), (12, 30)]), [(2, 3), (5, 5), (12, 12)]);
        // However many, and in any order.
        for step in [1, 7, 389] {
            let mut gathered = Gathered::default();
            let mut all: Ranges = (0..3000).map(|i| i * step % 3000 * 5).map(|c| (c, c + c % 7)).collect();
            all.iter().for_each(|&range| gathered.add(range));
            tidy(&mut all);
            assert!(all.len() > FEW && gathered.len() < all.len() + FEW);
            assert_eq!(gathered.finish(), all);
        }
        let mut letters = vec![(0x4B, 0x4B)];
        fold(&mut letters, false);
        assert_eq!(letters, [(0x4B, 0x4B), (0x6B, 0x6B)]);
        // The Kelvin sign.
        fold(&mut letters, true);
        assert_eq!(letters, [(0x4B, 0x4B), (0x6B, 0x6B), (0x212A, 0x212A)]);
    }
}
