//! Terms as text. One printer makes all of them, a step at a time, and can stop after any: a builtin gives up its
//! turn there, and what cannot stop has it go on until it is done.

use super::*;
use crate::bignum::{Int, RadixText};
use crate::keyed::Sorting;
use crate::pieces::{Row, Run, Runs};
use crate::process::Process;
use crate::scope::Few;
use crate::{binary, bulk, map, record};
use core::fmt::Write;
use core::mem::MaybeUninit;

/// How deep a term is shown, but by `erlang:display/1`.
const DEEPEST: u32 = 200;

/// An integer of no more is written in one go.
const FEW_LIMBS: usize = 8;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Style {
    /// As the runtime writes terms.
    Plain,
    /// `erts_internal:term_to_string/2`, which ends where so many terms and characters were shown.
    Limited,
    /// `erlang:display/1`: bytes, not text. ERTS writes the characters of a string as Latin-1 and those of an atom
    /// as UTF-8.
    Display,
}

/// Where the text goes.
pub(crate) trait Out {
    /// A character that is one byte of it.
    fn byte(&mut self, byte: u8);
    fn text(&mut self, text: &str);
    fn ascii(&mut self, text: &[u8]);
    /// So many bytes went there since the caller last took some.
    fn len(&self) -> usize;
}

/// Text that is taken now and then. It is not all UTF-8 ([`Style::Display`]).
impl Out for Vec<u8> {
    #[inline]
    fn byte(&mut self, byte: u8) {
        self.push(byte);
    }

    #[inline]
    fn text(&mut self, text: &str) {
        self.extend_from_slice(text.as_bytes());
    }

    #[inline]
    fn ascii(&mut self, text: &[u8]) {
        self.extend_from_slice(text);
    }

    #[inline]
    fn len(&self) -> usize {
        self.len()
    }
}

/// Where a `format!` or the like has its text.
struct Formatted<'a, 'b> {
    to: &'a mut fmt::Formatter<'b>,
    shown: fmt::Result,
    len: usize,
}

impl Out for Formatted<'_, '_> {
    #[inline]
    fn byte(&mut self, byte: u8) {
        self.shown = self.shown.and(self.to.write_char(char::from(byte)));
        self.len += 1;
    }

    #[inline]
    fn text(&mut self, text: &str) {
        self.shown = self.shown.and(self.to.write_str(text));
        self.len += text.len();
    }

    #[inline]
    fn ascii(&mut self, text: &[u8]) {
        debug_assert!(text.is_ascii());
        // SAFETY: ASCII is UTF-8.
        self.text(unsafe { core::str::from_utf8_unchecked(text) });
    }

    #[inline]
    fn len(&self) -> usize {
        self.len
    }
}

/// The few bytes a number or a character is written with before they are looked at.
struct Short {
    text: [u8; 48],
    len: usize,
}

impl Short {
    fn of(shown: fmt::Arguments) -> Self {
        let mut short = Self { text: [0; 48], len: 0 };
        let _ = short.write_fmt(shown);
        short
    }

    fn bytes(&self) -> &[u8] {
        &self.text[..self.len]
    }
}

impl fmt::Write for Short {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        let to = self.text.get_mut(self.len..self.len + text.len()).ok_or(fmt::Error)?;
        to.copy_from_slice(text.as_bytes());
        self.len += text.len();
        Ok(())
    }
}

/// What is left to do; the last is the next. There may be any number, and they are given back without a look at each.
#[derive(Clone, Copy)]
enum Task {
    Term(Eterm, u32),
    Text(&'static str),
    /// The elements of a tuple from one on.
    Elements(Eterm, usize, u32),
    /// What follows an element of a list.
    Tail(Eterm, u32),
    /// Whether a list is a string: it is up to the second.
    IsString(Eterm, Eterm, u32),
    String(Eterm),
    /// The same of a binary, up to a byte.
    IsText(Eterm, usize),
    BinaryText(Eterm, usize),
    Bytes(Eterm, usize),
    /// [`Large::integer`], and once it has no digits left those it had.
    Integer,
    Digits,
    /// The entries of a map whose keys are in order, from one on.
    Flat(Eterm, usize, u32),
    /// [`Large::order`].
    Order(Option<Eterm>, u32),
    /// The last of [`Large::open`] from an entry on. In a record that is shown they are the numbers of the names of
    /// the fields, with their places.
    Entries(usize, Option<Eterm>, u32),
    Fields(Eterm, usize, u32),
}

/// The entries of a map or the fields of a record on their way to be in order.
enum Order {
    Map(map::Entries, Sorting),
    Fields(Eterm, usize, Sorting),
}

/// What a small term has no need of.
struct Large {
    /// The tasks after the first ones.
    tasks: Row<Task>,
    /// The one that is written: nothing else is before it is done.
    integer: Option<RadixText>,
    /// The ones that are put in order.
    order: Option<Order>,
    /// Those in order of the maps and records that are open, the innermost one last.
    entries: Runs<(Eterm, Eterm)>,
    open: Row<Run>,
}

/// The tasks, of which a small term has no more than the first ones.
struct Tasks {
    few: [MaybeUninit<Task>; Self::FEW],
    len: usize,
    large: Option<Box<Large>>,
}

impl Tasks {
    const FEW: usize = 8;

    #[inline]
    fn push(&mut self, task: Task) {
        if let Some(place) = self.few.get_mut(self.len) {
            place.write(task);
            self.len += 1;
        } else {
            self.large().tasks.push(task);
        }
    }

    #[inline]
    fn pop(&mut self) -> Option<Task> {
        if self.len == Self::FEW {
            // (There are none while there is room among the few.)
            if let Some(task) = self.large.as_mut().and_then(|large| large.tasks.pop()) {
                return Some(task);
            }
        }
        self.len = self.len.checked_sub(1)?;
        // SAFETY: the first `len` were written.
        Some(unsafe { self.few[self.len].assume_init() })
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[cold]
    fn large(&mut self) -> &mut Large {
        self.large.get_or_insert_with(|| {
            Box::new(Large { tasks: Row::new(), integer: None, order: None, entries: Runs::new(), open: Row::new() })
        })
    }
}

/// As much was shown as may be.
struct Full;

pub(crate) struct Printer<O = Vec<u8>> {
    style: Style,
    /// So many more terms and characters.
    limit: u64,
    /// The whole, before anything is done.
    whole: Option<Eterm>,
    tasks: Tasks,
    /// What was gone through, but for the bytes in `out`.
    gone: usize,
    until: usize,
    /// The text since the caller last took some of it.
    pub(crate) out: O,
}

impl<O: Out> fmt::Write for Printer<O> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.out.text(text);
        Ok(())
    }
}

impl Printer {
    pub(crate) fn new(term: Eterm, style: Style, limit: Option<usize>) -> Self {
        Self::to(Vec::with_capacity(64), term, style, limit)
    }

    /// The whole text of what is short.
    pub(crate) fn whole(mut self) -> Vec<u8> {
        self.go_on(usize::MAX);
        self.out
    }

    /// Goes on until the turn of `p` is over; whether that was all. `take` gets the text in parts, or leaves it.
    pub(crate) fn turn(&mut self, p: &mut Process, mut take: impl FnMut(&mut Process, &mut Vec<u8>)) -> bool {
        const WORK_PER_RED: usize = crate::scope::WORDS_PER_RED;
        loop {
            let reds = p.ctx.reds_left.clamp(1, 64) as usize;
            let before = self.gone + self.out.len();
            let done = self.go_on(reds * WORK_PER_RED);
            crate::bif::charge(p, ((self.gone + self.out.len() - before) / WORK_PER_RED) as i64);
            take(p, &mut self.out);
            if done || p.ctx.reds_left <= 0 {
                return done;
            }
        }
    }
}

impl<O: Out> Printer<O> {
    fn to(out: O, term: Eterm, style: Style, limit: Option<usize>) -> Self {
        Self {
            style,
            limit: limit.map_or(u64::MAX, |limit| limit as u64),
            whole: Some(term),
            tasks: Tasks { few: [const { MaybeUninit::uninit() }; Tasks::FEW], len: 0, large: None },
            gone: 0,
            until: 0,
            out,
        }
    }

    /// Goes on for `work` words of the term and bytes of text, and what can be done at once; whether that was all.
    pub(crate) fn go_on(&mut self, work: usize) -> bool {
        self.until = (self.gone + self.out.len()).saturating_add(work);
        let mut shown = match self.whole.take() {
            Some(whole) => self.term(whole, 0),
            None => Ok(()),
        };
        while shown.is_ok() {
            if self.tasks.is_empty() {
                break;
            }
            if self.is_over() {
                return false;
            }
            self.gone += 1;
            if let Some(task) = self.tasks.pop() {
                shown = self.step(task);
            }
        }
        if shown.is_err() || self.limit == 0 {
            self.put("... ");
        }
        true
    }

    #[inline]
    fn is_over(&self) -> bool {
        self.gone + self.out.len() >= self.until
    }

    #[inline]
    fn put(&mut self, text: &str) {
        self.out.text(text);
    }

    /// ERTS `print_atom_name`: quoted unless it is a lower-case Latin-1 letter followed by Latin-1 letters,
    /// digits and `_`. Reserved words are not quoted.
    fn display_atom(&mut self, id: u32) {
        let name = atom::name(id).unwrap_or("?");
        let lower = |c| matches!(c, 'a'..='z' | 'ß'..='ö' | 'ø'..='ÿ');
        let plain = |c| lower(c) || matches!(c, 'A'..='Z' | '0'..='9' | '_' | 'À'..='Ö' | 'Ø'..='Þ');
        if name.starts_with(lower) && name.chars().all(plain) {
            return self.put(name);
        }
        self.out.byte(b'\'');
        for c in name.chars() {
            let _ = match c {
                '\'' | '\\' => write!(self, "\\{c}"),
                '\u{8}' => write!(self, "\\b"),
                '\t' => write!(self, "\\t"),
                '\n' => write!(self, "\\n"),
                '\u{b}' => write!(self, "\\v"),
                '\u{c}' => write!(self, "\\f"),
                '\r' => write!(self, "\\r"),
                '\0'..='\u{1f}' | '\u{80}'..='\u{9f}' => write!(self, "\\{:03o}", c as u32),
                _ => write!(self, "{c}"),
            };
        }
        self.out.byte(b'\'');
    }

    /// Erlang shortest-roundtrip float formatting (`1.0`, `0.1`, `1.0e20`).
    fn float(&mut self, f: f64) {
        let short = Short::of(format_args!("{f:?}"));
        let text = short.bytes();
        let (digits, exponent) = text.split_at(text.iter().position(|&byte| byte == b'e').unwrap_or(text.len()));
        self.out.ascii(digits);
        if !digits.contains(&b'.') {
            self.put(".0");
        }
        self.out.ascii(exponent);
    }

    /// As C's `%e`: the exponent has a sign and two digits at least.
    fn float_e(&mut self, f: f64) {
        let short = Short::of(format_args!("{f:.6e}"));
        let text = short.bytes();
        let (digits, exponent) = text.split_at(text.iter().position(|&byte| byte == b'e').map_or(text.len(), |at| at + 1));
        self.out.ascii(digits);
        let (sign, exponent) = exponent.strip_prefix(b"-").map_or((b'+', exponent), |exponent| (b'-', exponent));
        self.out.byte(sign);
        if exponent.len() == 1 {
            self.out.byte(b'0');
        }
        self.out.ascii(exponent);
    }

    fn put_char(&mut self, c: char) {
        self.put(c.encode_utf8(&mut [0; 4]));
    }

    #[inline]
    fn count(&mut self, shown: usize) -> Result<(), Full> {
        self.limit = self.limit.saturating_sub(shown as u64);
        if self.limit == 0 { Err(Full) } else { Ok(()) }
    }

    /// One more term or character, if it may be shown.
    #[inline]
    fn one(&mut self) -> Result<(), Full> {
        self.limit = self.limit.checked_sub(1).ok_or(Full)?;
        Ok(())
    }

    fn step(&mut self, task: Task) -> Result<(), Full> {
        match task {
            Task::Text(text) => self.put(text),
            Task::Term(term, depth) => self.term(term, depth)?,
            Task::Elements(tuple, mut at, depth) => {
                let elements = tuple.tuple_elems();
                while at < elements.len() {
                    if at > 0 {
                        self.out.byte(b',');
                    }
                    let element = elements[at];
                    at += 1;
                    if !element.is_immed() || self.is_over() {
                        self.tasks.push(Task::Elements(tuple, at, depth));
                        return self.term(element, depth);
                    }
                    self.term(element, depth)?;
                }
            }
            Task::Tail(mut rest, depth) => {
                while rest.is_cons() {
                    self.out.byte(b',');
                    let head = rest.head();
                    rest = rest.tail();
                    if !head.is_immed() || self.is_over() {
                        self.tasks.push(Task::Tail(rest, depth));
                        return self.term(head, depth);
                    }
                    self.term(head, depth)?;
                }
                if !rest.is_nil() {
                    self.out.byte(b'|');
                    return self.term(rest, depth);
                }
            }
            Task::IsString(list, mut rest, depth) => {
                while rest.is_cons() && self.is_in_string(rest.head()) {
                    self.gone += 1;
                    rest = rest.tail();
                    if self.is_over() {
                        self.tasks.push(Task::IsString(list, rest, depth));
                        return Ok(());
                    }
                }
                if rest.is_nil() {
                    self.out.byte(b'"');
                    self.tasks.push(Task::Text("\""));
                    self.tasks.push(Task::String(list));
                } else {
                    self.out.byte(b'[');
                    self.tasks.push(Task::Text("]"));
                    self.tasks.push(Task::Tail(list.tail(), depth));
                    return self.term(list.head(), depth);
                }
            }
            Task::String(mut rest) => {
                // The last characters that are written as they are.
                let (mut plain, mut len) = ([0; 64], 0);
                while rest.is_cons() {
                    if self.style == Style::Limited && self.one().is_err() {
                        self.out.ascii(&plain[..len]);
                        return Err(Full);
                    }
                    let c = u32::try_from(rest.head().small_value()).ok().and_then(char::from_u32).unwrap_or('?');
                    if matches!(c, ' '..='~') && c != '"' && (c != '\\' || self.style != Style::Plain) {
                        plain[len] = c as u8;
                        len += 1;
                        rest = rest.tail();
                        if len == plain.len() {
                            self.out.ascii(&plain);
                            len = 0;
                            if self.is_over() {
                                self.tasks.push(Task::String(rest));
                                break;
                            }
                        }
                        continue;
                    }
                    self.out.ascii(&plain[..len]);
                    len = 0;
                    match (self.style, c) {
                        (Style::Plain, c) => self.debug(c),
                        (_, '\n') => self.put("\\n"),
                        (_, '"') => self.put("\\\""),
                        (Style::Limited, c) => self.put_char(c),
                        (Style::Display, c) => self.out.byte(c as u8),
                    }
                    rest = rest.tail();
                    if self.is_over() {
                        self.tasks.push(Task::String(rest));
                        break;
                    }
                }
                self.out.ascii(&plain[..len]);
            }
            Task::IsText(binary, at) => {
                let mut buf = [0; 256];
                let some = (binary::byte_size(binary) as usize - at).min(buf.len());
                let bytes = bulk::bytes_at(binary, at, &mut buf[..some]);
                let plain = self.style == Style::Plain;
                if !bytes.iter().all(|c| matches!(c, b' '..=b'~') || plain && matches!(c, b'\n' | b'\t')) {
                    self.tasks.push(Task::Bytes(binary, 0));
                } else if some < buf.len() {
                    self.out.byte(b'"');
                    self.tasks.push(Task::Text("\""));
                    self.tasks.push(Task::BinaryText(binary, 0));
                } else {
                    self.tasks.push(Task::IsText(binary, at + some));
                }
                self.gone += some / 8;
            }
            Task::BinaryText(binary, at) => {
                let mut buf = [0; 64];
                let some = (binary::byte_size(binary) as usize - at).min(buf.len());
                let bytes = bulk::bytes_at(binary, at, &mut buf[..some]);
                // From here on they are written as they are.
                let mut plain = 0;
                for (i, &byte) in bytes.iter().enumerate() {
                    if byte == b'"' || self.style == Style::Plain && matches!(byte, b'\\' | b'\n' | b'\t') {
                        self.out.ascii(&bytes[plain..i]);
                        plain = i + 1;
                        self.debug(char::from(byte));
                    }
                    if self.style == Style::Limited && self.one().is_err() {
                        self.out.ascii(&bytes[plain..=i]);
                        return Err(Full);
                    }
                }
                self.out.ascii(&bytes[plain..]);
                if some == buf.len() {
                    self.tasks.push(Task::BinaryText(binary, at + some));
                }
            }
            Task::Bytes(binary, at) => {
                let bits = binary::bit_size(binary);
                let mut buf = [0; 16];
                let some = ((bits / 8) as usize - at).min(buf.len());
                for (i, &byte) in bulk::bytes_at(binary, at, &mut buf[..some]).iter().enumerate() {
                    if at + i > 0 {
                        self.out.byte(b',');
                    }
                    self.integer(i64::from(byte));
                    if self.style == Style::Limited {
                        self.one()?;
                    }
                }
                if some == buf.len() {
                    self.tasks.push(Task::Bytes(binary, at + some));
                } else if !bits.is_multiple_of(8) {
                    let (base, offset, _) = binary::parts(binary);
                    let last = binary::read_bits(base, offset + bits / 8 * 8, (bits % 8) as u32);
                    let _ = write!(self, "{}{last}:{}", if bits > 8 { "," } else { "" }, bits % 8);
                }
            }
            Task::Integer => {
                if let Some(integer) = &mut self.tasks.large().integer {
                    self.gone += 8 * integer.limbs();
                    let more = integer.row();
                    self.tasks.push(if more { Task::Integer } else { Task::Digits });
                }
            }
            Task::Digits => {
                let integer = &mut self.tasks.large().integer;
                if let Some(text) = integer {
                    if text.write_some(|digits| self.out.ascii(digits)) {
                        self.tasks.push(Task::Digits);
                    } else {
                        *integer = None;
                    }
                }
            }
            Task::Flat(map, at, depth) => {
                if let Some((keys, values)) = map::flat_parts(map).filter(|(keys, _)| at < keys.len()) {
                    self.tasks.push(Task::Flat(map, at + 1, depth));
                    return self.entry(at == 0, Eterm(keys[at]), self.arrow(), Eterm(values[at]), depth);
                }
            }
            Task::Order(of, depth) => {
                let is_done = self.put_in_order();
                self.tasks.push(if is_done { Task::Entries(0, of, depth) } else { task });
            }
            Task::Entries(at, of, depth) => {
                let Large { entries, open, .. } = self.tasks.large();
                let Some(last) = open.len().checked_sub(1) else { return Ok(()) };
                if let Some(&(key, value)) = entries.of(&open[last]).get(at) {
                    let (key, value, arrow) = match of {
                        Some(of) => {
                            let field = value.small_value() as usize;
                            (record::field(of, field), record::value(of, field), "=")
                        }
                        None => (key, value, self.arrow()),
                    };
                    self.tasks.push(Task::Entries(at + 1, of, depth));
                    return self.entry(at == 0, key, arrow, value, depth);
                }
                if let Some(run) = open.pop() {
                    entries.give_back(run);
                }
            }
            Task::Fields(of, at, depth) => {
                if at < record::field_count(of) {
                    let name = format_atom(record::field(of, at).atom_id());
                    let _ = write!(self, "{}{name} = ", if at > 0 { "," } else { "" });
                    self.tasks.push(Task::Fields(of, at + 1, depth));
                    return self.term(record::value(of, at), depth);
                }
            }
        }
        Ok(())
    }

    /// Puts [`Large::order`] in order and opens it, as far as there is work for; whether all is done.
    fn put_in_order(&mut self) -> bool {
        let work = self.until.saturating_sub(self.gone + self.out.len()).max(1);
        let Large { order: ordering, entries: runs, open, .. } = self.tasks.large();
        let Some(order) = ordering else { return true };
        let mut left = work;
        while left != 0 {
            let sorting = match order {
                Order::Map(entries, sorting) => {
                    if let Some((key, value)) = entries.next() {
                        sorting.push(runs, (key, value));
                        left = left.saturating_sub(4);
                        continue;
                    }
                    sorting
                }
                Order::Fields(of, at, sorting) => {
                    if *at < record::field_count(*of) {
                        let name = Eterm::small(record::field(*of, *at).atom_id().into());
                        sorting.push(runs, (name, Eterm::small(*at as i64)));
                        *at += 1;
                        left -= 1;
                        continue;
                    }
                    sorting
                }
            };
            if sorting.step(runs, &mut Few(&mut left)) == Some(true) {
                if let Some(Order::Map(_, sorting) | Order::Fields(_, _, sorting)) = ordering.take() {
                    open.push(sorting.finish(runs));
                }
                self.gone += work - left;
                return true;
            }
        }
        self.gone += work;
        false
    }

    fn arrow(&self) -> &'static str {
        if self.style == Style::Plain { " => " } else { "=>" }
    }

    fn entry(&mut self, first: bool, key: Eterm, arrow: &'static str, value: Eterm, depth: u32) -> Result<(), Full> {
        if !first {
            self.out.byte(b',');
        }
        self.tasks.push(Task::Term(value, depth));
        self.tasks.push(Task::Text(arrow));
        self.term(key, depth)
    }

    /// A character of a string as Rust shows it.
    fn debug(&mut self, c: char) {
        if matches!(c, ' '..='~') && !matches!(c, '"' | '\\') {
            return self.out.byte(c as u8);
        }
        let shown = Short::of(format_args!("{:?}", c.encode_utf8(&mut [0; 4])));
        let shown = core::str::from_utf8(shown.bytes()).unwrap_or_default();
        self.put(shown.strip_prefix('"').and_then(|shown| shown.strip_suffix('"')).unwrap_or_default());
    }

    fn is_in_string(&self, head: Eterm) -> bool {
        let Some(c) = head.as_small().and_then(|c| u32::try_from(c).ok()) else { return false };
        match self.style {
            Style::Plain => {
                matches!(c, 0x0a | 0x09 | 0x20..=0x7e | 0xa0..) && c != 0xfffd && char::from_u32(c).is_some()
            }
            Style::Limited => matches!(c, 0x0a | 0x09 | 0x20..=0x7e | 0xa0..=0xff),
            // ERTS `is_printable_string`.
            Style::Display => matches!(c, 0x0a | 0x09 | 0x0d | 0x20..=0x7e | 0xa0..=0xff),
        }
    }

    fn integer(&mut self, value: i64) {
        self.out.ascii(crate::bif::write_small_int(value, 10, &mut [0; crate::bif::SMALL_INT_TEXT]));
    }

    /// The first of `t`, or all of what is small.
    fn term(&mut self, t: Eterm, depth: u32) -> Result<(), Full> {
        self.one()?;
        if depth > DEEPEST && self.style != Style::Display {
            self.put("...");
        } else if let Some(value) = t.as_small() {
            self.integer(value);
        } else if t.is_atom() {
            if self.style == Style::Display {
                self.display_atom(t.atom_id());
            } else {
                return self.atom(t);
            }
        } else if t.is_nil() {
            self.put("[]");
        } else if t.is_cons() {
            let head = t.head();
            if self.is_in_string(head) || !head.is_immed() {
                self.tasks.push(Task::IsString(t, t, depth + 1));
            } else {
                self.out.byte(b'[');
                self.tasks.push(Task::Text("]"));
                self.tasks.push(Task::Tail(t.tail(), depth + 1));
                // (No deeper than this: it is a word.)
                return self.term(head, depth + 1);
            }
        } else if t.is_boxed() {
            return self.boxed(t, depth);
        } else {
            let _ = if t.is_non_value() {
                write!(self, "THE_NON_VALUE")
            } else if t.is_local_pid() {
                let id = t.pid_id();
                self.put("<0.");
                self.integer((id & 0xFFFF_FFFF) as i64);
                self.out.byte(b'.');
                self.integer((id >> 32) as i64);
                self.out.byte(b'>');
                Ok(())
            } else if t.is_local_port() {
                write!(self, "#Port<0.{}>", t.port_id())
            } else {
                write!(self, "#Immed<{:#x}>", t.0)
            };
        }
        Ok(())
    }

    fn atom(&mut self, atom: Eterm) -> Result<(), Full> {
        let name = atom::name(atom.atom_id()).unwrap_or("?");
        if atom_needs_quotes(name) {
            self.put(&format_atom(atom.atom_id()));
        } else {
            self.put(name);
        }
        self.count(name.len())
    }

    fn boxed(&mut self, t: Eterm, depth: u32) -> Result<(), Full> {
        let depth = depth + 1;
        match boxed_view(t) {
            BoxedView::Tuple(_) => {
                self.out.byte(b'{');
                self.tasks.push(Task::Text("}"));
                self.tasks.push(Task::Elements(t, 0, depth));
            }
            BoxedView::Float(value) if self.style == Style::Plain => self.float(value),
            BoxedView::Float(value) => self.float_e(value),
            BoxedView::Bignum { .. } => {
                if let Some(integer) = Int::from_term(t) {
                    let mut integer = RadixText::new(integer, 10);
                    if integer.limbs() > FEW_LIMBS {
                        self.tasks.large().integer = Some(integer);
                        self.tasks.push(Task::Integer);
                    } else {
                        while integer.row() {}
                        // (A word has less than 20 digits.)
                        let (mut text, mut len) = ([0; 20 * FEW_LIMBS + 1], 0);
                        while integer.write_some(|digits| {
                            text[len..len + digits.len()].copy_from_slice(digits);
                            len += digits.len();
                        }) {}
                        self.out.ascii(&text[..len]);
                    }
                }
            }
            BoxedView::Bitstring => {
                self.put("<<");
                self.tasks.push(Task::Text(">>"));
                let bits = binary::bit_size(t);
                let whole = bits > 0 && bits.is_multiple_of(8);
                self.tasks.push(if whole { Task::IsText(t, 0) } else { Task::Bytes(t, 0) });
            }
            BoxedView::Map => {
                self.put("#{");
                self.tasks.push(Task::Text("}"));
                let entries = if map::has_ordered_flat_parts(t) {
                    Task::Flat(t, 0, depth)
                } else {
                    let large = self.tasks.large();
                    let sorting = Sorting::new(&mut large.entries, map::size(t));
                    large.order = Some(Order::Map(map::Entries::new(t), sorting));
                    Task::Order(None, depth)
                };
                self.tasks.push(entries);
            }
            BoxedView::Record if self.style == Style::Display => {
                // `erl_printf_term.c` `RECORD_DEF`: `#M:N{K=V,...}` with the keys in the
                // definition's atom index order.
                self.out.byte(b'#');
                self.display_atom(record::module(t).atom_id());
                self.out.byte(b':');
                self.display_atom(record::name(t).atom_id());
                self.out.byte(b'{');
                self.tasks.push(Task::Text("}"));
                let large = self.tasks.large();
                let sorting = Sorting::new(&mut large.entries, record::field_count(t));
                large.order = Some(Order::Fields(t, 0, sorting));
                self.tasks.push(Task::Order(Some(t), depth));
            }
            BoxedView::Record => {
                let (module, name) = (record::module(t).atom_id(), record::name(t).atom_id());
                let _ = write!(self, "#{}:{}{{", format_atom(module), format_atom(name));
                self.tasks.push(Task::Text("}"));
                self.tasks.push(Task::Fields(t, 0, depth));
            }
            BoxedView::Export { module, function, arity } => {
                self.put("fun ");
                for (name, end) in [(module, ":"), (function, "/")] {
                    self.one()?;
                    if depth > DEEPEST && self.style != Style::Display {
                        self.put("...");
                    } else {
                        self.atom(name)?;
                    }
                    self.put(end);
                }
                self.integer(i64::from(arity));
            }
            view => {
                let _ = self.identifier(t, view);
            }
        }
        Ok(())
    }

    /// A reference, a function, or what is of another node.
    fn identifier(&mut self, t: Eterm, view: BoxedView) -> fmt::Result {
        use crate::nif::resource::format_ref;
        match view {
            BoxedView::LocalRef => {
                // OTP prints every local reference as `#Ref<0.A.B.C>` (three id words).
                // Process-local refs (id + owner) use the same 64-bit id encoding as resource
                // refs, so `list_to_ref/1` maps the text back to the same id.
                if t.arity() == 2 {
                    return format_ref(self, t.word(0));
                }
                let (words, len) = local_ref_words(t);
                // Refs equal under `eq` (same effective words) must print the same: a word
                // ref whose significant words fit in 64 bits prints like the 2-word form.
                if ref_effective_len(&words, len) <= 2 {
                    return format_ref(self, u64::from(words[0]) | (u64::from(words[1]) << 32));
                }
                self.numbers("#Ref<0", &words[..len.max(3)])
            }
            BoxedView::Fun { entry: fe, .. } => {
                write!(self, "#Fun<{}.{}.{}>", format_atom(Eterm(fe.module).atom_id()), fe.index, fe.uniq)
            }
            BoxedView::ExtPid { node, id, serial, .. } => {
                write!(self, "<{}.{id}.{serial}>", atom::name(node.atom_id()).unwrap_or("?"))
            }
            BoxedView::ExtPort { node, id, .. } => {
                write!(self, "#Port<{}.{id}>", atom::name(node.atom_id()).unwrap_or("?"))
            }
            BoxedView::ExtRef { node, words, len, .. } => {
                self.put("#Ref<");
                self.numbers(atom::name(node.atom_id()).unwrap_or("?"), &words[..len])
            }
            BoxedView::Resource(resource) => {
                let resource = resource as *const crate::nif::resource::ResourceHdr;
                format_ref(self, unsafe { (*resource).ref_id })
            }
            _ => write!(self, "#Unknown<{:#x}>", t.subtag()),
        }
    }

    fn numbers(&mut self, before: &str, words: &[u32]) -> fmt::Result {
        self.put(before);
        for word in words.iter().rev() {
            write!(self, ".{word}")?;
        }
        self.write_char('>')
    }
}

impl fmt::Display for Eterm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut printer = Printer::to(Formatted { to: f, shown: Ok(()), len: 0 }, *self, Style::Plain, None);
        printer.go_on(usize::MAX);
        printer.out.shown
    }
}

/// What `erlang:display/1` writes of `t`.
#[cfg(test)]
pub(crate) fn displayed(t: Eterm) -> Vec<u8> {
    Printer::new(t, Style::Display, None).whole()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::heap::{self, HeapFrag};

    /// Terms of each kind and shape, among them those there may be much of.
    fn terms(h: &mut HeapFrag) -> Vec<(&'static str, Eterm)> {
        let small = Eterm::small;
        let mut all = Vec::new();
        let mixed = |h: &mut HeapFrag| {
            let binary = heap::make_binary(h, b"a\"\\b");
            let lines = heap::make_binary(h, b"a\n\tb");
            let float = heap::make_float(h, -1.5e-7);
            let bits = heap::make_binary(h, &[1, 2, 0xa0]);
            let bits = heap::make_sub_binary(h, bits, 0, 19);
            let few = heap::make_sub_binary(h, bits, 16, 3);
            let text = heap::make_charlist(h, "a\n\t\"\\\u{e9}");
            let wide = heap::make_charlist(h, "e\u{301}\u{200b}\u{4e2d}");
            let export = heap::make_export(h, crate::atom::atom("a b"), crate::atom::atom("f"), 2);
            let map = crate::map::from_pairs(h, &[(small(2), text), (small(1), binary)]);
            let reference = heap::make_ref(h, 4144, 77);
            let part = heap::make_cons(h, small(-7), Eterm::OK);
            let atom = crate::atom::atom("A'\\z");
            heap::make_tuple(h, &[binary, lines, float, bits, few, text, wide, export, map, reference, part, atom, Eterm::NIL])
        };
        let one = mixed(h);
        all.push(("one of each", one));
        for i in 0..one.tuple_elems().len() {
            all.push(("one", one.tuple_elems()[i]));
        }
        let numbers: Vec<_> = (0..5000).map(|i| small(i * 7919 - 9999)).collect();
        all.push(("a long list", heap::make_list(h, &numbers)));
        all.push(("a long string", heap::make_charlist(h, &"it\"s\n".repeat(1000))));
        all.push(("almost a string", {
            let end = heap::make_cons(h, small(1), Eterm::NIL);
            heap::make_list_with_tail(h, &[small(97); 5000], end)
        }));
        all.push(("a long binary", heap::make_binary(h, &[200; 5000])));
        all.push(("a long text", heap::make_binary(h, &b"it\"s"[..].repeat(1024))));
        all.push(("a wide tuple", heap::make_tuple(h, &numbers)));
        let pairs: Vec<_> = (0..3000).map(|i| (small(i * 7919 % 3001), one)).collect();
        all.push(("a large map", crate::map::from_pairs(h, &pairs)));
        let mut deep = small(1);
        for i in 0..5000 {
            deep = if i % 2 == 0 { heap::make_tuple(h, &[deep]) } else { heap::make_cons(h, deep, Eterm::NIL) };
        }
        all.push(("a deep term", deep));
        let mut shared = small(1);
        for _ in 0..12 {
            shared = heap::make_tuple(h, &[shared, shared]);
        }
        all.push(("a shared term", shared));
        all.push(("a large integer", heap::make_bignum(h, true, &[u64::MAX / 3; 500])));
        all
    }

    #[test]
    fn a_term_is_shown_the_same_in_any_number_of_turns() {
        let mut h = HeapFrag::new();
        for (name, term) in terms(&mut h) {
            for (style, limit) in [(Style::Plain, None), (Style::Display, None)]
                .into_iter()
                .chain([1, 2, 3, 5, 8, 13, 40, 300, 4000, i32::MAX as usize].map(|limit| (Style::Limited, Some(limit))))
            {
                let whole = Printer::new(term, style, limit).whole();
                assert!(style != Style::Plain || term.to_string().as_bytes() == whole, "{name}");
                for work in [1, 64, 1000] {
                    let (mut printer, mut text, mut turns) = (Printer::new(term, style, limit), Vec::new(), 1);
                    while !printer.go_on(work) {
                        turns += 1;
                        // No step is long, whatever the term.
                        assert!(printer.out.len() < work + 1100, "{name}");
                        text.append(&mut printer.out);
                    }
                    text.append(&mut printer.out);
                    assert!(text == whole, "{name}, {work}: {}", String::from_utf8_lossy(&text));
                    assert!(turns > 1 || text.len() < work + 1100, "{name}");
                }
            }
        }
    }

    #[test]
    fn a_term_is_shown_as_deep_and_as_long_as_may_be() {
        let mut h = HeapFrag::new();
        let limited =
            |term, limit| String::from_utf8(Printer::new(term, Style::Limited, Some(limit)).whole()).unwrap();
        let list = heap::make_list(&mut h, &[1000, 2, 3].map(Eterm::small));
        for (limit, shown) in [(1, "[... "), (2, "[1000,... "), (3, "[1000,2,... "), (4, "[1000,2,3]... "), (5, "[1000,2,3]")] {
            assert_eq!(limited(list, limit), shown);
        }
        let text = heap::make_charlist(&mut h, "a\u{e9}\"");
        for (limit, shown) in [(1, "\"... "), (2, "\"a... "), (4, "\"a\u{e9}\\\"\"... "), (5, "\"a\u{e9}\\\"\"")] {
            assert_eq!(limited(text, limit), shown);
        }
        let mut deep = Eterm::small(1);
        for _ in 0..200 {
            deep = heap::make_tuple(&mut h, &[deep]);
        }
        assert_eq!(deep.to_string(), format!("{}1{}", "{".repeat(200), "}".repeat(200)));
        deep = heap::make_tuple(&mut h, &[deep]);
        assert_eq!(deep.to_string(), format!("{}...{}", "{".repeat(201), "}".repeat(201)));
        assert_eq!(displayed(deep).len(), 403);
    }
}
