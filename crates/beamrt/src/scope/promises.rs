//! Whether an answer of a builtin is what the compiler takes it to be (`beamc_core::opt::facts::bifs`):
//! code is compiled to read it without looking.

use crate::term::Eterm;
use beamc_core::opt::facts::bifs::{self, Ret, Row, ROWS};
use beamc_core::ssa::bifs::Predicate;
use beamc_core::opt::facts::types::*;

/// How many elements of a list or a map are looked at.
const MOST_ELEMENTS: usize = 2000;

pub(super) struct Promise {
    row: &'static Row,
    types: Types,
}

/// The arguments of a call as the compiler may know them.
pub(super) struct Given {
    types: Vec<Ty>,
    index: Option<u32>,
    /// That an argument is not what it must be for the builtin to return.
    must_fail: Option<usize>,
}

/// The row that says something of this builtin.
pub(super) fn row(module: &str, name: &str, arity: u8) -> Option<&'static Row> {
    ROWS.iter().find(|row| (row.module, row.function, row.arity) == (module, name, arity) && row.says_something())
}

impl Promise {
    pub(super) fn of(module: &str, name: &str, arity: u8) -> Option<Self> {
        Some(Self { row: row(module, name, arity)?, types: Types::new() })
    }

    /// Whether the builtin may return with `arg` as argument `k`.
    pub(super) fn takes(&mut self, k: usize, arg: Eterm) -> bool {
        let taken = bifs::taken(&mut self.types, self.row, k);
        holds(&self.types, taken, arg)
    }

    pub(super) fn given(&mut self, args: &[Eterm]) -> Given {
        if self.types.len() > 100_000 {
            self.types = Types::new();
        }
        let types = args.iter().map(|&arg| type_of(&mut self.types, arg, 2)).collect();
        let index = match self.row.ret {
            Ret::Element | Ret::SetElement => args[0].as_small(),
            Ret::KeyFind => args[1].as_small(),
            _ => None,
        };
        let index = index.and_then(|index| u32::try_from(index).ok()).filter(|&index| index < 255);
        let must_fail = (0..args.len()).find(|&k| !self.takes(k, args[k]));
        Given { types, index, must_fail }
    }

    /// What is wrong with `answer`.
    pub(super) fn broken(&mut self, given: &Given, answer: Eterm) -> Option<String> {
        if let Some(k) = given.must_fail {
            return Some(format!("returns though argument {k} is not what it takes"));
        }
        if let Ret::Predicate(Predicate::Equal { exact, negated }) = self.row.ret {
            // Code goes on with each as what the other is.
            let like = if exact { given.types[0] } else { self.types.equal_to(given.types[0]) };
            if (answer == Eterm::TRUE) != negated && self.types.meet(like, given.types[1]) == NONE {
                return Some("says that two terms are the same that have nothing in common".into());
            }
        }
        let says = bifs::returned(&mut self.types, self.row, &given.types, given.index);
        (!holds(&self.types, says, answer)).then(|| "returns what was not promised".into())
    }
}

/// A type that `term` has, precise for `depth` levels.
fn type_of(t: &mut Types, term: Eterm, depth: u32) -> Ty {
    if let Some(n) = term.as_small() {
        t.int(n)
    } else if term.is_atom() {
        t.atom(term.atom_id())
    } else if term.is_cons() {
        let (mut elem, mut rest, mut n) = (NONE, term, 0);
        while rest.is_cons() && n < 20 {
            let e = if depth == 0 { ANY } else { type_of(t, rest.head(), depth - 1) };
            elem = t.join(elem, e);
            (rest, n) = (rest.tail(), n + 1);
        }
        if rest.is_cons() {
            return t.kinds(CONS);
        }
        let end = type_of(t, rest, depth);
        t.cons(elem, end)
    } else if term.is_tuple() {
        if depth == 0 || term.arity() > 50 {
            return t.tuple_of_size(term.arity() as u32, true);
        }
        let elems = term.tuple_elems().iter().map(|&e| type_of(t, e, depth - 1)).collect();
        t.tuple(elems)
    } else if term.is_map() {
        let entries = crate::map::entries(term);
        if depth == 0 || entries.len() > 50 {
            return t.kinds(MAP);
        }
        let (mut key, mut val) = (NONE, NONE);
        for (k, v) in entries {
            let (k, v) = (type_of(t, k, depth - 1), type_of(t, v, depth - 1));
            (key, val) = (t.join(key, k), t.join(val, v));
        }
        t.map(key, val)
    } else {
        t.kinds(kind(term))
    }
}

fn kind(term: Eterm) -> u32 {
    if term.is_nil() {
        NIL
    } else if term.is_integer() {
        INT
    } else if term.is_float() {
        FLOAT
    } else if term.is_bitstring() {
        if crate::binary::bit_size(term).is_multiple_of(8) { BYTES } else { PART }
    } else if term.is_fun() {
        FUN
    } else if term.is_pid() {
        PID
    } else if term.is_port() {
        PORT
    } else if term.is_ref() {
        REF
    } else {
        assert!(term.is_record(), "what is {term}?");
        RECORD
    }
}

/// Whether `term` is one of the values of `ty`, as far as [`MOST_ELEMENTS`] show.
fn holds(t: &Types, ty: Ty, term: Eterm) -> bool {
    if ty == ANY {
        return true;
    }
    let n = t.get(ty);
    if term.is_atom() {
        n.bits & ATOM != 0 && (n.atoms.is_empty() || n.atoms.contains(&term.atom_id()))
    } else if term.is_integer() {
        let within = match term.as_small() {
            Some(x) => (n.lo..=n.hi).contains(&x),
            None => n.lo == LEAST || n.hi == MOST,
        };
        n.bits & INT != 0 && within
    } else if term.is_cons() {
        let (mut rest, mut seen) = (term, 0);
        while rest.is_cons() {
            if n.elem != ANY && seen < MOST_ELEMENTS && !holds(t, n.elem, rest.head()) {
                return false;
            }
            (rest, seen) = (rest.tail(), seen + 1);
        }
        n.bits & CONS != 0 && holds(t, n.term, rest)
    } else if term.is_tuple() {
        let one = |shape: &Shape, term: Eterm| {
            let (size, elems) = (shape.size as usize, term.tuple_elems());
            let known = shape.elems.len() - shape.again as usize;
            (if shape.exact { elems.len() == size } else { elems.len() >= size })
                && shape.elems[..known].iter().zip(elems).all(|(&ty, &e)| holds(t, ty, e))
        };
        n.bits & TUPLE != 0
            && n.tuples.iter().any(|shape| {
                let mut link = term;
                while link.is_tuple() && one(shape, link) {
                    if !shape.again {
                        return true;
                    }
                    // What may end a chain may look like a link of it.
                    link = link.tuple_elems()[shape.size as usize - 1];
                    if holds(t, shape.elems[shape.elems.len() - 1], link) {
                        return true;
                    }
                }
                false
            })
    } else if term.is_map() {
        let mut entries = crate::map::entries(term).into_iter().take(MOST_ELEMENTS);
        n.bits & MAP != 0 && entries.all(|(k, v)| holds(t, n.key, k) && holds(t, n.val, v))
    } else if term.is_fun() {
        n.bits & FUN != 0
    } else {
        n.bits & kind(term) != 0
    }
}

#[test]
fn a_broken_promise_is_noticed() {
    let mut p = crate::process::Process::new(1, crate::process::Entry::Rust(None), crate::process::MIN_HEAP_SIZE, crate::asm_ctx::alloc_stack(64 * 1024));
    let (one, two) = (Eterm::small(1), Eterm::small(2));
    let pair = crate::heap::make_tuple(&mut p, &[one, two]);
    let cell = crate::heap::make_cons(&mut p, one, Eterm::NIL);
    let broken = |module, name, args: &[Eterm], answer| {
        let mut promise = Promise::of(module, name, args.len() as u8).expect("a row");
        let given = promise.given(args);
        promise.broken(&given, answer).is_some()
    };
    assert!(broken("erlang", "tuple_size", &[pair], pair));
    assert!(!broken("erlang", "tuple_size", &[pair], two));
    // It does not return for a list.
    assert!(broken("erlang", "tuple_size", &[cell], two));
    assert!(broken("erlang", "element", &[one, pair], two));
    assert!(!broken("erlang", "element", &[one, pair], one));
    assert!(broken("erlang", "hd", &[cell], two));
    assert!(broken("erlang", "tl", &[cell], one));
    assert!(!broken("erlang", "tl", &[cell], Eterm::NIL));
    assert!(broken("erlang", "integer_to_list", &[one], Eterm::NIL));
    assert!(broken("erlang", "=:=", &[pair, cell], Eterm::TRUE));
    assert!(broken("erlang", "/=", &[pair, cell], Eterm::FALSE));
    assert!(!broken("erlang", "=:=", &[pair, pair], Eterm::TRUE));
    assert!(!broken("erlang", "=:=", &[pair, cell], Eterm::FALSE));
}

#[test]
fn a_chain_ends_where_it_may() {
    let mut p = crate::process::Process::new(1, crate::process::Entry::Rust(None), crate::process::MIN_HEAP_SIZE, crate::asm_ctx::alloc_stack(64 * 1024));
    let mut t = Types::new();
    let (int, atom, nil) = (t.kinds(INT), t.kinds(ATOM), t.kinds(NIL));
    let end = t.tuple(vec![int, atom, nil]);
    let chain = t.chain(vec![int, atom, end]);
    let link = |p: &mut _, last| crate::heap::make_tuple(p, &[Eterm::small(1), crate::atom!("true"), last]);
    let only_end = link(&mut p, Eterm::NIL);
    assert!(!holds(&t, chain, only_end));
    let mut long = only_end;
    for _ in 0..3 {
        long = link(&mut p, long);
        assert!(holds(&t, chain, long), "{long}");
    }
    let other = link(&mut p, Eterm::small(1));
    let other = link(&mut p, other);
    assert!(!holds(&t, chain, other));
}
