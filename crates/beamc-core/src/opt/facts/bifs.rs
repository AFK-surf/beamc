//! What the built-in functions return, and what they took if they returned.
//!
//! The compiler of the language leaves out a test when it knows what a built-in returns
//! (`beam_call_types.erl`), so the BIF registry also declares the types of the functions `beamrt` implements.
//! A row here is a promise of the runtime, checked against it by
//! `beamrt::scope::hostile::built_ins_return_what_the_compiler_was_promised`.
//!
//! Of a function written in Erlang a row says how its result follows from its arguments, which
//! what is found in its code cannot say for all callers at once. That is only believed if it is
//! proved: with sets nothing is known of in place of the arguments (`arguments`) its code must
//! return no more than the row says. Only entries that beamrt implements can describe a builtin call.

use super::types::*;
use crate::abi_names::{bif_family, ERL_INIT_ON_LOADS, PRIM_TTY_NIF_MODULE};
use crate::ssa::bifs::{bif_first, choose_target, CallResolution};
pub use crate::ssa::bifs::{Ret, Row, ROWS};
use crate::ssa::bifs::{CONSP, LISTP, NUM};
use crate::ssa::SsaProgram;
use alloc::string::String;
use alloc::vec::Vec;

/// The rows by the atoms of one program: `(module atom, function atom, arity, row)`, ascending.
#[derive(Debug, Clone, Default)]
pub struct Bifs {
    rows: Vec<(u32, u32, u32, u32)>,
    /// The program's own function of the name of each row that says something, if a call goes to it.
    pub functions: Vec<u32>,
    /// Modules that may supply an export or preloaded NIF at runtime, indexed by atom.
    modules: Vec<bool>,
    /// The atom `monitor`, or `u32::MAX`.
    monitor: u32,
}

/// What a call of a name comes to that no function of the program is known to have.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Called {
    /// This one of `ROWS` tells of it.
    Row(usize),
    /// It raises: there is no such function.
    Missing,
    /// Nothing is known of it.
    Unknown,
}

fn atom_named(sorted: &[u32], atoms: &[String], name: &str) -> Option<u32> {
    let mut lo = 0;
    let mut hi = sorted.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if atoms[sorted[mid] as usize].as_str() < name {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    if lo < sorted.len() && atoms[sorted[lo] as usize].as_str() == name {
        Some(sorted[lo])
    } else {
        None
    }
}

/// The atoms by name: a bottom-up merge sort.
fn by_name(atoms: &[String]) -> Vec<u32> {
    let n = atoms.len();
    let mut from: Vec<u32> = Vec::with_capacity(n);
    let mut k = 0;
    while k < n {
        from.push(k as u32);
        k += 1;
    }
    let mut run = 1;
    while run < n {
        let mut to: Vec<u32> = Vec::with_capacity(n);
        let mut lo = 0;
        while lo < n {
            merge(&from, lo, run, atoms, &mut to);
            lo += 2 * run;
        }
        from = to;
        run *= 2;
    }
    from
}

/// Append the merge of the runs of `run` atoms at `lo` and after it to `to`.
fn merge(from: &[u32], lo: usize, run: usize, atoms: &[String], to: &mut Vec<u32>) {
    let mid = if lo + run < from.len() { lo + run } else { from.len() };
    let hi = if mid + run < from.len() { mid + run } else { from.len() };
    let (mut a, mut b) = (lo, mid);
    while a < mid || b < hi {
        let left = b >= hi || (a < mid && atoms[from[a] as usize] <= atoms[from[b] as usize]);
        if left {
            to.push(from[a]);
            a += 1;
        } else {
            to.push(from[b]);
            b += 1;
        }
    }
}

impl Bifs {
    pub fn new(ssa: &SsaProgram) -> Bifs {
        let atoms = &ssa.atom_table;
        let sorted = by_name(atoms);
        let mut rows = Vec::with_capacity(ROWS.len());
        let mut k = 0;
        while k < ROWS.len() {
            let r = &ROWS[k];
            if let (Some(m), Some(f)) = (atom_named(&sorted, atoms, r.module), atom_named(&sorted, atoms, r.function)) {
                rows.push((m, f, r.arity as u32, k as u32));
            }
            k += 1;
        }
        rows.sort_unstable();
        let monitor = atom_named(&sorted, atoms, "monitor").unwrap_or(u32::MAX);
        let mut modules = Vec::new();
        modules.resize(atoms.len(), false);
        k = 0;
        while k < ssa.functions.len() {
            modules[ssa.functions[k].mod_atom as usize] = true;
            k += 1;
        }
        k = 0;
        while k < ERL_INIT_ON_LOADS.len() {
            if let Some(m) = atom_named(&sorted, atoms, ERL_INIT_ON_LOADS[k]) {
                modules[m as usize] = true;
            }
            k += 1;
        }
        if let Some(m) = atom_named(&sorted, atoms, PRIM_TTY_NIF_MODULE) {
            modules[m as usize] = true;
        }
        k = 0;
        while k < bif_family::FAMILIES.len() {
            let family = &bif_family::FAMILIES[k];
            if family.preloaded_nif {
                if let Some(m) = atom_named(&sorted, atoms, family.module) {
                    modules[m as usize] = true;
                }
            }
            k += 1;
        }
        let mut b = Bifs { rows, functions: Vec::new(), modules, monitor };
        b.functions.resize(ROWS.len(), u32::MAX);
        k = 0;
        while k < ssa.exports.len() {
            let (m, f, arity, id) = ssa.exports[k];
            b.modules[m as usize] = true;
            if let Some(r) = b.index(m, f, arity as usize) {
                // As the call is resolved: the module of these has no more than a stub of them.
                if ROWS[r].says_something() && !bif_first(ROWS[r].module, ROWS[r].function, arity) {
                    b.functions[r] = id.0;
                }
            }
            k += 1;
        }
        b
    }

    /// Whether options of type `t` ask for a monitor, and for nothing else.
    pub fn monitors(&self, t: &mut Types, options: Ty) -> bool {
        let monitor = t.atom(self.monitor);
        let n = t.get(options);
        n.bits == CONS && n.elem == monitor
    }

    /// Which of `ROWS` tells of a call of this name: none if it is one of a function the program has,
    /// or if there is nothing to tell.
    pub fn built_in(&self, module: u32, function: u32, arity: usize) -> Option<usize> {
        self.tells(self.index(module, function, arity))
    }

    /// What a call of this name comes to.
    pub fn called(&self, module: u32, function: u32, arity: usize) -> Called {
        let row = self.index(module, function, arity);
        if let Some(r) = self.tells(row) {
            Called::Row(r)
        } else if self.missing(module, row) {
            Called::Missing
        } else {
            Called::Unknown
        }
    }

    /// `row`, if it tells of a call of its name.
    fn tells(&self, row: Option<usize>) -> Option<usize> {
        match row {
            Some(r) if ROWS[r].runtime && ROWS[r].says_something() && self.functions[r] == u32::MAX => Some(r),
            _ => None,
        }
    }

    /// The runtime has neither an export nor a builtin for a name in `module` of which `row` is.
    /// A present or preloaded module may install an export whose definition is not here.
    fn missing(&self, module: u32, row: Option<usize>) -> bool {
        if self.modules.get(module as usize).copied().unwrap_or(true) {
            return false;
        }
        let bif = match row {
            Some(r) if ROWS[r].runtime => Some(r),
            _ => None,
        };
        matches!(choose_target(bif, false, None), CallResolution::Missing)
    }

    /// Which of `ROWS` is of this name.
    fn index(&self, module: u32, function: u32, arity: usize) -> Option<usize> {
        let key = (module, function, arity as u32, 0);
        let mut lo = 0;
        let mut hi = self.rows.len();
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if self.rows[mid] < key {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        if lo < self.rows.len() && (self.rows[lo].0, self.rows[lo].1, self.rows[lo].2) == (module, function, arity as u32) {
            Some(self.rows[lo].3 as usize)
        } else {
            None
        }
    }
}

/// What argument `k` of `r` was if the function returned.
pub fn taken(t: &mut Types, r: &Row, k: usize) -> Ty {
    let a = if k < 3 { r.args[k] } else { 0 };
    if a == 0 {
        ANY
    } else if a == LISTP {
        t.list(ANY)
    } else if a == CONSP {
        let nil = t.kinds(NIL);
        t.cons(ANY, nil)
    } else {
        t.kinds(a)
    }
}

fn boolean(t: &mut Types) -> Ty {
    t.atoms(crate::abi::ATOM_TRUE, crate::abi::ATOM_FALSE)
}

/// The elements of a list that is all there.
fn elements(t: &mut Types, l: Ty) -> Ty {
    let nil = t.kinds(NIL);
    let c = t.cons(ANY, nil);
    let c = t.meet(l, c);
    t.get(c).elem
}

/// The proper list `l` may be, ending in `end` instead of `[]`.
fn ended(t: &mut Types, l: Ty, end: Ty) -> Ty {
    let bits = t.bits(l);
    let elem = elements(t, l);
    let mut out = if bits & NIL != 0 { end } else { NONE };
    if elem != NONE {
        // A list in front of a list is one list.
        let c = {
            let n = t.get(end).clone();
            let e = t.join(elem, n.elem);
            let only_end = if end == ANY {
                ANY
            } else {
                let cells = t.kinds(CONS);
                let rest = t.without(end, cells);
                t.join(rest, n.term)
            };
            t.cons(e, only_end)
        };
        out = t.join(out, c);
    }
    out
}

/// Integers stay integers, and a float makes a float.
pub fn arithmetic(t: &mut Types, args: &[Ty]) -> Ty {
    let mut all_int = true;
    let mut a_float = false;
    let mut k = 0;
    while k < args.len() {
        let b = t.bits(args[k]) & NUM;
        all_int &= b == INT;
        a_float |= b == FLOAT;
        k += 1;
    }
    if all_int {
        return t.kinds(INT);
    }
    t.kinds(if a_float {
        FLOAT
    } else {
        NUM
    })
}

/// The sum of two integers of these types (`minus`: the difference).
pub fn sum(t: &mut Types, a: Ty, b: Ty, minus: bool) -> Ty {
    let args = [a, b];
    let (a, b) = (t.get(a).clone(), t.get(b).clone());
    if a.bits != INT || b.bits != INT {
        return arithmetic(t, &args);
    }
    let (lo, hi) = if minus { (negative(b.hi), negative(b.lo)) } else { (b.lo, b.hi) };
    let (lo, hi) = (plus(a.lo, lo), plus(a.hi, hi));
    t.ints(if lo == MOST { LEAST } else { lo }, if hi == LEAST { MOST } else { hi })
}

fn negative(x: i64) -> i64 {
    if x == LEAST {
        MOST
    } else if x == MOST {
        LEAST
    } else {
        -x
    }
}

/// The sum of two bounds on the same side: none if either is none, or if it is past all bounds.
fn plus(a: i64, b: i64) -> i64 {
    if a == LEAST || a == MOST {
        a
    } else if b == LEAST || b == MOST {
        b
    } else {
        a.saturating_add(b)
    }
}

/// What `r` returns for arguments of the types `args`, which are already met with `taken`.
/// `index` is the value of argument 0 or 1 where it is a constant tuple index, and of
/// `spawn_opt/4` whether the only option is `monitor`.
pub fn returned(t: &mut Types, r: &Row, args: &[Ty], index: Option<u32>) -> Ty {
    let mut k = 0;
    while k < args.len() {
        if args[k] == NONE {
            return NONE;
        }
        k += 1;
    }
    match r.ret {
        Ret::Any => ANY,
        Ret::Kinds(NUM) => arithmetic(t, args),
        Ret::Kinds(b) => t.kinds(b),
        Ret::Bool | Ret::Predicate(_) => boolean(t),
        Ret::TupleSize | Ret::BitstringSize => t.kinds(INT),
        Ret::Never => NONE,
        Ret::Raise => {
            let class = t.atoms(crate::abi::ATOM_ERROR, crate::abi::ATOM_EXIT);
            let throw = t.atom(crate::abi::ATOM_THROW);
            let class = t.join(class, throw);
            if t.leq(args[0], class) && t.bits(args[2]) == NIL {
                NONE
            } else {
                t.atom(crate::abi::ATOM_BADARG)
            }
        }
        Ret::List => t.list(ANY),
        Ret::Cons => {
            let nil = t.kinds(NIL);
            t.cons(ANY, nil)
        }
        Ret::Pair(a, b) => {
            let a = t.kinds(a);
            let b = t.kinds(b);
            t.tuple(alloc::vec![a, b])
        }
        Ret::SpawnOpt => {
            let pid = t.kinds(PID);
            let reference = t.kinds(REF);
            let pair = t.tuple(alloc::vec![pid, reference]);
            if index == Some(1) {
                pair
            } else {
                t.join(pid, pair)
            }
        }
        Ret::Hd => t.get(args[0]).elem,
        Ret::Tl => t.tail(args[0]),
        Ret::Element => match index {
            Some(i) if i > 0 => {
                let want = t.tuple_of_size(i, false);
                let tuple = t.meet(args[1], want);
                match t.element(tuple, i - 1) {
                    Some(e) => e,
                    None => ANY,
                }
            }
            _ => t.some_element(args[1]),
        },
        Ret::SetElement => match index {
            Some(i) if i > 0 => {
                let want = t.tuple_of_size(i, false);
                let tuple = t.meet(args[1], want);
                t.set_element(tuple, i - 1, args[2])
            }
            _ => t.sizes(args[1]),
        },
        Ret::TupleToList => {
            let one = t.tuple_of_size(1, false);
            if t.leq(args[0], one) {
                let nil = t.kinds(NIL);
                t.cons(ANY, nil)
            } else {
                t.list(ANY)
            }
        }
        Ret::ListToTuple => {
            let n = if t.bits(args[0]) & NIL == 0 { 1 } else { 0 };
            t.tuple_of_size(n, false)
        }
        Ret::Append | Ret::Reverse => ended(t, args[0], args[1]),
        Ret::Subtract => {
            let e = elements(t, args[0]);
            t.list(e)
        }
        Ret::Either => t.join(args[0], args[1]),
        Ret::MapValue => t.get(args[1]).val,
        Ret::MapValueOr => {
            let v = t.get(args[1]).val;
            t.join(v, args[2])
        }
        Ret::MapFind => {
            let v = t.get(args[1]).val;
            let error = t.atom(crate::abi::ATOM_ERROR);
            if v == NONE {
                return error;
            }
            let ok = t.atom(crate::abi::ATOM_OK);
            let found = t.tuple(alloc::vec![ok, v]);
            t.join(found, error)
        }
        Ret::MapTake => {
            let v = t.get(args[1]).val;
            let error = t.atom(crate::abi::ATOM_ERROR);
            if v == NONE {
                return error;
            }
            let found = t.tuple(alloc::vec![v, args[1]]);
            t.join(found, error)
        }
        Ret::MapKeys => {
            let k = t.get(args[0]).key;
            t.list(k)
        }
        Ret::MapValues => {
            let v = t.get(args[0]).val;
            t.list(v)
        }
        Ret::MapToList if t.bits(args[0]) != MAP => {
            let pair = t.tuple(alloc::vec![ANY, ANY]);
            t.list(pair)
        }
        Ret::MapToList => {
            let (k, v) = (t.get(args[0]).key, t.get(args[0]).val);
            if k == NONE || v == NONE {
                return t.kinds(NIL);
            }
            let pair = t.tuple(alloc::vec![k, v]);
            t.list(pair)
        }
        Ret::MapNew => t.map(NONE, NONE),
        Ret::MapPut | Ret::MapUpdate => put_pair(t, args[2], args[0], args[1]),
        Ret::MapMerge => {
            let (k, v) = (t.get(args[1]).key, t.get(args[1]).val);
            put_pair(t, args[0], k, v)
        }
        Ret::MapRemove => args[1],
        Ret::MapFromKeys => {
            let k = elements(t, args[0]);
            t.map(k, if k == NONE { NONE } else { args[1] })
        }
        Ret::MapFromList => {
            let e = elements(t, args[0]);
            if e == NONE {
                return t.map(NONE, NONE);
            }
            let pair = t.tuple_of_size(2, true);
            let pair = t.meet(e, pair);
            match (t.element(pair, 0), t.element(pair, 1)) {
                (Some(k), Some(v)) => t.map(k, v),
                _ => t.kinds(MAP),
            }
        }
        Ret::Some(a) => some_of(t, args[a as usize]),
        Ret::All(a) => {
            let e = t.in_list(args[a as usize]);
            if t.bits(args[a as usize]) == CONS {
                let nil = t.kinds(NIL);
                t.cons(e, nil)
            } else {
                some_of(t, args[a as usize])
            }
        }
        Ret::Rest(a) => rest_of(t, args[a as usize]),
        Ret::Partition(a) => {
            let l = some_of(t, args[a as usize]);
            t.tuple(alloc::vec![l, l])
        }
        Ret::Split(a) => {
            let l = some_of(t, args[a as usize]);
            let r = rest_of(t, args[a as usize]);
            t.tuple(alloc::vec![l, r])
        }
        Ret::Search(a) => {
            let no = t.atom(crate::abi::ATOM_FALSE);
            let e = t.in_list(args[a as usize]);
            if e == NONE {
                return no;
            }
            let found = t.tuple(alloc::vec![ANY, e]);
            t.join(found, no)
        }
        Ret::Repeat => t.list(args[1]),
        Ret::Zip => {
            let (a, b) = (t.in_list(args[0]), t.in_list(args[1]));
            if a == NONE || b == NONE {
                return t.kinds(NIL);
            }
            let pair = t.tuple(alloc::vec![a, b]);
            list_as(t, pair, t.bits(args[0]) == CONS || t.bits(args[1]) == CONS)
        }
        Ret::Unzip => {
            let pair = t.tuple_of_size(2, true);
            let e = t.in_list(args[0]);
            let pair = t.meet(e, pair);
            let (a, b) = match (t.element(pair, 0), t.element(pair, 1)) {
                (Some(a), Some(b)) => (a, b),
                _ => (ANY, ANY),
            };
            let some = t.bits(args[0]) == CONS;
            let (a, b) = (list_as(t, a, some), list_as(t, b, some));
            t.tuple(alloc::vec![a, b])
        }
        Ret::Mapped => {
            if t.in_list(args[1]) == NONE {
                return t.kinds(NIL);
            }
            let e = answer(t, args[0]);
            list_as(t, e, t.bits(args[1]) == CONS || args.len() == 3 && t.bits(args[2]) == CONS)
        }
        Ret::Fold => {
            let last = answer(t, args[0]);
            if t.bits(args[2]) == CONS && r.args[2] == LISTP {
                last
            } else {
                t.join(args[1], last)
            }
        }
        Ret::MapFold => {
            let e = answer(t, args[0]);
            let pair = t.tuple_of_size(2, true);
            let pair = t.meet(e, pair);
            let (e, last) = match (t.element(pair, 0), t.element(pair, 1)) {
                (Some(e), Some(last)) => (e, last),
                _ => (ANY, ANY),
            };
            let l = if t.bits(args[2]) == CONS {
                let nil = t.kinds(NIL);
                t.cons(e, nil)
            } else {
                t.list(e)
            };
            let last = if t.bits(args[2]) == CONS { last } else { t.join(args[1], last) };
            t.tuple(alloc::vec![l, last])
        }
        Ret::MapAnswer => {
            let (k, v) = (t.get(args[2]).key, t.get(args[2]).val);
            let new = answer(t, args[1]);
            let v = t.join(v, new);
            t.map(k, if k == NONE { NONE } else { v })
        }
        Ret::MapMapped if t.bits(args[1]) != MAP => t.kinds(MAP),
        Ret::MapMapped => {
            let (k, v) = (t.get(args[1]).key, answer(t, args[0]));
            t.map(k, if k == NONE { NONE } else { v })
        }
        // `none` is the only atom it returns. Not asked for an iterator it makes a list.
        Ret::MapNext if t.bits(args[2]) != ATOM => ANY,
        Ret::MapNext => {
            let (k, v) = (t.get(args[1]).key, t.get(args[1]).val);
            let none = t.kinds(ATOM);
            if k == NONE || v == NONE {
                return none;
            }
            let map = t.map(k, v);
            let rest = t.cons(ANY, map);
            let end = t.join(rest, none);
            let chain = t.chain(alloc::vec![k, v, end]);
            t.join(chain, none)
        }
        Ret::MapSome(a) if t.bits(args[a as usize]) != MAP => t.kinds(MAP),
        Ret::MapSome(a) => {
            let (k, v) = (t.get(args[a as usize]).key, t.get(args[a as usize]).val);
            t.map(k, v)
        }
        Ret::KeyFind => {
            let no = t.atom(crate::abi::ATOM_FALSE);
            // The end of the list may not have been looked at.
            let e = t.in_list(args[2]);
            let want = t.tuple_of_size(index.unwrap_or(0), false);
            let mut found = t.meet(e, want);
            if let Some(i) = index {
                if i > 0 {
                    let key = t.equal_to(args[0]);
                    found = t.with_element(found, i - 1, key);
                }
            }
            t.join(found, no)
        }
    }
}

/// What a fun of type `f` returns, if `f` is one.
fn answer(t: &Types, f: Ty) -> Ty {
    t.get(f).ret
}

/// A proper list of `e`: with an element if `some`.
fn list_as(t: &mut Types, e: Ty, some: bool) -> Ty {
    if some {
        let nil = t.kinds(NIL);
        t.cons(e, nil)
    } else {
        t.list(e)
    }
}

fn some_of(t: &mut Types, l: Ty) -> Ty {
    let e = t.in_list(l);
    if e == NONE {
        t.kinds(NIL)
    } else {
        t.list(e)
    }
}

fn rest_of(t: &mut Types, l: Ty) -> Ty {
    let nil = t.kinds(NIL);
    let cells = t.kinds(CONS);
    let cells = t.meet(l, cells);
    if cells == NONE {
        return nil;
    }
    t.join(nil, cells)
}

/// The arguments of round `k` of a row, for the sets `e` and `e2`: every one is any term, but what
/// the row reads of it is of these sets. `None` after the last round, and at once if the row
/// cannot be proved so.
///
/// A row is proved if its function returns what `returned` says in every round for sets nothing is
/// known of (`Types::variable`). Then the same is true with any others in their place, so of
/// arguments that are within a round (`promised`).
pub fn arguments(t: &mut Types, r: &Row, k: u32, e: Ty, e2: Ty) -> Option<Vec<Ty>> {
    let mut args = Vec::new();
    args.resize(r.arity as usize, ANY);
    match r.ret {
        Ret::Rest(a) | Ret::Split(a) if k == 0 => args[a as usize] = t.list_ending(e, e2),
        Ret::Unzip if k <= 1 => {
            let pair = t.tuple(alloc::vec![e, e2]);
            let pair = t.any_but_pair(pair);
            args[0] = t.any_list_of(pair);
            only_cells(t, &mut args, k, 0);
        }
        Ret::Some(a) | Ret::Partition(a) | Ret::Search(a) if k == 0 => {
            args[a as usize] = t.any_list_of(e);
        }
        Ret::All(a) if k <= 1 => {
            args[a as usize] = t.any_list_of(e);
            only_cells(t, &mut args, k, a as u32);
        }
        Ret::Repeat if k == 0 => args[1] = e,
        Ret::Zip if k <= 2 => {
            args[0] = t.any_list_of(e);
            args[1] = t.any_list_of(e2);
            only_cells(t, &mut args, k, k / 2);
        }
        Ret::Mapped if k <= r.arity as u32 => {
            args[0] = t.any_fun_of(e);
            if k == r.arity as u32 {
                args[1] = t.kinds(ANY_BITS & !CONS);
            } else {
                only_cells(t, &mut args, k, k);
            }
        }
        Ret::Fold if k == 0 || k == 1 && r.args[2] == LISTP => {
            args[0] = t.any_fun_of(e);
            if k == 0 {
                args[1] = e;
            } else {
                args[2] = t.kinds(CONS);
            }
        }
        Ret::MapFold if k <= 1 => {
            let pair = t.tuple(alloc::vec![e, e2]);
            let pair = t.any_but_pair(pair);
            args[0] = t.any_fun_of(pair);
            if k == 0 {
                args[1] = e2;
            } else {
                args[2] = t.kinds(CONS);
            }
        }
        Ret::MapAnswer if k == 0 => {
            args[1] = t.any_fun_of(e);
            args[2] = t.map(e2, e);
        }
        Ret::Append if k <= 1 => {
            args[0] = t.any_list_of(e);
            args[1] = t.list_ending(e, e2);
            only_cells(t, &mut args, k, 0);
        }
        Ret::MapMapped if k == 0 => {
            args[0] = t.any_fun_of(e);
            args[1] = t.map(e2, ANY);
        }
        Ret::MapSome(a) if k == 0 => args[a as usize] = t.map(e, e2),
        Ret::Subtract if k == 0 => args[0] = t.any_list_of(e),
        _ => return None,
    }
    Some(args)
}

/// After round 0, only the cons cells of argument `a`.
fn only_cells(t: &mut Types, args: &mut [Ty], k: u32, a: u32) {
    if k > 0 {
        let cells = t.kinds(CONS);
        args[a as usize] = t.meet(args[a as usize], cells);
    }
}

/// Sets that `args` are most likely within round `k` of `r` for: whether they are is another
/// question.
fn sets(t: &mut Types, r: &Row, k: u32, args: &[Ty]) -> (Ty, Ty) {
    match r.ret {
        Ret::Rest(a) | Ret::Split(a) => ending(t, args[a as usize]),
        Ret::Unzip => {
            let e = t.in_list(args[0]);
            pair_of(t, e)
        }
        Ret::Some(a) | Ret::Partition(a) | Ret::Search(a) | Ret::All(a) => (t.in_list(args[a as usize]), NONE),
        Ret::Subtract => (t.in_list(args[0]), NONE),
        Ret::Repeat => (args[1], NONE),
        Ret::Zip => (t.in_list(args[0]), t.in_list(args[1])),
        Ret::Mapped => (answer(t, args[0]), NONE),
        Ret::Fold => {
            let last = answer(t, args[0]);
            (if k == 0 { t.join(args[1], last) } else { last }, NONE)
        }
        Ret::MapFold => {
            let both = answer(t, args[0]);
            let (e, last) = pair_of(t, both);
            (e, if k == 0 { t.join(args[1], last) } else { last })
        }
        Ret::MapAnswer => {
            let (key, val) = (t.get(args[2]).key, t.get(args[2]).val);
            let new = answer(t, args[1]);
            (t.join(val, new), key)
        }
        Ret::Append => {
            let (e, end) = ending(t, args[1]);
            let first = t.in_list(args[0]);
            (t.join(first, e), end)
        }
        Ret::MapSome(a) => (t.get(args[a as usize]).key, t.get(args[a as usize]).val),
        Ret::MapMapped => (answer(t, args[0]), t.get(args[1]).key),
        _ => (NONE, NONE),
    }
}

/// The elements of a list `l`, and what `l` is or ends in.
fn ending(t: &mut Types, l: Ty) -> (Ty, Ty) {
    let (elem, end) = (t.get(l).elem, t.get(l).term);
    let cells = t.kinds(CONS);
    let other = t.without(l, cells);
    (elem, t.join(other, end))
}

/// The elements of the pairs in `e`.
fn pair_of(t: &mut Types, e: Ty) -> (Ty, Ty) {
    let pair = t.tuple_of_size(2, true);
    let pair = t.meet(e, pair);
    match (t.element(pair, 0), t.element(pair, 1)) {
        (Some(a), Some(b)) => (a, b),
        _ => (ANY, ANY),
    }
}

/// What a function that `r` is proved of returns for `args`: what all rounds say that these are
/// within.
pub fn promised(t: &mut Types, r: &Row, args: &[Ty]) -> Ty {
    let mut says = ANY;
    let mut k = 0;
    let mut more = true;
    while more {
        let (e, e2) = sets(t, r, k, args);
        match arguments(t, r, k, e, e2) {
            None => more = false,
            Some(round) => {
                if t.leq_all(args, &round) {
                    let one = returned(t, r, &round, None);
                    says = t.meet(says, one);
                }
                k += 1;
            }
        }
    }
    says
}

/// The map `m` with a `key` that may be new and a `val`.
pub fn put_pair(t: &mut Types, m: Ty, key: Ty, val: Ty) -> Ty {
    let (k, v) = (t.get(m).key, t.get(m).val);
    let k = t.join(k, key);
    let v = t.join(v, val);
    t.map(k, v)
}
