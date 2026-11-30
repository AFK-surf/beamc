//! Bounded match-specification evaluator (`ets:select/2`, `ets:match/2`,
//! `ets:match_object/2`, `ets:select_count/2`, `ets:select_delete/2`).
//!
//! Evaluation is purely data-driven (no compilation, no interpreter of BEAM
//! code) and bounded by [`STEP_LIMIT`] steps and [`DEPTH_LIMIT`] nesting per
//! object, so a hostile match spec cannot stall a scheduler.

use crate::nif::atom;
use crate::nif::heap::{self, Heap, OwnedTerm, Term, View, NIL};
use core::cmp::Ordering;

pub const STEP_LIMIT: usize = 100_000;
pub const DEPTH_LIMIT: usize = 256;

#[derive(Debug)]
struct Clause {
    head: OwnedTerm,
    guards: Vec<OwnedTerm>,
    body: Vec<OwnedTerm>,
    nvars: usize,
    /// Variable numbers bound by the head, ascending (`'$$'` order).
    head_vars: Vec<usize>,
}

/// A validated match specification.
#[derive(Debug)]
pub struct MatchSpec {
    clauses: Vec<Clause>,
}

/// Why a match spec was rejected.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BadMatchSpec(pub String);

fn var_index(t: Term) -> Option<usize> {
    let s = heap::atom_text(t)?;
    let n = s.strip_prefix('$')?;
    if n.is_empty() || !n.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    n.parse::<usize>().ok().filter(|&i| i <= 100_000_000)
}

fn collect_vars(t: Term, acc: &mut Vec<usize>) {
    if let Some(i) = var_index(t) {
        acc.push(i);
        return;
    }
    match heap::view(t) {
        View::Tuple(e) => e.iter().for_each(|&x| collect_vars(x, acc)),
        View::Cons(h, tl) => {
            collect_vars(h, acc);
            collect_vars(tl, acc);
        }
        View::Map { keys, vals } => {
            keys.iter().for_each(|&x| collect_vars(x, acc));
            vals.iter().for_each(|&x| collect_vars(x, acc));
        }
        _ => {}
    }
}

impl MatchSpec {
    /// Validates `[{Head, Guards, Body}]`.
    pub fn compile(ms: Term) -> Result<MatchSpec, BadMatchSpec> {
        let items =
            heap::list_to_vec(ms).ok_or_else(|| BadMatchSpec("not a proper list".into()))?;
        let mut clauses = Vec::with_capacity(items.len());
        for c in items {
            let Some([head, guards, body]) = heap::tuple_elems(c) else {
                return Err(BadMatchSpec(format!(
                    "clause {} is not a 3-tuple",
                    heap::format_term(c)
                )));
            };
            let guards = heap::list_to_vec(*guards)
                .ok_or_else(|| BadMatchSpec("guards not a list".into()))?;
            let body =
                heap::list_to_vec(*body).ok_or_else(|| BadMatchSpec("body not a list".into()))?;
            if body.is_empty() {
                return Err(BadMatchSpec("empty body".into()));
            }
            let is_var_or_wild = var_index(*head).is_some() || heap::atom_text(*head) == Some("_");
            if !is_var_or_wild && heap::tuple_elems(*head).is_none() {
                return Err(BadMatchSpec(
                    "head must be a tuple, '_' or a variable".into(),
                ));
            }
            let mut head_vars = Vec::new();
            collect_vars(*head, &mut head_vars);
            head_vars.sort_unstable();
            head_vars.dedup();
            let mut all = head_vars.clone();
            for x in guards.iter().chain(body.iter()) {
                collect_vars(*x, &mut all);
            }
            let nvars = all.iter().max().map_or(0, |m| m + 1);
            clauses.push(Clause {
                head: OwnedTerm::new(*head),
                guards: guards.into_iter().map(OwnedTerm::new).collect(),
                body: body.into_iter().map(OwnedTerm::new).collect(),
                nvars,
                head_vars,
            });
        }
        Ok(MatchSpec { clauses })
    }

    /// `[{Pattern, [], ['$$']}]` (`ets:match/2`).
    pub fn from_match_pattern(pattern: Term) -> Result<MatchSpec, BadMatchSpec> {
        let mut h = Heap::new();
        let body = h.list(&[heap::mk_atom("$$")]);
        let c = h.tuple(&[pattern, NIL, body]);
        let ms = h.list(&[c]);
        Self::compile(ms)
    }

    /// `[{Pattern, [], ['$_']}]` (`ets:match_object/2`).
    pub fn from_object_pattern(pattern: Term) -> Result<MatchSpec, BadMatchSpec> {
        let mut h = Heap::new();
        let body = h.list(&[heap::mk_atom("$_")]);
        let c = h.tuple(&[pattern, NIL, body]);
        let ms = h.list(&[c]);
        Self::compile(ms)
    }

    /// If every clause head fixes the key at `keypos` (1-based) to a ground
    /// term, returns those keys (enables key lookups instead of a full scan).
    pub fn bound_keys(&self, keypos: usize) -> Option<Vec<Term>> {
        let mut out = Vec::new();
        for c in &self.clauses {
            let e = heap::tuple_elems(c.head.term())?;
            let k = *e.get(keypos - 1)?;
            if !is_ground(k) {
                return None;
            }
            out.push(k);
        }
        Some(out)
    }

    /// Runs the spec against `obj`; returns the body result of the first matching clause.
    pub fn run(&self, obj: Term, out: &mut Heap) -> Option<Term> {
        for c in &self.clauses {
            let mut ev = Eval {
                vars: vec![None; c.nvars],
                head_vars: &c.head_vars,
                obj,
                steps: 0,
            };
            if !ev.matches(c.head.term(), obj, 0) {
                continue;
            }
            let mut ok = true;
            for g in &c.guards {
                match ev.eval(g.term(), out, 0) {
                    Some(t) if t == heap::true_term() => {}
                    _ => {
                        ok = false;
                        break;
                    }
                }
            }
            if !ok {
                continue;
            }
            let mut result = NIL;
            for b in &c.body {
                match ev.eval(b.term(), out, 0) {
                    Some(t) => result = t,
                    None => return Some(heap::mk_atom("EXIT")),
                }
            }
            return Some(result);
        }
        None
    }
}

fn is_ground(t: Term) -> bool {
    if var_index(t).is_some() || heap::atom_text(t) == Some("_") {
        return false;
    }
    match heap::view(t) {
        View::Tuple(e) => e.iter().all(|&x| is_ground(x)),
        View::Cons(h, tl) => is_ground(h) && is_ground(tl),
        View::Map { keys, vals } => {
            keys.iter().all(|&x| is_ground(x)) && vals.iter().all(|&x| is_ground(x))
        }
        _ => true,
    }
}

struct Eval<'c> {
    vars: Vec<Option<Term>>,
    head_vars: &'c [usize],
    obj: Term,
    steps: usize,
}

impl Eval<'_> {
    fn tick(&mut self) -> bool {
        self.steps += 1;
        self.steps <= STEP_LIMIT
    }

    fn matches(&mut self, pat: Term, t: Term, depth: usize) -> bool {
        if !self.tick() || depth > DEPTH_LIMIT {
            return false;
        }
        if heap::atom_text(pat) == Some("_") {
            return true;
        }
        if let Some(i) = var_index(pat) {
            return match self.vars[i] {
                Some(b) => heap::eq_exact(b, t),
                None => {
                    self.vars[i] = Some(t);
                    true
                }
            };
        }
        match (heap::view(pat), heap::view(t)) {
            (View::Tuple(pe), View::Tuple(te)) => {
                pe.len() == te.len()
                    && pe
                        .iter()
                        .zip(te.iter())
                        .all(|(&p, &x)| self.matches(p, x, depth + 1))
            }
            (View::Cons(ph, pt), View::Cons(th, tt)) => {
                self.matches(ph, th, depth + 1) && self.matches(pt, tt, depth + 1)
            }
            (View::Map { keys: pk, vals: pv }, View::Map { .. }) => {
                pk.iter()
                    .zip(pv.iter())
                    .all(|(&k, &v)| match heap::map_get(t, k) {
                        Some(x) => self.matches(v, x, depth + 1),
                        None => false,
                    })
            }
            _ => heap::eq_exact(pat, t),
        }
    }

    fn eval(&mut self, e: Term, out: &mut Heap, depth: usize) -> Option<Term> {
        if !self.tick() || depth > DEPTH_LIMIT {
            return None;
        }
        if let Some(name) = heap::atom_text(e) {
            return match name {
                "$_" => Some(self.obj),
                "$$" => {
                    let b: Vec<Term> = self
                        .head_vars
                        .iter()
                        .map(|&i| self.vars[i].unwrap_or(NIL))
                        .collect();
                    Some(out.list(&b))
                }
                _ => match var_index(e) {
                    Some(i) => self.vars.get(i).copied().flatten(),
                    None => Some(e),
                },
            };
        }
        match heap::view(e) {
            View::Tuple(el) => {
                if el.len() == 1 {
                    // {{A, B, ...}} constructs a tuple.
                    let inner = heap::tuple_elems(el[0])?;
                    let mut v = Vec::with_capacity(inner.len());
                    for &x in inner {
                        v.push(self.eval(x, out, depth + 1)?);
                    }
                    return Some(out.tuple(&v));
                }
                let f = heap::atom_text(el[0])?;
                if f == "const" && el.len() == 2 {
                    return Some(el[1]);
                }
                self.call(f, &el[1..], out, depth)
            }
            View::Cons(..) => {
                let mut items = Vec::new();
                let mut cur = e;
                while heap::is_list(cur) {
                    let (h, tl) = heap::cons_parts(cur);
                    items.push(self.eval(h, out, depth + 1)?);
                    cur = tl;
                }
                let tail = self.eval(cur, out, depth + 1)?;
                Some(out.list_with_tail(&items, tail))
            }
            View::Map { keys, vals } => {
                let mut pairs = Vec::with_capacity(keys.len());
                for (&k, &v) in keys.iter().zip(vals.iter()) {
                    pairs.push((self.eval(k, out, depth + 1)?, self.eval(v, out, depth + 1)?));
                }
                out.map(&pairs, false)
            }
            _ => Some(e),
        }
    }

    fn call(&mut self, f: &str, args: &[Term], out: &mut Heap, depth: usize) -> Option<Term> {
        // Short-circuit operators evaluate lazily.
        match (f, args.len()) {
            ("andalso", _) => {
                for &a in args {
                    let v = self.eval(a, out, depth + 1)?;
                    if v == heap::false_term() {
                        return Some(v);
                    }
                    if v != heap::true_term() {
                        return None;
                    }
                }
                return Some(heap::true_term());
            }
            ("orelse", _) => {
                for &a in args {
                    let v = self.eval(a, out, depth + 1)?;
                    if v == heap::true_term() {
                        return Some(v);
                    }
                    if v != heap::false_term() {
                        return None;
                    }
                }
                return Some(heap::false_term());
            }
            _ => {}
        }
        let mut a = Vec::with_capacity(args.len());
        for &x in args {
            a.push(self.eval(x, out, depth + 1)?);
        }
        bif(f, &a, out)
    }
}

fn as_bool(t: Term) -> Option<bool> {
    if t == heap::true_term() {
        Some(true)
    } else if t == heap::false_term() {
        Some(false)
    } else {
        None
    }
}

fn int(t: Term) -> Option<i128> {
    heap::int_value(t)
}

fn arith(op: &str, a: Term, b: Term, out: &mut Heap) -> Option<Term> {
    if let (Some(x), Some(y)) = (int(a), int(b)) {
        let r = match op {
            "+" => x.checked_add(y)?,
            "-" => x.checked_sub(y)?,
            "*" => x.checked_mul(y)?,
            "div" if y != 0 => x / y,
            "rem" if y != 0 => x % y,
            "band" => x & y,
            "bor" => x | y,
            "bxor" => x ^ y,
            "bsl" if (0..120).contains(&y) => x.checked_mul(1i128 << y)?,
            "bsr" if (0..128).contains(&y) => x >> y,
            _ => return None,
        };
        return Some(out.int128(r));
    }
    let fa = heap::float_value(a).or_else(|| int(a).map(|v| v as f64))?;
    let fb = heap::float_value(b).or_else(|| int(b).map(|v| v as f64))?;
    let r = match op {
        "+" => fa + fb,
        "-" => fa - fb,
        "*" => fa * fb,
        "/" if fb != 0.0 => fa / fb,
        _ => return None,
    };
    if !r.is_finite() {
        return None;
    }
    Some(out.float(r))
}

fn bif(f: &str, a: &[Term], out: &mut Heap) -> Option<Term> {
    let b = heap::bool_term;
    Some(match (f, a) {
        ("is_atom", [x]) => b(heap::is_atom(*x)),
        ("is_float", [x]) => b(heap::float_value(*x).is_some()),
        ("is_integer", [x]) => b(heap::is_integer(*x)),
        ("is_number", [x]) => b(heap::is_number(*x)),
        ("is_list", [x]) => b(heap::is_list(*x) || *x == NIL),
        ("is_tuple", [x]) => b(heap::tuple_elems(*x).is_some()),
        ("is_map", [x]) => b(heap::map_parts(*x).is_some()),
        ("is_pid", [x]) => b(heap::is_pid(*x)),
        ("is_port", [x]) => b(heap::is_port(*x)),
        ("is_reference", [x]) => b(heap::is_ref(*x)),
        ("is_function", [x]) => b(heap::is_fun(*x)),
        ("is_binary", [x]) => b(matches!(heap::binary_data(*x), Some((_, bits)) if bits % 8 == 0)),
        ("is_bitstring", [x]) => b(heap::binary_data(*x).is_some()),
        ("is_boolean", [x]) => b(as_bool(*x).is_some()),
        ("is_record", [x, tag, size]) => b(match heap::tuple_elems(*x) {
            Some(e) => {
                !e.is_empty() && heap::eq_exact(e[0], *tag) && int(*size) == Some(e.len() as i128)
            }
            None => false,
        }),
        ("is_map_key", [k, m]) => b(heap::map_get(*m, *k).is_some()),
        ("<", [x, y]) => b(heap::compare(*x, *y) == Ordering::Less),
        (">", [x, y]) => b(heap::compare(*x, *y) == Ordering::Greater),
        ("=<", [x, y]) => b(heap::compare(*x, *y) != Ordering::Greater),
        (">=", [x, y]) => b(heap::compare(*x, *y) != Ordering::Less),
        ("==", [x, y]) => b(heap::compare(*x, *y) == Ordering::Equal),
        ("/=", [x, y]) => b(heap::compare(*x, *y) != Ordering::Equal),
        ("=:=", [x, y]) => b(heap::eq_exact(*x, *y)),
        ("=/=", [x, y]) => b(!heap::eq_exact(*x, *y)),
        ("not", [x]) => b(!as_bool(*x)?),
        ("and", [x, y]) => b(as_bool(*x)? && as_bool(*y)?),
        ("or", [x, y]) => b(as_bool(*x)? || as_bool(*y)?),
        ("xor", [x, y]) => b(as_bool(*x)? ^ as_bool(*y)?),
        ("+", [x]) if heap::is_number(*x) => *x,
        ("-", [x]) => arith("-", heap::small(0), *x, out)?,
        ("bnot", [x]) => out.int128(!int(*x)?),
        ("abs", [x]) => match heap::float_value(*x) {
            Some(fl) => out.float(fl.abs()),
            None => out.int128(int(*x)?.checked_abs()?),
        },
        (
            op @ ("+" | "-" | "*" | "/" | "div" | "rem" | "band" | "bor" | "bxor" | "bsl" | "bsr"),
            [x, y],
        ) => arith(op, *x, *y, out)?,
        ("element", [n, t]) => {
            let e = heap::tuple_elems(*t)?;
            let i = int(*n)?;
            *e.get(usize::try_from(i).ok()?.checked_sub(1)?)?
        }
        ("hd", [l]) if heap::is_list(*l) => heap::cons_parts(*l).0,
        ("tl", [l]) if heap::is_list(*l) => heap::cons_parts(*l).1,
        ("length", [l]) => heap::small(heap::list_to_vec(*l)?.len() as i64),
        ("tuple_size", [t]) => heap::small(heap::tuple_elems(*t)?.len() as i64),
        ("size", [t]) => match heap::tuple_elems(*t) {
            Some(e) => heap::small(e.len() as i64),
            None => heap::small((heap::binary_data(*t)?.1 / 8) as i64),
        },
        ("byte_size", [t]) => heap::small(heap::binary_data(*t)?.1.div_ceil(8) as i64),
        ("bit_size", [t]) => heap::small(heap::binary_data(*t)?.1 as i64),
        ("map_size", [m]) => heap::small(heap::map_parts(*m)?.0.len() as i64),
        ("map_get", [k, m]) => heap::map_get(*m, *k)?,
        ("float", [x]) => out.float(heap::float_value(*x).or_else(|| int(*x).map(|v| v as f64))?),
        ("trunc", [x]) => match heap::float_value(*x) {
            Some(fl) => out.int128(fl.trunc() as i128),
            None => out.int128(int(*x)?),
        },
        ("round", [x]) => match heap::float_value(*x) {
            Some(fl) => out.int128(fl.round() as i128),
            None => out.int128(int(*x)?),
        },
        ("min", [x, y]) => {
            if heap::compare(*x, *y) == Ordering::Greater {
                *y
            } else {
                *x
            }
        }
        ("max", [x, y]) => {
            if heap::compare(*x, *y) == Ordering::Less {
                *y
            } else {
                *x
            }
        }
        ("node", []) => crate::dist::local_node_identity().0,
        ("binary_part", [bin, start, len]) => {
            let s = usize::try_from(int(*start)?).ok()?;
            let l = usize::try_from(int(*len)?).ok()?;
            out.slice_binary(*bin, s, l)?
        }
        _ => return None,
    })
}

/// Helper used by tests and BIF glue: the text of an atom created from `s`.
pub fn atom(s: &str) -> Term {
    heap::atom_term(atom::atom(s))
}
