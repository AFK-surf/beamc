//! Unified iterative match-specification compiler & evaluator for ETS and
//! `erlang:match_spec_test/3` (`ets:select/1,2,3`, `ets:select_reverse/1,2,3`,
//! `ets:select_count/2`, `ets:select_delete/2`, `ets:select_replace/2`,
//! `ets:match/1,2,3`, `ets:match_object/1,2,3`, `ets:match_spec_compile/1`,
//! `ets:match_spec_run_r/3`, `erlang:match_spec_test/3`).
//!
//! All traversals (head variable collection, groundness checks, guard/body
//! validation, pattern matching, and expression evaluation) use explicit work
//! stacks with zero OS-stack recursion and charge the scope as they go.

use crate::bif;
use crate::map::Entries;
use crate::nif::atom;
use crate::scope;
use crate::nif::heap::{self, Heap, OwnedTerm, Term, View, NIL};
use crate::term::{self, Eterm, ExactKey, InlineStack, Refused};
use core::cmp::Ordering;
use std::collections::BTreeSet;

/// After how many steps the scope is asked whether to go on.
const STEPS_ASKED: usize = 1 << 14;

/// Match-specification context (`table` for ETS, `trace` for `match_spec_test/3`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MatchSpecMode {
    Table,
    Trace,
}

#[derive(Debug)]
struct Clause {
    head: OwnedTerm,
    guards: Vec<OwnedTerm>,
    body: Vec<OwnedTerm>,
    /// Compact mapping from original `$N` variable number to dense slot index,
    /// sorted ascending by variable number (`'$$'` order).
    head_vars: Vec<usize>,
}

impl Clause {
    fn var_slot(&self, var: usize) -> Option<usize> {
        self.head_vars.binary_search(&var).ok()
    }
}

/// A validated match specification.
#[derive(Debug)]
pub struct MatchSpec {
    clauses: Vec<Clause>,
    mode: MatchSpecMode,
    /// See [`MatchSpec::weight`].
    weight: usize,
}

/// Result of running a match specification against a single input term.
#[derive(Debug)]
pub struct MatchOutcome {
    pub matched: bool,
    pub result: Term,
    pub flags: Vec<&'static str>,
}

/// Why a match spec was rejected at compile time.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BadMatchSpec(pub String);

fn too_large() -> BadMatchSpec {
    BadMatchSpec("Match specification is too large.".into())
}

impl From<Refused> for BadMatchSpec {
    fn from(_: Refused) -> Self {
        too_large()
    }
}

fn var_index(t: Term) -> Option<usize> {
    let s = heap::atom_text(t)?;
    let n = s.strip_prefix('$')?;
    if n.is_empty() || !n.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    // OTP treats '$0' as variable 0, '$1'..'$100000000' as variables; leading zeroes like '$01' are plain atoms.
    if n.len() > 1 && n.starts_with('0') {
        return None;
    }
    n.parse::<usize>().ok().filter(|&i| i <= 100_000_000)
}

fn is_ground(root: Term) -> Result<bool, Refused> {
    let mut stack = InlineStack::<Term>::with(root);
    while let Some(t) = stack.pop() {
        if var_index(t).is_some() || heap::atom_text(t) == Some("_") {
            return Ok(false);
        }
        match heap::view(t) {
            View::Tuple(elems) => stack.extend(elems.iter().copied())?,
            View::Cons(h, tl) => {
                stack.push(tl)?;
                stack.push(h)?;
            }
            View::Map => stack.extend(Entries::new(Eterm(t)).flat_map(|(k, v)| [k.0, v.0]))?,
            _ => {}
        }
    }
    Ok(true)
}

/// Whether the body expression `expr` (`quoted`: the term itself, inside `const`) gives exactly the
/// term the head pattern `pattern` matched. As in ERTS, never for a pattern with a map, `'_'`, `'$_'`
/// or `'$$'`, quoted or not.
fn builds(expr: Term, pattern: Term, quoted: bool) -> Result<bool, Refused> {
    let mut stack = InlineStack::<(Term, Term, bool)>::with((expr, pattern, quoted));
    while let Some((expr, pattern, quoted)) = stack.pop() {
        if let Some(var) = var_index(pattern) {
            if quoted || var_index(expr) != Some(var) {
                return Ok(false);
            }
            continue;
        }
        let same = match (heap::view(expr), heap::view(pattern)) {
            (View::Cons(h, t), View::Cons(ph, pt)) => {
                stack.push((t, pt, quoted))?;
                stack.push((h, ph, quoted))?;
                true
            }
            (View::Tuple(e), p) if !quoted => match (e, p) {
                (&[f, term], _) if heap::atom_text(f) == Some("const") => {
                    stack.push((term, pattern, true))?;
                    true
                }
                (&[tuple], View::Tuple(p)) => match heap::tuple_elems(tuple) {
                    Some(e) => {
                        stack.extend(e.iter().zip(p).map(|(&e, &p)| (e, p, false)))?;
                        e.len() == p.len()
                    }
                    None => false,
                },
                _ => false,
            },
            (View::Tuple(e), View::Tuple(p)) => {
                stack.extend(e.iter().zip(p).map(|(&e, &p)| (e, p, true)))?;
                e.len() == p.len()
            }
            (View::Map, _) | (_, View::Map) => false,
            _ => {
                !matches!(heap::atom_text(pattern), Some("_" | "$_" | "$$")) && same(expr, pattern)
            }
        };
        if !same {
            return Ok(false);
        }
    }
    Ok(true)
}

fn collect_head_vars(root: Term, acc: &mut Vec<usize>) -> Result<(), BadMatchSpec> {
    let mut stack = InlineStack::<Term>::with(root);
    while let Some(t) = stack.pop() {
        if let Some(i) = var_index(t) {
            scope::push(acc, i)?;
            continue;
        }
        match heap::view(t) {
            View::Tuple(elems) => stack.extend(elems.iter().copied())?,
            View::Cons(h, tl) => {
                stack.push(tl)?;
                stack.push(h)?;
            }
            View::Map => {
                for (k, v) in Entries::new(Eterm(t)) {
                    if !is_ground(k.0)? {
                        return Err(BadMatchSpec(
                            "Map key in match head must be a ground term.".into(),
                        ));
                    }
                    stack.push(v.0)?;
                }
            }
            _ => {}
        }
    }
    Ok(())
}

fn is_valid_guard_bif(f: &str, arity: usize) -> bool {
    matches!(
        (f, arity),
        (
            "is_atom"
                | "is_float"
                | "is_integer"
                | "is_list"
                | "is_number"
                | "is_pid"
                | "is_port"
                | "is_reference"
                | "is_tuple"
                | "is_map"
                | "is_binary"
                | "is_bitstring"
                | "is_boolean"
                | "is_function"
                | "not"
                | "+"
                | "-"
                | "bnot"
                | "abs"
                | "hd"
                | "tl"
                | "length"
                | "tuple_size"
                | "size"
                | "byte_size"
                | "bit_size"
                | "map_size"
                | "float"
                | "trunc"
                | "round"
                | "ceil"
                | "floor"
                | "node",
            1,
        ) | ("self" | "node", 0)
            | (
                "<" | ">"
                    | "=<"
                    | ">="
                    | "=="
                    | "/="
                    | "=:="
                    | "=/="
                    | "and"
                    | "or"
                    | "xor"
                    | "+"
                    | "-"
                    | "*"
                    | "/"
                    | "div"
                    | "rem"
                    | "band"
                    | "bor"
                    | "bxor"
                    | "bsl"
                    | "bsr"
                    | "element"
                    | "map_get"
                    | "is_map_key"
                    | "is_function"
                    | "min"
                    | "max"
                    | "binary_part",
                2,
            )
            | ("is_record" | "is_integer" | "binary_part", 3)
            | ("andalso" | "orelse", 1..)
    )
}

fn is_valid_trace_action(f: &str, arity: usize) -> bool {
    matches!(
        (f, arity),
        (
            "return_trace"
                | "exception_trace"
                | "caller"
                | "caller_line"
                | "current_stacktrace"
                | "process_dump"
                | "get_seq_token"
                | "get_tcw",
            0,
        ) | (
            "message"
                | "silent"
                | "display"
                | "enable_trace"
                | "disable_trace"
                | "set_tcw"
                | "current_stacktrace",
            1,
        ) | ("enable_trace" | "disable_trace" | "set_seq_token" | "trace", 2)
            | ("trace", 3)
    )
}

fn validate_expr(
    root: Term,
    bound: &[usize],
    in_body: bool,
    mode: MatchSpecMode,
) -> Result<(), BadMatchSpec> {
    let mut stack = InlineStack::<Term>::with(root);
    while let Some(e) = stack.pop() {
        if let Some(i) = var_index(e) {
            if bound.binary_search(&i).is_err() {
                return Err(BadMatchSpec(format!("Variable ${i} is unbound.")));
            }
            continue;
        }
        match heap::view(e) {
            View::Tuple(el) => {
                if el.is_empty() {
                    return Err(BadMatchSpec(
                        "Empty tuple is not allowed as a match spec expression.".into(),
                    ));
                }
                if el.len() == 1 {
                    if let Some(inner) = heap::tuple_elems(el[0]) {
                        // {{E1, E2, ...}} constructs a tuple.
                        stack.extend(inner.iter().copied())?;
                        continue;
                    }
                    let Some(f) = heap::atom_text(el[0]) else {
                        return Err(BadMatchSpec(
                            "Tuple of arity 1 must contain a tuple or a 0-arity function name."
                                .into(),
                        ));
                    };
                    if is_valid_guard_bif(f, 0)
                        || (in_body && mode == MatchSpecMode::Trace && is_valid_trace_action(f, 0))
                    {
                        continue;
                    }
                    return Err(BadMatchSpec(format!("Function {f}/0 does_not_exist.")));
                }
                let Some(f) = heap::atom_text(el[0]) else {
                    return Err(BadMatchSpec(
                        "Function name in match spec expression must be an atom.".into(),
                    ));
                };
                if f == "const" && el.len() == 2 {
                    // `{const, Term}` quotes any term literally.
                    continue;
                }
                let arity = el.len() - 1;
                if !is_valid_guard_bif(f, arity)
                    && !(in_body && mode == MatchSpecMode::Trace && is_valid_trace_action(f, arity))
                {
                    return Err(BadMatchSpec(format!(
                        "Function {f}/{arity} does_not_exist."
                    )));
                }
                stack.extend(el[1..].iter().copied())?;
            }
            View::Cons(..) => {
                let mut cur = e;
                while heap::is_list(cur) {
                    let (h, tl) = heap::cons_parts(cur);
                    stack.push(h)?;
                    cur = tl;
                }
                if cur != NIL {
                    stack.push(cur)?;
                }
            }
            View::Map => stack.extend(Entries::new(Eterm(e)).flat_map(|(k, v)| [k.0, v.0]))?,
            _ => {}
        }
    }
    Ok(())
}

impl MatchSpec {
    /// Validates `[{Head, Guards, Body}]` in `table` (ETS) mode.
    pub fn compile(ms: Term) -> Result<MatchSpec, BadMatchSpec> {
        Self::compile_with_mode(ms, MatchSpecMode::Table)
    }

    /// Validates `[{Head, Guards, Body}]` in `table` or `trace` mode.
    pub fn compile_with_mode(ms: Term, mode: MatchSpecMode) -> Result<MatchSpec, BadMatchSpec> {
        // The constants of the program in it are gone through for each clause that has them.
        if !scope::admit(core::iter::once(Eterm(ms))) {
            return Err(too_large());
        }
        let items = heap::list_elems(ms)
            .ok_or_else(|| BadMatchSpec("Match specification is not a proper list.".into()))?;
        let n = items.clone().count();
        if !scope::has_room_for::<(Clause, OwnedTerm)>(n) {
            return Err(too_large());
        }
        let mut clauses = Vec::with_capacity(n);
        for c in items {
            // (What one takes can be little, and that of all of them much.)
            if !scope::has_room_for::<Clause>(1) {
                return Err(too_large());
            }
            let Some([head, guards, body]) = heap::tuple_elems(c) else {
                return Err(BadMatchSpec(
                    "Match program part is not a tuple of arity 3.".into(),
                ));
            };
            let guards = heap::list_elems(*guards)
                .ok_or_else(|| BadMatchSpec("Match guard part is not a proper list.".into()))?;
            let body = heap::list_elems(*body)
                .ok_or_else(|| BadMatchSpec("Match body part is not a proper list.".into()))?;
            // A trace match spec may have no body: a match only selects the event.
            if body.clone().next().is_none() && mode == MatchSpecMode::Table {
                return Err(BadMatchSpec("Match body part cannot be empty.".into()));
            }
            if mode == MatchSpecMode::Trace {
                let is_var_or_wild =
                    var_index(*head).is_some() || heap::atom_text(*head) == Some("_");
                if !is_var_or_wild && heap::list_elems(*head).is_none() {
                    return Err(BadMatchSpec(
                        "Trace match head must be a proper list, '_' or a variable.".into(),
                    ));
                }
            }
            let mut head_vars = Vec::new();
            collect_head_vars(*head, &mut head_vars)?;
            head_vars.sort_unstable();
            head_vars.dedup();
            for g in guards.clone() {
                validate_expr(g, &head_vars, false, mode)?;
            }
            for b in body.clone() {
                validate_expr(b, &head_vars, true, mode)?;
            }
            clauses.push(Clause {
                head: OwnedTerm::new(*head),
                guards: scope::gather(guards.map(OwnedTerm::new))?,
                body: scope::gather(body.map(OwnedTerm::new))?,
                head_vars,
            });
        }
        let words: usize = clauses
            .iter()
            .flat_map(|c| core::iter::once(&c.head).chain(&c.guards).chain(&c.body))
            .map(OwnedTerm::used_words)
            .sum();
        let weight = 1 + (clauses.len() + words) / scope::WIDE;
        Ok(MatchSpec { clauses, mode, weight })
    }

    /// How many times as long as an ordinary specification this one may take to run.
    pub(crate) fn weight(&self) -> usize {
        self.weight
    }

    /// `[{Pattern, [], ['$$']}]` (`ets:match/2,3`).
    pub fn from_match_pattern(pattern: Term) -> Result<MatchSpec, BadMatchSpec> {
        let mut h = Heap::new();
        let body = h.list(&[heap::mk_atom("$$")]);
        let c = h.tuple(&[pattern, NIL, body]);
        let ms = h.list(&[c]);
        Self::compile(ms)
    }

    /// `[{Pattern, [], ['$_']}]` (`ets:match_object/2,3`).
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
        if self.clauses.is_empty() {
            return Some(Vec::new());
        }
        if !scope::has_room_for::<Term>(self.clauses.len()) {
            return None;
        }
        let mut out: Vec<Term> = Vec::with_capacity(self.clauses.len());
        // Going through the keys so far is quicker while they are few.
        const FEW: usize = 8;
        let mut seen = BTreeSet::new();
        for c in &self.clauses {
            let e = heap::tuple_elems(c.head.term())?;
            let k = *e.get(keypos - 1)?;
            if !is_ground(k).ok()? {
                return None;
            }
            // Deduplicate exact keys so multi-clause specs on the same key don't scan twice.
            let new = if self.clauses.len() <= FEW {
                !out.iter().any(|&prev| same(prev, k))
            } else {
                seen.insert(ExactKey(Eterm(k)))
            };
            if new {
                out.push(k);
            }
        }
        Some(out)
    }

    /// Whether every clause gives an object with the key (at `keypos`) of the one it matched, as far as
    /// its form shows (ERTS `db_match_keeps_key`): the body is `'$_'`, or a tuple whose key is
    /// `{element, KeyPos, '$_'}` or builds what the head has there.
    pub fn keeps_key(&self, keypos: usize) -> bool {
        self.clauses.iter().all(|c| {
            let [body] = c.body.as_slice() else {
                return false;
            };
            let at_key = |t: Term| heap::tuple_elems(t).and_then(|e| e.get(keypos - 1).copied());
            if heap::atom_text(body.term()) == Some("$_") {
                return true;
            }
            let Some(head_key) = at_key(c.head.term()) else {
                return false;
            };
            match heap::tuple_elems(body.term()) {
                Some(&[object]) => at_key(object).is_some_and(|key| {
                    matches!(heap::tuple_elems(key), Some(&[f, pos, object])
                        if heap::atom_text(f) == Some("element")
                            && heap::int_value(pos) == Some(keypos as i128)
                            && heap::atom_text(object) == Some("$_"))
                        || builds(key, head_key, false).unwrap_or(false)
                }),
                Some(&[f, object]) if heap::atom_text(f) == Some("const") => {
                    at_key(object).is_some_and(|key| builds(key, head_key, true).unwrap_or(false))
                }
                _ => false,
            }
        })
    }

    /// Runs the spec against `obj`; returns the body result of the first matching clause.
    pub fn run(&self, obj: Term, out: &mut Heap) -> Option<Term> {
        self.run_with_pid(obj, out, 0)
    }

    /// Runs the spec against `obj` with caller `self_pid`.
    pub fn run_with_pid(&self, obj: Term, out: &mut Heap, self_pid: Term) -> Option<Term> {
        let outcome = self.run_outcome(obj, out, self_pid);
        outcome.matched.then_some(outcome.result)
    }

    /// Full execution returning match status, result, and trace flags (`erlang:match_spec_test/3`).
    pub fn run_outcome(&self, obj: Term, out: &mut Heap, self_pid: Term) -> MatchOutcome {
        let mut steps = 0;
        let outcome = self.run_counted(obj, out, self_pid, &mut steps);
        scope::pass_wide(steps);
        outcome
    }

    fn run_counted(&self, obj: Term, out: &mut Heap, self_pid: Term, steps: &mut usize) -> MatchOutcome {
        let mut inline_vars = [None; 8];
        let mut spill_vars = Vec::new();
        for c in &self.clauses {
            let nvars = c.head_vars.len();
            let vars = if nvars <= inline_vars.len() {
                inline_vars[..nvars].fill(None);
                &mut inline_vars[..nvars]
            } else {
                spill_vars.clear();
                spill_vars.resize(nvars, None);
                spill_vars.as_mut_slice()
            };
            let mut ev = Eval {
                clause: c,
                vars,
                obj,
                self_pid,
                mode: self.mode,
                steps: 0,
                ask_at: STEPS_ASKED.saturating_sub(*steps),
                asked: 0,
                unasked: steps,
                flags: Vec::new(),
                trace_message: None,
            };
            if !ev.matches(c.head.term(), obj).unwrap_or(false) {
                continue;
            }
            let mut ok = true;
            for g in &c.guards {
                match ev.eval(g.term(), out, false) {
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
            let mut result = heap::true_term();
            for b in &c.body {
                match ev.eval(b.term(), out, true) {
                    Some(t) => result = t,
                    None => {
                        return MatchOutcome {
                            matched: true,
                            result: heap::mk_atom("EXIT"),
                            flags: core::mem::take(&mut ev.flags),
                        };
                    }
                }
            }
            if self.mode == MatchSpecMode::Trace {
                if let Some(msg) = ev.trace_message {
                    result = msg;
                } else {
                    result = heap::true_term();
                }
            }
            return MatchOutcome {
                matched: true,
                result,
                flags: core::mem::take(&mut ev.flags),
            };
        }
        MatchOutcome {
            matched: false,
            result: heap::false_term(),
            flags: Vec::new(),
        }
    }
}

#[derive(Clone, Copy)]
enum EvalFrame<'a> {
    Eval(Term),
    BuildTuple(usize),
    BuildList(usize),
    BuildMap(usize),
    Call { f: &'a str, arity: usize },
    TraceAction { f: &'a str, arity: usize },
    AndAlso(&'a [Term]),
    OrElse(&'a [Term]),
}

struct Eval<'c> {
    clause: &'c Clause,
    vars: &'c mut [Option<Term>],
    obj: Term,
    self_pid: Term,
    mode: MatchSpecMode,
    steps: usize,
    /// How many there may be until the scope is asked ([`Self::ask`]).
    ask_at: usize,
    /// Steps of this clause the scope knows of.
    asked: usize,
    /// Steps of the clauses before that it does not.
    unasked: &'c mut usize,
    flags: Vec<&'static str>,
    trace_message: Option<Term>,
}

impl Drop for Eval<'_> {
    #[inline]
    fn drop(&mut self) {
        *self.unasked += 1 + self.steps - self.asked;
    }
}

impl Eval<'_> {
    #[inline]
    fn tick(&mut self) -> bool {
        self.steps += 1;
        self.steps <= self.ask_at || self.ask()
    }

    #[cold]
    #[inline(never)]
    fn ask(&mut self) -> bool {
        let steps = core::mem::take(self.unasked) + self.steps - self.asked;
        self.asked = self.steps;
        self.ask_at = self.steps + STEPS_ASKED;
        scope::pass(steps)
    }

    /// Iterative pattern matching using a work stack that spills for wide terms.
    fn matches(&mut self, root_pat: Term, root_t: Term) -> Result<bool, Refused> {
        let mut stack = InlineStack::<(Term, Term)>::with((root_pat, root_t));
        while let Some((pat, t)) = stack.pop() {
            if !self.tick() {
                return Ok(false);
            }
            if heap::atom_text(pat) == Some("_") {
                continue;
            }
            if let Some(i) = var_index(pat) {
                let Some(slot) = self.clause.var_slot(i) else {
                    return Ok(false);
                };
                match self.vars[slot] {
                    Some(b) => {
                        if !same(b, t) {
                            return Ok(false);
                        }
                    }
                    None => self.vars[slot] = Some(t),
                }
                continue;
            }
            match (heap::view(pat), heap::view(t)) {
                (View::Tuple(pe), View::Tuple(te)) => {
                    if pe.len() != te.len() {
                        return Ok(false);
                    }
                    // Push in reverse so matching proceeds left-to-right.
                    for (&p, &x) in pe.iter().zip(te.iter()).rev() {
                        stack.push((p, x))?;
                    }
                }
                (View::Cons(ph, pt), View::Cons(th, tt)) => {
                    stack.push((pt, tt))?;
                    stack.push((ph, th))?;
                }
                (View::Map, View::Map) => {
                    for (k, v) in Entries::new(Eterm(pat)) {
                        match heap::map_get(t, k.0) {
                            Some(x) => stack.push((v.0, x))?,
                            None => return Ok(false),
                        }
                    }
                }
                _ => {
                    if !same(pat, t) {
                        return Ok(false);
                    }
                }
            }
        }
        Ok(true)
    }

    /// What a call in a guard or a body gives. One that failed may have done so because the scope ends.
    fn or_exit(&mut self, result: Option<Term>, in_body: bool) -> Option<Term> {
        result.or_else(|| (in_body && self.ask()).then(|| heap::mk_atom("EXIT")))
    }

    /// Iterative guard/body evaluator using explicit frame and value stacks.
    ///
    /// A call that fails ends a guard (`None`); in a body it gives `'EXIT'` and the rest goes on with that
    /// ([`Self::or_exit`]).
    fn eval(&mut self, root: Term, out: &mut Heap, in_body: bool) -> Option<Term> {
        let mut frames = InlineStack::<EvalFrame>::with(EvalFrame::Eval(root));
        let mut vals: Vec<Term> = Vec::new();
        while let Some(frame) = frames.pop() {
            // Each of them leaves one value at most.
            if !(self.tick() && scope::grow(&mut vals, 1)) {
                return None;
            }
            match frame {
                EvalFrame::Eval(e) => {
                    if let Some(name) = heap::atom_text(e) {
                        let v = match name {
                            "$_" => self.obj,
                            "$$" => {
                                // As in [`made`].
                                self.steps += self.vars.len();
                                self.vars.iter().rev().fold(NIL, |list, v| out.cons(v.unwrap_or(NIL), list))
                            }
                            _ => match var_index(e) {
                                Some(i) => {
                                    let slot = self.clause.var_slot(i)?;
                                    self.vars[slot]?
                                }
                                None => e,
                            },
                        };
                        vals.push(v);
                        continue;
                    }
                    match heap::view(e) {
                        View::Tuple(el) => {
                            if el.is_empty() {
                                return None;
                            }
                            if el.len() == 1 {
                                if let Some(inner) = heap::tuple_elems(el[0]) {
                                    frames.push(EvalFrame::BuildTuple(inner.len())).ok()?;
                                    for &x in inner.iter().rev() {
                                        frames.push(EvalFrame::Eval(x)).ok()?;
                                    }
                                    continue;
                                }
                                let f = heap::atom_text(el[0])?;
                                if in_body
                                    && self.mode == MatchSpecMode::Trace
                                    && is_valid_trace_action(f, 0)
                                {
                                    let r = self.run_trace_action(f, &[], out);
                                    vals.push(self.or_exit(r, in_body)?);
                                } else {
                                    let r = call(f, &[], out, self.self_pid, &mut self.steps);
                                    vals.push(self.or_exit(r, in_body)?);
                                }
                                continue;
                            }
                            let f = heap::atom_text(el[0])?;
                            if f == "const" && el.len() == 2 {
                                vals.push(el[1]);
                                continue;
                            }
                            let args = &el[1..];
                            match f {
                                "andalso" => {
                                    if args.is_empty() {
                                        return None;
                                    }
                                    if args.len() > 1 {
                                        frames.push(EvalFrame::AndAlso(&args[1..])).ok()?;
                                    }
                                    frames.push(EvalFrame::Eval(args[0])).ok()?;
                                }
                                "orelse" => {
                                    if args.is_empty() {
                                        return None;
                                    }
                                    if args.len() > 1 {
                                        frames.push(EvalFrame::OrElse(&args[1..])).ok()?;
                                    }
                                    frames.push(EvalFrame::Eval(args[0])).ok()?;
                                }
                                _ => {
                                    if in_body
                                        && self.mode == MatchSpecMode::Trace
                                        && is_valid_trace_action(f, args.len())
                                    {
                                        frames.push(EvalFrame::TraceAction {
                                            f,
                                            arity: args.len(),
                                        }).ok()?;
                                    } else {
                                        frames.push(EvalFrame::Call {
                                            f,
                                            arity: args.len(),
                                        }).ok()?;
                                    }
                                    for &a in args.iter().rev() {
                                        frames.push(EvalFrame::Eval(a)).ok()?;
                                    }
                                }
                            }
                        }
                        View::Cons(..) => {
                            let mut heads = Vec::new();
                            let mut cur = e;
                            while heap::is_list(cur) {
                                if !self.tick() {
                                    return None;
                                }
                                let (h, tl) = heap::cons_parts(cur);
                                scope::push(&mut heads, h).ok()?;
                                cur = tl;
                            }
                            frames.push(EvalFrame::BuildList(heads.len())).ok()?;
                            frames.push(EvalFrame::Eval(cur)).ok()?;
                            for h in heads.into_iter().rev() {
                                frames.push(EvalFrame::Eval(h)).ok()?;
                            }
                        }
                        View::Map => {
                            frames.push(EvalFrame::BuildMap(crate::map::size(Eterm(e)))).ok()?;
                            for (k, v) in Entries::new(Eterm(e)) {
                                frames.push(EvalFrame::Eval(v.0)).ok()?;
                                frames.push(EvalFrame::Eval(k.0)).ok()?;
                            }
                        }
                        _ => vals.push(e),
                    }
                }
                EvalFrame::BuildTuple(n) => {
                    crate::bif::tuple_room(out, n).ok()?;
                    let start = vals.len().checked_sub(n)?;
                    let t = out.tuple(&vals[start..]);
                    vals.truncate(start);
                    vals.push(t);
                }
                EvalFrame::BuildList(n) => {
                    crate::bif::tuple_room(out, 2 * n).ok()?;
                    let tail = vals.pop()?;
                    let start = vals.len().checked_sub(n)?;
                    let l = out.list_with_tail(&vals[start..], tail);
                    vals.truncate(start);
                    vals.push(l);
                }
                EvalFrame::BuildMap(n) => {
                    // For the pairs as they are here, sorted, without those that are not the last with their key,
                    // and with the hashes, and for the map.
                    if n > scope::WIDE && !scope::has_room_for::<[Term; 12]>(n) {
                        return None;
                    }
                    let start = vals.len().checked_sub(n * 2)?;
                    // The last pair was the first to be evaluated.
                    let pairs: Vec<_> = vals[start..].rchunks(2).map(|pair| (pair[0], pair[1])).collect();
                    vals.truncate(start);
                    vals.push(out.map(&pairs, false)?);
                }
                EvalFrame::Call { f, arity } => {
                    let start = vals.len().checked_sub(arity)?;
                    let r = call(f, &vals[start..], out, self.self_pid, &mut self.steps);
                    let r = self.or_exit(r, in_body)?;
                    vals.truncate(start);
                    vals.push(r);
                }
                EvalFrame::TraceAction { f, arity } => {
                    let start = vals.len().checked_sub(arity)?;
                    let r = self.run_trace_action(f, &vals[start..], out);
                    let r = self.or_exit(r, in_body)?;
                    vals.truncate(start);
                    vals.push(r);
                }
                EvalFrame::AndAlso(args) => {
                    let v = vals.pop()?;
                    if v == heap::false_term() {
                        vals.push(v);
                    } else if v != heap::true_term() {
                        vals.push(self.or_exit(None, in_body)?);
                    } else if let Some((&next, rest)) = args.split_first() {
                        // The value of the last operand is the result, whatever it is.
                        if !rest.is_empty() {
                            frames.push(EvalFrame::AndAlso(rest)).ok()?;
                        }
                        frames.push(EvalFrame::Eval(next)).ok()?;
                    }
                }
                EvalFrame::OrElse(args) => {
                    let v = vals.pop()?;
                    if v == heap::true_term() {
                        vals.push(v);
                    } else if v != heap::false_term() {
                        vals.push(self.or_exit(None, in_body)?);
                    } else if let Some((&next, rest)) = args.split_first() {
                        if !rest.is_empty() {
                            frames.push(EvalFrame::OrElse(rest)).ok()?;
                        }
                        frames.push(EvalFrame::Eval(next)).ok()?;
                    }
                }
            }
        }
        vals.pop()
    }

    fn run_trace_action(&mut self, f: &str, args: &[Term], out: &mut Heap) -> Option<Term> {
        match (f, args) {
            ("return_trace", []) => {
                if !self.flags.contains(&"return_trace") {
                    self.flags.push("return_trace");
                }
                Some(heap::true_term())
            }
            ("exception_trace", []) => {
                if !self.flags.contains(&"exception_trace") {
                    self.flags.push("exception_trace");
                }
                Some(heap::true_term())
            }
            ("message", [msg]) => {
                self.trace_message = Some(*msg);
                Some(heap::true_term())
            }
            ("silent", [flag]) => {
                as_bool(*flag)?;
                Some(heap::true_term())
            }
            ("caller", []) => Some(heap::mk_atom("undefined")),
            ("caller_line", []) => Some(heap::mk_atom("undefined")),
            ("current_stacktrace", []) | ("current_stacktrace", [_]) => Some(NIL),
            ("display", [_]) => Some(heap::true_term()),
            ("process_dump", []) => Some(out.binary(b"")),
            ("enable_trace", [_])
            | ("enable_trace", [_, _])
            | ("disable_trace", [_])
            | ("disable_trace", [_, _])
            | ("trace", [_, _])
            | ("trace", [_, _, _])
            | ("set_seq_token", [_, _]) => Some(heap::true_term()),
            ("get_seq_token", []) => Some(NIL),
            ("get_tcw", []) => Some(heap::small(0)),
            ("set_tcw", [v]) => {
                int(*v)?;
                Some(heap::small(0))
            }
            _ => None,
        }
    }
}

/// (In a body they can have the same large terms over and over, so these comparisons count.)
fn same(a: Term, b: Term) -> bool {
    term::equal_again(Eterm(a), Eterm(b), true)
}

fn order(a: Term, b: Term) -> Ordering {
    term::cmp_again(Eterm(a), Eterm(b))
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

/// What the builtin of the same name gives.
fn arith(op: &str, a: Eterm, b: Eterm, out: &mut Heap) -> bif::BifResult {
    match op {
        "+" => bif::add(out, a, b),
        "-" => bif::sub(out, a, b),
        "*" => bif::mul(out, a, b),
        "/" => bif::fdiv(out, a, b),
        "div" => bif::int_div(out, a, b),
        "rem" => bif::rem(out, a, b),
        "band" => bif::bitop(out, a, b, b'&'),
        "bor" => bif::bitop(out, a, b, b'|'),
        "bxor" => bif::bitop(out, a, b, b'^'),
        "bsl" => bif::bsl(out, a, b),
        "bsr" => bif::bsr(out, a, b),
        _ => Err(bif::Exc::badarg()),
    }
}

/// The number that a builtin made, which is as many steps as it has words: it stays until the run ends, and
/// nothing else that a call makes is large.
fn made(number: bif::BifResult, steps: &mut usize) -> Option<Term> {
    let number = number.ok()?;
    if number.is_bignum() {
        *steps += number.arity();
    }
    Some(number.0)
}

/// The length of a proper list. It is gone through for every object, so the scope is asked on the way.
fn length(list: Term) -> Option<i64> {
    let (mut n, mut rest) = (0, Eterm(list));
    while rest.is_cons() {
        n += 1;
        rest = rest.tail();
        if n % scope::WIDE == 0 && !scope::pass(scope::WIDE) {
            return None;
        }
    }
    rest.is_nil().then_some(n as i64)
}

fn call(f: &str, a: &[Term], out: &mut Heap, self_pid: Term, steps: &mut usize) -> Option<Term> {
    let b = heap::bool_term;
    Some(match (f, a) {
        ("is_atom", [x]) => b(heap::is_atom(*x)),
        ("is_float", [x]) => b(heap::float_value(*x).is_some()),
        ("is_integer", [x]) => b(heap::is_integer(*x)),
        ("is_integer", [x, low, high]) => b(crate::bif_apps::is_integer_within(Eterm(*x), Eterm(*low), Eterm(*high))?),
        ("is_number", [x]) => b(heap::is_number(*x)),
        ("is_list", [x]) => b(heap::is_list(*x) || *x == NIL),
        ("is_tuple", [x]) => b(heap::tuple_elems(*x).is_some()),
        ("is_map", [x]) => b(Eterm(*x).is_map()),
        ("is_pid", [x]) => b(heap::is_pid(*x)),
        ("is_port", [x]) => b(heap::is_port(*x)),
        ("is_reference", [x]) => b(heap::is_ref(*x)),
        ("is_function", [x]) => b(heap::is_fun(*x)),
        ("is_function", [x, ar]) => {
            let n = int(*ar).filter(|&v| v >= 0)?;
            let matched = match heap::view(*x) {
                View::Export { arity, .. } => i128::from(arity) == n,
                View::Fun { words } if !words.is_empty() => {
                    let fe = words[0] as *const crate::term::FunEntry;
                    // SAFETY: `FunEntry` is a static descriptor in the program image.
                    i128::from(unsafe { (*fe).arity }) == n
                }
                _ => false,
            };
            b(matched)
        }
        ("is_binary", [x]) => b(matches!(heap::binary_data(*x), Some((_, bits)) if bits % 8 == 0)),
        ("is_bitstring", [x]) => b(heap::binary_data(*x).is_some()),
        ("is_boolean", [x]) => b(as_bool(*x).is_some()),
        ("is_record", [x, tag, size]) => {
            b(crate::bif::is_record3(Eterm(*x), Eterm(*tag), Eterm(*size))?)
        }
        ("is_map_key", [k, m]) => {
            if !Eterm(*m).is_map() {
                return None;
            }
            b(heap::map_get(*m, *k).is_some())
        }
        ("<", [x, y]) => b(order(*x, *y) == Ordering::Less),
        (">", [x, y]) => b(order(*x, *y) == Ordering::Greater),
        ("=<", [x, y]) => b(order(*x, *y) != Ordering::Greater),
        (">=", [x, y]) => b(order(*x, *y) != Ordering::Less),
        ("==", [x, y]) => b(order(*x, *y) == Ordering::Equal),
        ("/=", [x, y]) => b(order(*x, *y) != Ordering::Equal),
        ("=:=", [x, y]) => b(same(*x, *y)),
        ("=/=", [x, y]) => b(!same(*x, *y)),
        ("not", [x]) => b(!as_bool(*x)?),
        ("and", [x, y]) => b(as_bool(*x)? && as_bool(*y)?),
        ("or", [x, y]) => b(as_bool(*x)? || as_bool(*y)?),
        ("xor", [x, y]) => b(as_bool(*x)? ^ as_bool(*y)?),
        ("+", [x]) if heap::is_number(*x) => *x,
        ("-", [x]) => made(bif::neg(out, Eterm(*x)), steps)?,
        ("bnot", [x]) => made(bif::bnot(out, Eterm(*x)), steps)?,
        ("abs", [x]) => made(bif::abs(out, Eterm(*x)), steps)?,
        (
            op @ ("+" | "-" | "*" | "/" | "div" | "rem" | "band" | "bor" | "bxor" | "bsl" | "bsr"),
            [x, y],
        ) => made(arith(op, Eterm(*x), Eterm(*y), out), steps)?,
        ("element", [n, t]) => {
            let e = heap::tuple_elems(*t)?;
            let i = int(*n)?;
            *e.get(usize::try_from(i).ok()?.checked_sub(1)?)?
        }
        ("hd", [l]) if heap::is_list(*l) => heap::cons_parts(*l).0,
        ("tl", [l]) if heap::is_list(*l) => heap::cons_parts(*l).1,
        ("length", [l]) => heap::small(length(*l)?),
        ("tuple_size", [t]) => heap::small(heap::tuple_elems(*t)?.len() as i64),
        ("size", [t]) => match heap::tuple_elems(*t) {
            Some(e) => heap::small(e.len() as i64),
            None => heap::small((heap::binary_data(*t)?.1 / 8) as i64),
        },
        ("byte_size", [t]) => heap::small(heap::binary_data(*t)?.1.div_ceil(8) as i64),
        ("bit_size", [t]) => heap::small(heap::binary_data(*t)?.1 as i64),
        ("map_size", [m]) if Eterm(*m).is_map() => heap::small(crate::map::size(Eterm(*m)) as i64),
        ("map_get", [k, m]) => heap::map_get(*m, *k)?,
        ("float", [x]) => bif::float(out, Eterm(*x)).ok()?.0,
        ("trunc", [x]) => bif::rounding(out, Eterm(*x), f64::trunc).ok()?.0,
        ("round", [x]) => bif::rounding(out, Eterm(*x), f64::round).ok()?.0,
        ("ceil", [x]) => bif::rounding(out, Eterm(*x), f64::ceil).ok()?.0,
        ("floor", [x]) => bif::rounding(out, Eterm(*x), f64::floor).ok()?.0,
        ("min", [x, y]) => {
            if order(*x, *y) == Ordering::Greater {
                *y
            } else {
                *x
            }
        }
        ("max", [x, y]) => {
            if order(*x, *y) == Ordering::Less {
                *y
            } else {
                *x
            }
        }
        ("self", []) => {
            if self_pid == 0 {
                return None;
            }
            self_pid
        }
        ("node", []) => crate::dist::local_node_identity().0,
        ("node", [x]) => match heap::view(*x) {
            View::LocalPid(_) | View::LocalPort(_) | View::LocalRef | View::Resource(_) => {
                crate::dist::local_node_identity().0
            }
            View::ExtPid { node, .. } | View::ExtPort { node, .. } | View::ExtRef { node, .. } => {
                node
            }
            _ => return None,
        },
        ("binary_part", [bin, pos_len]) => {
            let [pos, len] = heap::tuple_elems(*pos_len)? else {
                return None;
            };
            binary_part_slice(*bin, *pos, *len, out)?
        }
        ("binary_part", [bin, start, len]) => binary_part_slice(*bin, *start, *len, out)?,
        _ => return None,
    })
}

fn binary_part_slice(bin: Term, pos: Term, len: Term, out: &mut Heap) -> Option<Term> {
    let (_, bits) = heap::binary_data(bin)?;
    if !bits.is_multiple_of(8) {
        return None;
    }
    let size = (bits / 8) as i128;
    let p = int(pos)?;
    let l = int(len)?;
    let (s, e) = if l >= 0 {
        (p, p.checked_add(l)?)
    } else {
        (p.checked_add(l)?, p)
    };
    if s < 0 || e < s || e > size {
        return None;
    }
    out.slice_binary(bin, usize::try_from(s).ok()?, usize::try_from(e - s).ok()?)
}

/// Helper used by tests and BIF glue: the text of an atom created from `s`.
pub fn atom(s: &str) -> Term {
    heap::atom_term(atom::atom(s))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A key of a map is itself any term, with more maps in it than are looked at in one go.
    #[test]
    fn the_keys_of_a_map_are_looked_at_with_all_that_is_in_them() {
        let mut h = Heap::new();
        let map = |h: &mut Heap, first: Term, value: Term| {
            let pairs: Vec<_> = (1..40).map(|key| (heap::small(key), value)).chain([(first, value)]).collect();
            h.map(&pairs, true).expect("a map")
        };
        let inner: Vec<_> = (0..500).map(|_| map(&mut h, heap::small(0), heap::small(7))).collect();
        let key = h.list(&inner);
        let pattern = map(&mut h, key, atom("$1"));
        let mut vars = Vec::new();
        collect_head_vars(pattern, &mut vars).expect("its keys are ground");
        assert_eq!(vars, [1; 40]);
        assert!(!is_ground(pattern).unwrap());
        let unbound = map(&mut h, pattern, heap::small(7));
        assert!(collect_head_vars(unbound, &mut vars).is_err());
    }

    #[test]
    fn a_match_can_take_more_than_a_million_steps() {
        let mut h = Heap::new();
        let part = h.tuple(&[atom("_"); 1000]);
        let row = h.tuple(&[part; 1000]);
        let spec = MatchSpec::from_object_pattern(row).unwrap();
        assert_eq!(spec.run(row, &mut h), Some(row));
    }

    #[test]
    fn iterative_match_spec_handles_deep_nesting_without_stack_overflow() {
        // 1. Direct iterative engine test at 10,000-deep nesting (bypasses `nif::heap::copy_term`,
        //    which is being de-recursed separately by SSOT-P0, proving `ets/ms.rs` itself uses
        //    zero OS-stack recursion across collect/validate/match/eval).
        let mut h = Heap::new();
        let deep = 10_000usize;
        let mut deep_pat = atom("$1");
        let mut deep_val = heap::small(42);
        for _ in 0..deep {
            deep_pat = h.tuple(&[deep_pat]);
            deep_val = h.tuple(&[deep_val]);
        }
        assert!(!is_ground(deep_pat).unwrap());
        assert!(is_ground(deep_val).unwrap());
        let mut vars = Vec::new();
        collect_head_vars(deep_pat, &mut vars).expect("collect deep head vars");
        assert_eq!(vars, vec![1]);

        let mut deep_expr = heap::small(0);
        for _ in 0..5_000 {
            deep_expr = h.tuple(&[atom("+"), heap::small(1), deep_expr]);
        }
        let bound = [1usize];
        validate_expr(deep_expr, &bound, true, MatchSpecMode::Table).expect("validate deep expr");

        let dummy_clause = Clause {
            head: OwnedTerm::new(atom("_")),
            guards: Vec::new(),
            body: Vec::new(),
            head_vars: vec![1],
        };
        let mut ev = Eval {
            clause: &dummy_clause,
            vars: &mut [None],
            obj: deep_val,
            self_pid: 0,
            mode: MatchSpecMode::Table,
            steps: 0,
            ask_at: STEPS_ASKED,
            asked: 0,
            unasked: &mut 0,
            flags: Vec::new(),
            trace_message: None,
        };
        assert!(ev.matches(deep_pat, deep_val).unwrap());
        assert_eq!(ev.vars[0], Some(heap::small(42)));
        let mut out_deep = Heap::new();
        assert_eq!(ev.eval(deep_expr, &mut out_deep, true), Some(heap::small(5_000)));

        // 2. Full `MatchSpec::compile` + `run` well beyond the old 256 depth limit.
        let mut pat = atom("$1");
        let mut val = heap::small(42);
        for _ in 0..1_000 {
            pat = h.tuple(&[pat]);
            val = h.tuple(&[val]);
        }
        let body = h.list(&[atom("$1")]);
        let clause = h.tuple(&[pat, NIL, body]);
        let ms = h.list(&[clause]);
        let compiled = MatchSpec::compile(ms).expect("deep match spec compiles");
        let mut out = Heap::new();
        assert_eq!(compiled.run(val, &mut out), Some(heap::small(42)));

        let mut expr = heap::small(0);
        for _ in 0..1_000 {
            expr = h.tuple(&[atom("+"), heap::small(1), expr]);
        }
        let body2 = h.list(&[expr]);
        let clause2 = h.tuple(&[atom("_"), NIL, body2]);
        let ms2 = h.list(&[clause2]);
        let compiled2 = MatchSpec::compile(ms2).expect("deep expr compiles");
        assert_eq!(compiled2.run(heap::small(0), &mut out), Some(heap::small(1_000)));
    }

    #[test]
    fn clause_bindings_reset_and_wide_heads_keep_guard_order() {
        let mut h = Heap::new();
        let first = h.tuple(&[atom("$1"), atom("blocked")]);
        let second = h.tuple(&[atom("_"), atom("$1")]);
        let body = h.list(&[atom("$1")]);
        let first_clause = h.tuple(&[first, NIL, body]);
        let second_clause = h.tuple(&[second, NIL, body]);
        let spec = MatchSpec::compile(h.list(&[first_clause, second_clause])).unwrap();
        let input = h.tuple(&[heap::small(7), heap::small(9)]);
        let mut out = Heap::new();
        assert_eq!(spec.run(input, &mut out), Some(heap::small(9)));

        let variables: Vec<_> = (1..=20).map(|i| atom(&format!("${i}"))).collect();
        let head = h.tuple(&variables);
        let fail = h.tuple(&[atom("div"), heap::small(1), heap::small(0)]);
        let either = h.tuple(&[atom("orelse"), heap::true_term(), fail]);
        let both = h.tuple(&[atom("andalso"), heap::true_term(), either]);
        let guards = h.list(&[both]);
        let body = h.list(&[atom("$20")]);
        let clause = h.tuple(&[head, guards, body]);
        let spec = MatchSpec::compile(h.list(&[clause])).unwrap();
        let values: Vec<_> = (1..=20).map(heap::small).collect();
        assert_eq!(spec.run(h.tuple(&values), &mut out), Some(heap::small(20)));
    }

    #[test]
    fn numbers_of_any_size_are_those_of_the_builtins() {
        let mut h = Heap::new();
        let (one, big) = (heap::small(1), Eterm(h.int128(i128::MAX)));
        let mut run = |name: &str, args: &[Term]| {
            let expr: Vec<Term> = core::iter::once(atom(name)).chain(args.iter().copied()).collect();
            let expr = h.tuple(&expr);
            let body = h.list(&[expr]);
            let clause = h.tuple(&[atom("_"), NIL, body]);
            let spec = MatchSpec::compile(h.list(&[clause])).unwrap();
            Eterm(spec.run(one, &mut h).unwrap()).to_string()
        };
        assert_eq!(run("bsl", &[one, heap::small(200)]), "1606938044258990275541962092341162602522202993782792835301376");
        assert_eq!(run("+", &[big.0, one]), "170141183460469231731687303715884105728");
        assert_eq!(run("*", &[big.0, big.0]), "28948022309329048855892746252171976962977213799489202546401021394546514198529");
        assert_eq!(run("div", &[one, heap::small(0)]), "'EXIT'");
        let mut floats = Heap::new();
        let large = floats.float(1.0e40);
        for name in ["trunc", "round", "ceil", "floor"] {
            assert_eq!(run(name, &[large]), "10000000000000000303786028427003666890752", "{name}");
        }
        assert_eq!(run("is_integer", &[big.0, one, big.0]), "true");
    }

    #[test]
    fn compile_rejects_unbound_vars_and_unknown_bifs() {
        let mut h = Heap::new();
        let head = h.tuple(&[atom("$1")]);
        let bad_body = h.list(&[atom("$2")]);
        let c1 = h.tuple(&[head, NIL, bad_body]);
        let ms_unbound = h.list(&[c1]);
        assert!(MatchSpec::compile(ms_unbound)
            .unwrap_err()
            .0
            .contains("unbound"));

        let bad_call = h.tuple(&[atom("bogus_bif"), atom("$1")]);
        let bad_guard = h.list(&[bad_call]);
        let ok_body = h.list(&[atom("$1")]);
        let c2 = h.tuple(&[head, bad_guard, ok_body]);
        let ms_bad_bif = h.list(&[c2]);
        assert!(MatchSpec::compile(ms_bad_bif)
            .unwrap_err()
            .0
            .contains("does_not_exist"));
    }

    #[test]
    fn trace_mode_flags_and_message_override() {
        let mut h = Heap::new();
        let head = h.list(&[atom("$1"), atom("$2")]);
        let msg = h.tuple(&[atom("message"), atom("$1")]);
        let ret = h.tuple(&[atom("return_trace")]);
        let body = h.list(&[msg, ret]);
        let c = h.tuple(&[head, NIL, body]);
        let ms = h.list(&[c]);
        let spec = MatchSpec::compile_with_mode(ms, MatchSpecMode::Trace).unwrap();
        let input = h.list(&[heap::small(7), heap::small(8)]);
        let mut out = Heap::new();
        let outcome = spec.run_outcome(input, &mut out, 0);
        assert!(outcome.matched);
        assert_eq!(outcome.result, heap::small(7));
        assert_eq!(outcome.flags, vec!["return_trace"]);
    }
}
