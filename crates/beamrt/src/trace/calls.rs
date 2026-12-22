//! `erlang:trace_pattern/3` for `global` call tracing of the calls the runtime resolves:
//! `apply`, calls through a variable module or function, fun calls, and BIF calls (resolved
//! or through a direct BIF slot). Calls the compiler bound statically (`call rel32` to a
//! compiled function) and the leaf BIFs inlined in the direct-BIF thunk never reach here.

use crate::ets::ms::{MatchSpec, MatchSpecMode};
use crate::heap::{self, OwnedTerm};
use crate::nif::heap::Heap as NHeap;
use crate::process::Process;
use crate::Eterm;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, RwLock};

/// One `trace_pattern/3` setting. `None` fields are `'_'`.
struct Pattern {
    module: u32,
    function: Option<u32>,
    arity: Option<u32>,
    /// `None` traces every call (`true`).
    spec: Option<Arc<MatchSpec>>,
    /// The match spec as given (`[]` for `true`), for `trace_info/2`.
    source: Arc<Source>,
}

impl Pattern {
    fn covers(&self, module: u32, function: u32, arity: u32) -> bool {
        self.module == module
            && self.function.is_none_or(|f| f == function)
            && self.arity.is_none_or(|a| a == arity)
    }

    /// Whether `self` is within the functions `other` names (a new setting replaces it).
    fn within(&self, other: &Pattern) -> bool {
        self.module == other.module
            && (other.function.is_none() || self.function == other.function)
            && (other.arity.is_none() || self.arity == other.arity)
    }
}

/// A match spec as given, never written after it is built.
pub(crate) struct Source(OwnedTerm);

// SAFETY: the term and its fragment are immutable once built and only read.
unsafe impl Sync for Source {}

impl Source {
    pub(crate) fn term(&self) -> Eterm {
        self.0.term()
    }
}

static PATTERNS: RwLock<Vec<Pattern>> = RwLock::new(Vec::new());
pub(crate) static ACTIVE: AtomicBool = AtomicBool::new(false);

/// Whether any call is traced: the one load the resolver pays when tracing is off.
#[inline]
pub(crate) fn active() -> bool {
    ACTIVE.load(Ordering::Relaxed)
}

fn patterns() -> std::sync::RwLockReadGuard<'static, Vec<Pattern>> {
    PATTERNS.read().unwrap_or_else(|e| e.into_inner())
}

/// Whether calls to `module:function/arity` are traced (such calls must not be cached
/// where the resolver would not see them).
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn is_traced(module: u32, function: u32, arity: u32) -> bool {
    active() && patterns().iter().any(|p| p.covers(module, function, arity))
}

/// Sets the pattern for `{M, F, A}` (`'_'` as `None`). `spec` is `None` for `true`; `enable`
/// is false for `false`. Returns the number of functions it names.
pub(crate) fn set(
    module: u32,
    function: Option<u32>,
    arity: Option<u32>,
    enable: bool,
    spec: Option<MatchSpec>,
    source: Option<Eterm>,
) -> usize {
    let source = match source {
        Some(term) if term.is_list() && !term.is_nil() => OwnedTerm::copy_of(term),
        _ => OwnedTerm::immediate(Eterm::NIL),
    };
    let new = Pattern {
        module,
        function,
        arity,
        spec: spec.map(Arc::new),
        source: Arc::new(Source(source)),
    };
    {
        let mut list = PATTERNS.write().unwrap_or_else(|e| e.into_inner());
        list.retain(|old| !old.within(&new));
        if enable {
            list.push(new);
        }
        ACTIVE.store(!list.is_empty(), Ordering::Release);
    }
    // Resolutions cached before this call skip the resolver.
    crate::exports::invalidate_call_cache();
    count(module, function, arity)
}

/// Removes every pattern; returns how many functions they named.
pub(crate) fn clear_all() -> usize {
    let cleared = {
        let mut list = PATTERNS.write().unwrap_or_else(|e| e.into_inner());
        ACTIVE.store(false, Ordering::Release);
        std::mem::take(&mut *list)
    };
    crate::exports::invalidate_call_cache();
    cleared.iter().map(|p| count(p.module, p.function, p.arity)).sum()
}

pub(crate) fn count(module: u32, function: Option<u32>, arity: Option<u32>) -> usize {
    let (m, matches) = (Eterm::from_atom(module), |f: u32, a: u32| {
        function.is_none_or(|x| x == f) && arity.is_none_or(|x| x == a)
    });
    if let (Some(f), Some(a)) = (function, arity) {
        let f = Eterm::from_atom(f);
        let exported = crate::bif::lookup(m, f, a as usize).is_some()
            || crate::exports::lookup_export(m, f, a).is_some();
        return usize::from(exported);
    }
    crate::program::module_exports(module)
        .into_iter()
        .filter(|&(f, a)| matches(f, a))
        .count()
}

/// The setting for `{M, F, A}`: `Some(None)` for `true`, `Some(Some(spec))` for a match spec.
pub(crate) fn lookup(module: u32, function: u32, arity: u32) -> Option<Option<Arc<MatchSpec>>> {
    patterns()
        .iter()
        .rev()
        .find(|p| p.covers(module, function, arity))
        .map(|p| p.spec.clone())
}

/// The match spec of the setting for `{M, F, A}` as given (`[]` for `true`).
pub(crate) fn lookup_term(module: u32, function: u32, arity: u32) -> Option<Arc<Source>> {
    patterns()
        .iter()
        .rev()
        .find(|p| p.covers(module, function, arity))
        .map(|p| p.source.clone())
}

/// Compiles a trace match spec. Only clauses whose bodies have no action (return
/// events, `message`, trace control) are supported: they would need return frames or
/// actions this runtime does not run, so they are rejected rather than ignored.
pub(crate) fn compile(spec: Eterm) -> Result<Option<MatchSpec>, Unsupported> {
    let mut h = NHeap::new();
    let term = crate::nif_bridge::to_nif(spec, &mut h);
    let Ok(compiled) = MatchSpec::compile_with_mode(term, MatchSpecMode::Trace) else {
        return Ok(None);
    };
    let clauses = spec.list_iter().map(|clause| clause.tuple_elems()[2]);
    for body in clauses {
        for item in body.list_iter() {
            if item.is_tuple() && item.tuple_elems().first().is_some_and(|tag| tag.is_atom()) {
                return Err(Unsupported);
            }
        }
    }
    Ok(Some(compiled))
}

/// A match spec this runtime cannot honor.
pub(crate) struct Unsupported;

/// Called with the arguments of a resolved call when [`active`] is set.
#[cold]
pub(crate) fn on_call(p: &Process, m: Eterm, f: Eterm, args: &[Eterm]) {
    if p.shared().trace.flags() & super::procs::CALL == 0 || !m.is_atom() || !f.is_atom() {
        return;
    }
    let Some(setting) = lookup(m.atom_id(), f.atom_id(), args.len() as u32) else {
        return;
    };
    if let Some(spec) = setting {
        let mut h = NHeap::new();
        let copied: Vec<Eterm> = args.iter().map(|a| heap::copy_term(*a, &mut h)).collect();
        let list = heap::make_list(&mut h, &copied);
        if !spec.run_outcome(list.0, &mut h, p.pid().0).matched {
            return;
        }
    }
    super::procs::call(p, m, f, args);
}

/// What others can see of this module's shared state (`rt_calls`), after a change of it if asked.
#[cfg(all(test, not(target_arch = "wasm32")))]
pub(crate) fn world(change: bool) -> String {
    let mut patterns = PATTERNS.write().unwrap_or_else(|e| e.into_inner());
    if change {
        patterns.push(Pattern { module: 0, function: None, arity: None, spec: None, source: Arc::new(Source(OwnedTerm::immediate(Eterm::NIL))) });
    }
    format!("{:?}", patterns.iter().map(|p| (p.module, p.function, p.arity, p.spec.is_some())).collect::<Vec<_>>())
}
