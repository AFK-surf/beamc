//! The code that only scopes other than the root's need. [`Scope::limited`] alone names it, and the
//! code of every program finds it in the scope or in the [`Directory`](super::Directory): so a
//! program that cannot start a scope does without.

use super::{border, meter, ScopeRef};
use crate::bif::Exc;
use crate::binary::BadArg;
use crate::heap::{LiteralSnapshot, TermAlloc};
use crate::process::Process;
use crate::scheduler::BadDest;
use crate::term::Eterm;
use std::cmp;

pub(crate) struct Confined {
    // How builtins go through terms, within the scope's memory ([`meter`]).
    pub(super) pass: fn(usize) -> bool,
    pub(super) admit: fn(&mut dyn Iterator<Item = Eterm>) -> bool,
    /// For equality alone if the last argument says so.
    pub(crate) compare: fn(Eterm, Eterm, bool, bool) -> cmp::Ordering,
    pub(crate) hash: fn(Eterm, &'static [u64], u64, u64) -> u64,
    pub(crate) size: fn(Eterm, &'static [u64], usize, &LiteralSnapshot) -> usize,
    pub(crate) stub: fn(Eterm, &mut dyn TermAlloc) -> Eterm,
    pub(crate) flatten: fn(Eterm, &mut Vec<u8>) -> Result<(), BadArg>,
    pub(crate) chardata: fn(Eterm, &mut Vec<u8>) -> Result<(), Exc>,
    pub(crate) stepped_pattern: crate::re::BuildStepped,
    pub(crate) system_info: fn(Eterm) -> Result<(), Exc>,

    // The scope itself.
    pub(super) next_segment: fn(ScopeRef) -> u64,
    /// Takes back what a [`Handle`](super::Handle) held.
    ///
    /// # Safety
    /// It held it.
    pub(super) release: unsafe fn(ScopeRef),

    // What goes on between scopes ([`border`]).
    pub(super) send: Send,
    pub(super) watch: fn(Eterm, u64, u64, bool) -> bool,
    pub(super) unwatch: fn(Eterm, u64, u64),
    pub(super) down: fn(Eterm, u64, Eterm, bool),
}

type Send = fn(Option<&mut Process>, u64, Option<u64>, bool, Eterm) -> Result<(), BadDest>;

pub(super) static CONFINED: Confined = Confined {
    pass: meter::pass_metered,
    admit: meter::admit_metered,
    compare: crate::term::compare_metered,
    hash: crate::term::hash_metered,
    size: crate::heap::size_metered,
    stub: crate::heap::stub_of,
    flatten: crate::binary::flatten_metered,
    chardata: crate::bif_ext::chardata_metered,
    stepped_pattern: crate::re::STEPPED,
    system_info: crate::bif::may_ask_system_info,
    next_segment: super::next_segment,
    release: super::release,
    send: border::send_across,
    watch: border::watch_across,
    unwatch: border::unwatch_across,
    down: border::down_across,
};
