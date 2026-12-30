//! A compiled pattern and the searches with it: how a search is made depends on the pattern alone,
//! and it stops wherever it is asked to.

use super::pcre::{self, Error, Parser};
use super::program::{Making, Program, Text};
use super::{backtrack, dfa};
use std::sync::{Arc, Mutex};

/// Where each group begins and ends, the whole match first.
pub(super) type Groups = Vec<(usize, usize)>;

/// Empties `groups`, with room for `count`: there is none before the first match.
#[inline]
pub(super) fn clear(groups: &mut Groups, count: usize) {
    if groups.capacity() == 0 {
        *groups = Groups::with_capacity(count);
    }
    groups.clear();
}

/// Of a group that is not set.
pub(super) const UNSET: (usize, usize) = (usize::MAX, usize::MAX);

/// The search gave up.
#[derive(Debug, PartialEq, Eq)]
pub(super) struct Limit;

/// What matches a search is for.
#[derive(Debug, Clone, Copy, Default)]
pub(super) struct Rules {
    /// Those that begin where it does.
    pub anchored: bool,
    /// Those that are not empty, if they begin there; or wherever they do.
    pub nonempty: bool,
    pub never_empty: bool,
}

/// What is asked for.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Want {
    /// Whether there is a match,
    Whether,
    /// ... and where,
    Whole,
    /// ... with its groups.
    Groups,
}

/// A pattern that is being compiled.
pub(super) enum Compiling {
    Parse(Box<Parser>),
    Make(Box<Making>, Pattern),
}

/// What a pattern says of itself besides its program.
#[derive(Default)]
pub(super) struct Pattern {
    /// Highest group number.
    pub groups: usize,
    pub names: Arc<pcre::Names>,
    pub opts: pcre::Options,
    pub src: Vec<u8>,
}

impl Compiling {
    pub(super) fn new(src: Vec<u8>, opts: pcre::Options) -> Result<Self, Error> {
        Parser::new(src, opts).map(|own| Self::Parse(Box::new(own)))
    }

    /// Goes on for `steps`, which it counts down; `None` when they are not enough.
    pub(super) fn go_on(&mut self, steps: &mut usize) -> Option<Result<(Engine, Pattern), Error>> {
        loop {
            match self {
                Self::Parse(parser) => match parser.go_on(steps)? {
                    Err(e) => return Some(Err(e)),
                    Ok(mut parsed) => {
                        let (names, src) = (Arc::clone(&parsed.names), core::mem::take(&mut parsed.src));
                        let pattern = Pattern { groups: parsed.groups, names, opts: parsed.opts, src };
                        *self = Self::Make(Box::new(Making::new(parsed)), pattern);
                    }
                },
                Self::Make(making, pattern) => {
                    let made = making.go_on(steps)?;
                    return Some(made.map(|program| (Engine { program, idle: Mutex::default() }, core::mem::take(pattern))));
                }
            }
        }
    }
}

/// What searches have made and keep for the next ones.
enum Idle {
    States(Box<dfa::Cache>),
    Trail(Box<backtrack::Store>),
}

impl Idle {
    fn size(&self) -> usize {
        match self {
            Self::States(own) => size_of_val(&**own) + own.size(),
            Self::Trail(own) => size_of_val(&**own) + own.size(),
        }
    }
}

pub(super) struct Engine {
    program: Program,
    idle: Mutex<Pool>,
}

#[derive(Default)]
struct Pool {
    /// Each with its size.
    all: Vec<(Idle, usize)>,
    /// The most bytes there were in it, which is what it weighs in the cache of patterns.
    most: usize,
}

/// Bytes a search may leave behind: more than that few need again.
const KEPT: usize = 1 << 21;

impl Engine {
    fn idle(&self) -> std::sync::MutexGuard<'_, Pool> {
        self.idle.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// Whether there are groups to look for.
    fn want(&self, want: Want) -> Want {
        if want == Want::Groups && self.program.groups == 1 { Want::Whole } else { want }
    }

    /// A search from `origin` on.
    pub(super) fn search(&self, text: Text, origin: usize, mut rules: Rules, want: Want) -> Search {
        let program = &self.program;
        if !text.is_boundary(origin) || program.at_start && origin > 0 {
            return Search { walker: Walker::Nothing, checked: true, origin };
        }
        rules.anchored |= program.at_start;
        let idle = self.idle().all.pop().map(|own| own.0);
        let walker = match (&program.regular, idle) {
            (Some(regular), idle) => {
                let cache = match idle {
                    Some(Idle::States(own)) => own,
                    _ => Box::new(dfa::Cache::new(program, regular)),
                };
                Walker::States(dfa::Search::new(cache, program, regular, text, origin, rules, self.want(want)))
            }
            (None, idle) => {
                let store = match idle {
                    Some(Idle::Trail(own)) => own,
                    _ => Box::default(),
                };
                Walker::Trail(backtrack::Search::new(store, program, origin, rules))
            }
        };
        Search { walker, checked: false, origin }
    }

    /// Goes on with `search` for `steps`, which it counts down; `None` when they are not enough.
    /// Whether there is a match, whose groups are in `groups` then, or the first only. `within` is
    /// from one search of a text to the next: after where what every match has in it was found last.
    pub(super) fn go_on(&self, search: &mut Search, text: Text, within: &mut usize, groups: &mut Groups, steps: &mut usize) -> Option<Result<bool, Limit>> {
        let program = &self.program;
        if !search.checked {
            if *within <= search.origin {
                // It is `usize::MAX` where there is no such thing.
                match program.lead.next_within(text.bytes, search.origin, steps) {
                    Ok(Some(at)) => *within = at.saturating_add(1),
                    Ok(None) => return Some(Ok(false)),
                    Err(at) => {
                        search.origin = at;
                        return None;
                    }
                }
            }
            search.checked = true;
        }
        match (&mut search.walker, &program.regular) {
            (Walker::States(own), Some(regular)) => own.go_on(program, regular, text, within, groups, steps).map(Ok),
            (Walker::Trail(own), _) => own.go_on(program, text, groups, steps),
            _ => Some(Ok(false)),
        }
    }

    /// It takes no going back: whether there is a match somewhere depends on nothing but what is there.
    pub(super) fn is_regular(&self) -> bool {
        self.program.regular.is_some()
    }

    /// How many groups it tells of a match.
    pub(super) fn told(&self, want: Want) -> usize {
        if want == Want::Groups || !self.is_regular() { self.program.groups } else { 1 }
    }

    /// Bytes the program takes besides itself.
    pub(super) fn size(&self) -> usize {
        self.program.size()
    }

    /// Takes back what the search made. How many bytes more than ever before are kept then.
    pub(super) fn done(&self, search: Search) -> usize {
        let idle = match search.walker {
            Walker::States(own) => Idle::States(own.into_cache()),
            Walker::Trail(own) => Idle::Trail(own.into_store()),
            Walker::Nothing => return 0,
        };
        let size = idle.size();
        let mut pool = self.idle();
        if pool.all.len() == 4 || size > KEPT {
            return 0;
        }
        pool.all.push((idle, size));
        let now = pool.all.iter().map(|own| own.1).sum::<usize>();
        let more = now.saturating_sub(pool.most);
        pool.most += more;
        more
    }
}

pub(super) struct Search {
    walker: Walker,
    /// What every match has in it is there; or is looked for from `origin` on.
    checked: bool,
    origin: usize,
}

impl Search {
    /// Where the match was come upon, which it can begin after; `None` where it begins there.
    pub(super) fn began(&self) -> Option<usize> {
        match &self.walker {
            Walker::Trail(own) => Some(own.from),
            _ => None,
        }
    }
}

enum Walker {
    States(dfa::Search),
    Trail(backtrack::Search),
    /// There is nothing to be found.
    Nothing,
}

#[cfg(test)]
impl Engine {
    /// The same without what lets it do without backtracking.
    pub(super) fn backtracking(mut self) -> Self {
        self.program.regular = None;
        self.idle = Mutex::default();
        self
    }
}
