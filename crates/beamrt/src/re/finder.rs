//! Looks for the matches that are asked for, one after the other.

use super::input::{is_spent, Long, Rows};
use super::patterns::Compiled;
use super::pcre::{Named, Names};
use super::program::Text;
use super::search::{Groups, Limit, Rules, Search, Want, UNSET};
use super::{charge_steps, steps_left};
use crate::process::Process;
use crate::scope;
use std::collections::BTreeSet;
use std::sync::Arc;

/// The groups that are told.
pub(super) enum Chosen {
    /// These, but for those after the last that is set, as OTP does with `all` and `all_but_first`.
    From(usize),
    /// Of all groups with a name the first one that is set, as PCRE does; what there is not is never set.
    List(Long<Option<Named>>),
    None,
}

/// Which matches are looked for.
#[derive(Clone, Copy)]
pub(super) struct Asked {
    pub offset: usize,
    pub notempty: bool,
    pub notempty_atstart: bool,
    pub want: Want,
    /// So many at most.
    pub most: usize,
    /// They split the subject: of those that are empty only what leaves something between them, or a group.
    pub splits: bool,
}

/// Where a group is in a match, if it is set; `looked` counts the groups that were looked at for it.
pub(super) fn span_of(names: &Names, own: Named, row: &[(usize, usize)], looked: &mut usize) -> (usize, usize) {
    let mut span = |group: u32| {
        *looked += 1;
        row.get(group as usize).copied().unwrap_or(UNSET)
    };
    match own {
        Named::Group(group) => span(group),
        Named::Groups(name) => names.groups[name as usize].iter().map(|&group| span(group)).find(|&own| own != UNSET).unwrap_or(UNSET),
    }
}

/// Whether the same is told of two matches; `looked` as with [`span_of`].
pub(super) fn same_told(names: &Names, told: &BTreeSet<Named>, a: &[(usize, usize)], b: &[(usize, usize)], looked: &mut usize) -> bool {
    told.iter().all(|&own| span_of(names, own, a, looked) == span_of(names, own, b, looked))
}

/// Looks for one match after the other, as `re:run/3` does with `global`. After an empty match it looks for one
/// that is not empty at the place it searched from last; whether or not there is one, it goes on from the
/// empty one, which is not found once more, or after it if it searched from there.
pub(super) struct Finder {
    pub compiled: Arc<Compiled>,
    pub asked: Asked,
    /// What is told of a match besides where it is, if not of all groups: an empty match of which the same
    /// is told as of the one before is not another.
    told: Option<BTreeSet<Named>>,
    pos: usize,
    /// Where the match before is, if that was empty: the next is another at `pos`, if there is one.
    retry: Option<usize>,
    /// The groups of that match, unless it can be told without that it is not found again.
    empty: Groups,
    search: Option<Search>,
    /// See [`super::search::Engine::go_on`].
    within: usize,
    /// The match that was found last, where the search came upon it, and whether it is still to be seen
    /// that it is on the first line. There is no newline from `pos` to `line`.
    groups: Groups,
    began: usize,
    waiting: bool,
    line: usize,
    /// The groups of all of them.
    found: Rows<(usize, usize)>,
    pub count: usize,
    pub done: bool,
    pub gave_up: bool,
}

impl Finder {
    pub(super) fn new(compiled: Arc<Compiled>, mut asked: Asked, told: Option<BTreeSet<Named>>) -> Self {
        asked.notempty |= compiled.notempty;
        asked.notempty_atstart |= compiled.notempty_atstart;
        // Of how many groups searches tell.
        let width = compiled.engine.told(asked.want);
        Self {
            compiled,
            pos: asked.offset,
            asked,
            told,
            retry: None,
            empty: Groups::new(),
            search: None,
            within: 0,
            groups: Groups::new(),
            began: 0,
            waiting: false,
            line: 0,
            found: Rows::new(width, asked.most),
            count: 0,
            done: asked.most == 0,
            gave_up: false,
        }
    }

    /// How many groups it tells of a match.
    pub(super) fn width(&self) -> usize {
        self.found.width
    }

    /// The groups of the match `i`.
    #[inline]
    pub(super) fn row(&self, i: usize) -> &[(usize, usize)] {
        self.found.get(i)
    }

    /// Where a group of the match `i` is, if it is set.
    pub(super) fn found(&self, i: usize, group: usize) -> (usize, usize) {
        self.row(i).get(group).copied().unwrap_or(UNSET)
    }

    /// Goes on until all matches are found, or the process is out of reductions: false then.
    pub(super) fn go_on(&mut self, p: &mut Process, bytes: &[u8]) -> bool {
        if self.done {
            return true;
        }
        if is_spent(p) {
            return false;
        }
        let had = steps_left(p);
        let mut left = had;
        self.steps(bytes, &mut left);
        charge_steps(p, had, left);
        self.done
    }

    /// Goes on for `steps`, which it counts down.
    pub(super) fn steps(&mut self, bytes: &[u8], steps: &mut usize) {
        let c = Arc::clone(&self.compiled);
        let text = Text::new(bytes, c.flags.unicode, c.newline);
        while !self.done && *steps > 0 {
            self.step(&c, text, steps);
        }
    }

    /// Looks for the next match.
    fn step(&mut self, c: &Compiled, text: Text, steps: &mut usize) {
        let retry = self.retry.is_some();
        if self.pos > text.bytes.len() {
            self.done = true;
            return;
        }
        let found = if self.waiting {
            Ok(true)
        } else {
            let mut search = self.search.take().unwrap_or_else(|| {
                let rules = Rules {
                    anchored: retry || c.flags.anchored,
                    nonempty: retry || self.asked.notempty_atstart,
                    never_empty: self.asked.notempty,
                };
                c.engine.search(text, self.pos, rules, self.asked.want)
            });
            let Some(found) = c.engine.go_on(&mut search, text, &mut self.within, &mut self.groups, steps) else {
                self.search = Some(search);
                return;
            };
            if found == Ok(true) && c.flags.firstline {
                self.began = search.began().unwrap_or(self.groups[0].0);
            }
            let more = c.engine.done(search);
            if more > 0 {
                scope::current().patterns.grow(more);
            }
            *steps = steps.saturating_sub(4 + self.groups.len() / 4);
            found
        };
        match found {
            Ok(true) if self.asked.want == Want::Whether => {
                self.count += 1;
                self.done = true;
            }
            Ok(true) => match self.on_first_line(text, steps) {
                None => self.waiting = true,
                Some(false) => self.done = true,
                Some(true) => {
                    self.waiting = false;
                    self.take(text, steps);
                }
            },
            Ok(false) => match self.retry.take() {
                Some(at) => self.go_past(text, at),
                None => self.done = true,
            },
            Err(Limit) => (self.done, self.gave_up) = (true, true),
        }
    }

    /// PCRE2_FIRSTLINE: a match must start at or before the first newline from where the search starts.
    fn on_first_line(&mut self, text: Text, steps: &mut usize) -> Option<bool> {
        if !self.compiled.flags.firstline {
            return Some(true);
        }
        self.line = self.line.max(self.pos);
        while self.line < self.began {
            if *steps == 0 {
                return None;
            }
            *steps -= 1;
            if text.ends_line(self.line, self.compiled.newlines) {
                return Some(false);
            }
            self.line = text.after(self.line);
        }
        Some(true)
    }

    /// Goes on from the empty match at `at`.
    fn go_past(&mut self, text: Text, at: usize) {
        self.pos = if self.pos != at && at < text.bytes.len() {
            at
        } else if self.compiled.pairs() && text.bytes[at..].starts_with(b"\r\n") {
            // Not into the midst of a newline.
            at + 2
        } else {
            text.after(at)
        };
    }

    /// Takes the match that was found last, and says where to look for the next.
    fn take(&mut self, text: Text, steps: &mut usize) {
        let (begin, end) = self.groups[0];
        let again = self.empty.first() == self.groups.first()
            && match &self.told {
                None => self.empty == self.groups,
                Some(told) => {
                    let mut looked = 0;
                    let same = same_told(&self.compiled.names, told, &self.empty, &self.groups, &mut looked);
                    *steps = steps.saturating_sub(looked);
                    same
                }
            };
        if let Some(at) = self.retry.take() {
            if !again {
                self.empty.clear();
                self.tell(text.bytes.len());
            }
            if again || begin == end {
                self.go_past(text, at);
            } else {
                self.pos = at + (end - begin);
            }
            return;
        }
        if !again {
            self.tell(text.bytes.len());
        }
        self.empty.clear();
        if begin < end {
            self.pos = end;
        } else {
            self.retry = Some(begin);
            // Where it depends on nothing but the place whether there is a match, there is none before this
            // one, and the search from it finds this one again: the next is not empty.
            let c = &self.compiled;
            if c.engine.is_regular() && !c.flags.firstline && !self.asked.notempty_atstart {
                self.pos = begin;
            } else {
                self.empty.extend_from_slice(&self.groups);
            }
        }
    }

    /// A match is one of those asked for.
    fn tell(&mut self, len: usize) {
        let (begin, _) = self.groups[0];
        if self.asked.splits {
            // Where the one before it ended, if there was one.
            let last = if self.count == 0 { 0 } else { self.row(self.count - 1)[0].1 };
            if self.count > 0 && last == len {
                self.done = true;
                return;
            }
            if begin <= last && self.groups.iter().all(|&(from, to)| from == to) {
                return;
            }
        }
        self.found.push(&self.groups);
        self.count += 1;
        self.done = self.count == self.asked.most;
    }
}
