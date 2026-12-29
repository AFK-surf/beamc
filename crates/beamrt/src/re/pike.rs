//! Resumable leftmost-first execution of regex-automata's Thompson NFA.

use crate::{pad::FastIdMap, process::vec_bytes};
use regex_automata::nfa::thompson::{State, NFA};
use regex_automata::util::primitives::StateID;
use std::sync::Arc;

struct Thread {
    state: StateID,
    slots: Arc<Vec<Option<usize>>>,
}

impl Thread {
    fn branch(&self, state: StateID) -> Self {
        Self {
            state,
            slots: Arc::clone(&self.slots),
        }
    }
}

enum Work {
    Visit(Thread),
    Alternate(Thread, usize),
}

/// Work state for one leftmost-first search of a Thompson NFA.
pub(super) struct Search {
    at: usize,
    seeds: Vec<Thread>,
    current: std::vec::IntoIter<Thread>,
    work: Vec<Work>,
    /// Where each state was last. The states of a program are numbered from zero, so a pattern cannot
    /// choose more than some that share a place, as many as the square root of its states.
    seen: FastIdMap<usize, usize>,
    best: Option<Thread>,
    newline: Option<usize>,
    done: bool,
}

/// Result of one transition.
pub(super) enum Progress {
    /// There are still active threads.
    Pending,
    /// The capture offsets, if it found a match.
    Done(Option<Vec<Option<(usize, usize)>>>),
}

impl Search {
    /// Bytes it holds besides itself.
    pub(super) fn held(&self) -> usize {
        // At most one thread for each state that was seen has offsets of its own.
        let threads = self.seeds.len() + self.current.len() + self.work.len();
        let slots = self.best.iter().chain(&self.seeds).chain(self.current.as_slice()).map(|thread| vec_bytes(&thread.slots)).max().unwrap_or(0);
        threads * (size_of::<Work>() + slots) + self.seen.capacity() * 2 * size_of::<(usize, usize)>()
    }

    /// Initializes a search of the given NFA starting at a byte offset.
    pub fn new(nfa: &NFA, start: usize, anchored: bool) -> Self {
        let state = if anchored {
            nfa.start_anchored()
        } else {
            nfa.start_unanchored()
        };
        let start_thread = Thread {
            state,
            slots: Arc::new(vec![None; nfa.group_info().slot_len()]),
        };
        Self {
            at: start,
            seeds: Vec::new(),
            current: vec![start_thread].into_iter(),
            work: Vec::new(),
            seen: FastIdMap::default(),
            best: None,
            newline: None,
            done: false,
        }
    }

    /// First LF byte passed by the search.
    pub fn first_newline(&self) -> Option<usize> {
        self.newline
    }

    /// Executes one transition, consuming at most one byte through a single NFA state.
    #[inline(always)]
    pub fn step(&mut self, nfa: &NFA, hay: &[u8], end: usize) -> Progress {
        // After recognizing a match, only higher-priority threads that have
        // already advanced into the next byte may replace it. Discard lower
        // priorities a thread at a time to keep wide unions bounded.
        if self.done {
            if self.work.pop().is_some() || self.current.next().is_some() {
                return Progress::Pending;
            }
            if self.seeds.is_empty() {
                return self.finish();
            }
        } else if let Some(work) = self.work.pop().or_else(|| self.current.next().map(Work::Visit)) {
            match work {
                Work::Visit(thread) => self.visit(nfa, hay, end, thread),
                Work::Alternate(thread, idx) => {
                    let State::Union { alternates } = nfa.state(thread.state) else {
                        unreachable!()
                    };
                    if let Some(&next) = alternates.get(idx) {
                        let alternate = thread.branch(next);
                        self.work.push(Work::Alternate(thread, idx + 1));
                        self.work.push(Work::Visit(alternate));
                    }
                }
            }
            return Progress::Pending;
        } else if self.seeds.is_empty() {
            return self.finish();
        }
        if hay.get(self.at) == Some(&b'\n') && self.newline.is_none() {
            self.newline = Some(self.at);
        }
        self.at += 1;
        self.current = core::mem::take(&mut self.seeds).into_iter();
        self.done = false;
        Progress::Pending
    }

    #[inline(always)]
    fn visit(&mut self, nfa: &NFA, hay: &[u8], end: usize, mut thread: Thread) {
        if self.seen.insert(thread.state.as_usize(), self.at) == Some(self.at) {
            return;
        }
        match nfa.state(thread.state) {
            State::ByteRange { trans } => {
                if trans.matches(&hay[..end], self.at) {
                    thread.state = trans.next;
                    self.seeds.push(thread);
                }
            }
            State::Sparse(trans) => {
                if let Some(next) = trans.matches(&hay[..end], self.at) {
                    thread.state = next;
                    self.seeds.push(thread);
                }
            }
            State::Dense(trans) => {
                if let Some(next) = trans.matches(&hay[..end], self.at) {
                    thread.state = next;
                    self.seeds.push(thread);
                }
            }
            State::Look { look, next } => {
                if nfa.look_matcher().matches(*look, hay, self.at) {
                    thread.state = *next;
                    self.work.push(Work::Visit(thread));
                }
            }
            State::Union { .. } => self.work.push(Work::Alternate(thread, 0)),
            State::BinaryUnion { alt1, alt2 } => {
                self.work.push(Work::Visit(thread.branch(*alt2)));
                thread.state = *alt1;
                self.work.push(Work::Visit(thread));
            }
            State::Capture { next, slot, .. } => {
                Arc::make_mut(&mut thread.slots)[slot.as_usize()] = Some(self.at);
                thread.state = *next;
                self.work.push(Work::Visit(thread));
            }
            State::Match { .. } => {
                self.best = Some(thread);
                self.done = true;
            }
            State::Fail => {}
        }
    }

    fn finish(&mut self) -> Progress {
        Progress::Done(self.best.take().map(|thread| {
            thread
                .slots
                .as_chunks::<2>()
                .0
                .iter()
                .map(|pair| pair[0].zip(pair[1]))
                .collect()
        }))
    }
}
