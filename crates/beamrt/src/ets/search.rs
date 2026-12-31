//! Searches of ordered tables. Nothing returned by BTreeMap survives
//! dropping a guard, including on the way to a comparison outside it.

use super::*;
use crate::term::{Comparison, Glance};
use core::cell::RefCell;

// BTreeMap takes its order from Ord, even for entry(). The slot owns
// only the scratch space of that one library call. No reference into
// the caller, process, table or comparison machine goes through TLS.
thread_local! {
    static PROBE: RefCell<Option<Box<Probe>>> = const { RefCell::new(None) };
}

struct Installed;
impl Drop for Installed {
    fn drop(&mut self) {
        PROBE.with(|slot| slot.take());
    }
}

struct Probe {
    needle: Term,
    look: Glance,
    known: Vec<(Term, Ordering)>,
    missing: Option<Term>,
    record: bool,
}

impl Probe {
    fn order(&mut self, word: Term) -> Ordering {
        if self.missing.is_some() {
            // Search for the leftmost gap in the remaining interval.
            // No element of that subtree equals this boundary.
            return Ordering::Less;
        }
        if self.needle == word {
            return Ordering::Equal;
        }
        if let Some(&(_, answer)) = self.known.iter().find(|&&(key, _)| word == key) {
            return answer;
        }
        match self.look.order(Eterm(self.needle), Eterm(word), false) {
            Some(order) => {
                if self.record {
                    self.known.push((word, order));
                }
                order
            }
            None => {
                self.missing = Some(word);
                Ordering::Less
            }
        }
    }

    fn run<R>(self: Box<Self>, f: impl FnOnce() -> R) -> (Box<Self>, R) {
        PROBE.with(|slot| {
            assert!(slot.borrow().is_none());
            slot.replace(Some(self));
            let _installed = Installed;
            let result = f();
            (slot.take().unwrap(), result)
        })
    }
}

#[inline(never)]
pub(super) fn order(a: Term, b: Term) -> Ordering {
    PROBE.with(|slot| {
        if let Some(probe) = slot.borrow_mut().as_mut() {
            if a == probe.needle {
                return probe.order(b);
            }
            assert_eq!(b, probe.needle);
            return probe.order(a).reverse();
        }
        heap::compare(a, b)
    })
}

// A unit of the slice is a reduction.
pub(super) fn spend<R>(budget: &mut usize, f: impl FnOnce(&mut crate::scope::Paced) -> R) -> R {
    crate::scope::Paced::spend(budget, crate::scope::WORDS_PER_RED, f)
}

// Quick probes are bounded as a group. Charge once, including any
// prefix that ran out of room before asking for a full comparison.
pub(super) fn charge(look: &Glance, budget: &mut usize) {
    let spent = look.gone().div_ceil(crate::scope::PER_RED);
    *budget = budget.saturating_sub(spent as usize);
}

#[derive(Default)]
pub(super) struct Search {
    // Plain words here are owned either by the one frozen Work or by
    // the pins below. Never use the word alone to certify a live key.
    answers: Vec<(Term, Ordering)>,
    pending: Option<(Term, Box<Comparison>)>,
    pins: Vec<heap::RowPin>,
    generation: Option<std::sync::Weak<()>>,
}

impl Search {
    #[cfg(test)]
    pub(super) fn pinned_for_test(&self) -> Term {
        self.pins.last().unwrap().current_key().unwrap()
    }

    pub(super) fn advance(&mut self, budget: &mut usize) -> bool {
        let Some((word, machine)) = &mut self.pending else { return true };
        let Some(order) = spend(budget, |walk| machine.go_on(walk)) else { return false };
        self.answers.push((*word, order));
        self.pending = None;
        *budget != 0
    }

    // Under BUSY no row can be removed until the outstanding search
    // completes. Every call here handles a single key, never a bucket.
    pub(super) fn frozen<R>(&mut self, key: Term, budget: &mut usize, find: impl FnOnce() -> R) -> Option<R> {
        self.probe(key, false, budget, find)
    }

    // delete_object can need a second entry lookup after comparing
    // the whole row. Its first search remains valid under BUSY.
    pub(super) fn probe<R>(&mut self, key: Term, keep: bool, budget: &mut usize, find: impl FnOnce() -> R) -> Option<R> {
        if Eterm(key).is_immed() {
            return Some(find());
        }
        let probe = Box::new(Probe {
            needle: key, look: Glance::new(), known: core::mem::take(&mut self.answers),
            missing: None, record: keep,
        });
        let (probe, result) = probe.run(find);
        charge(&probe.look, budget);
        if let Some(word) = probe.missing {
            *budget = budget.saturating_sub(1);
            self.answers = probe.known;
            self.pending = Some((word, Box::new(Comparison::of(Eterm(key), Eterm(word), false))));
            return None;
        }
        if keep {
            self.answers = probe.known;
        }
        Some(result)
    }

    // Refresh the aliases under the same tree guard. On a change of
    // generation or a lost alias the caller must freeze and start anew.
    fn valid(&mut self, tree: &OrderedStore) -> bool {
        if let Some(generation) = &self.generation {
            if !tree.generation.as_ref().is_some_and(|id| generation.ptr_eq(&Arc::downgrade(id))) {
                return false;
            }
        }
        for (pin, (word, _)) in self.pins.iter().zip(&mut self.answers) {
            let Some(key) = pin.current_key() else { return false };
            *word = key;
        }
        true
    }

    /// A private query while equal replacements may still happen. An
    /// occupied entry is used only under the write guard that found it.
    pub(super) fn live(
        &mut self, tree: &mut OrderedStore, key: Term, budget: &mut usize,
    ) -> Result<Option<Option<Term>>, EtsError> {
        // Concurrency can change the path between attempts. After a
        // machine word's worth of retries, finish under BUSY instead
        // of letting concurrent changes accumulate unbounded pins.
        if self.pins.len() >= usize::BITS as usize || !self.valid(tree) {
            return Err(EtsError::Rebuild);
        }
        let saved = self.answers.len();
        let probe = Box::new(Probe {
            needle: key, look: Glance::new(), known: core::mem::take(&mut self.answers),
            missing: None, record: true,
        });
        let (mut probe, found) = probe.run(|| tree.entries.entry(OrderedKey::new(key)));
        charge(&probe.look, budget);
        let Some(word) = probe.missing.take() else {
            return Ok(Some(match found {
                Entry::Occupied(mut at) => {
                    let key = at.key().term();
                    let pin = at.get_mut().pin(key);
                    let term = pin.term();
                    self.pins.push(pin);
                    Some(term)
                }
                Entry::Vacant(_) => None,
            }));
        };
        // The same read-only path prefix under the same guard reaches
        // this exact word. Do not follow a saved Entry across a turn.
        probe.needle = word;
        let (mut probe, row) = probe.run(|| tree.entries.get_mut(&OrderedKey::new(word)));
        assert!(probe.missing.is_none());
        let row = row.expect("the boundary row is still present");
        self.generation.get_or_insert_with(|| Arc::downgrade(tree.generation.get_or_insert_with(Arc::default)));
        self.pins.push(row.pin(word));
        probe.known.truncate(saved);
        self.answers = probe.known;
        self.pending = Some((word, Box::new(Comparison::of(Eterm(key), Eterm(word), false))));
        Ok(None)
    }

    pub(super) fn discard(&mut self, cleanup: &mut Cleanup, budget: &mut usize, unit: usize) -> bool {
        self.pending = None;
        self.answers.clear();
        while cleanup.finish(budget, unit) && *budget != 0 {
            let Some(pin) = self.pins.pop() else { return true };
            *budget -= 1;
            if let Some(row) = pin.release() {
                cleanup.row(row);
            }
        }
        self.pins.is_empty() && cleanup.finish(budget, unit)
    }
}
