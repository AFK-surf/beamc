//! What a process tells of itself, for `process_info`. All of it is of one moment, and much of it may be of any size.
//! What is told at once is little ([`AT_ONCE`]). For more, the process tells in turns of its own ([`tell`]), and from
//! the first of them to the last it runs no code, takes no signals and is not collected.

use super::*;
use crate::heap::{HeapFrag, ListBuilder, OffheapAt};
use crate::process::{MonEntry, Seek, WORK_TELL};
use crate::scheduler::CopyProgress;

/// The work that is done at once: words gone through and written. What does not fit in is begun anew in turns.
const AT_ONCE: usize = 4096;
/// What an element comes to besides what it holds: the look at it, and its place in the answer.
const ELEMENT: usize = 4;
/// Bytes given back that count as one work.
const BYTES_PER_WORK: usize = 64;

/// What is asked for.
#[derive(Clone, Copy)]
pub(super) enum Question {
    /// `{Item, Value}`, but `[]` of a process without a name that is asked for it.
    Pair(Item),
    /// `{Items, Value, ...}`: the values of the items with these bits, in their order. With keys, the last are the
    /// values that the dictionary has for them, as a list.
    Values { items: u64, keys: Eterm },
}

/// A part of a list.
enum Part {
    Nothing,
    /// It is made already.
    Made(Eterm),
    /// A term of the process, of any size.
    Term(Eterm),
    /// `{Key, Value}`, both such terms.
    Entry(Eterm, Eterm),
}

/// Terms copied into a fragment, each in as many turns as it takes.
#[derive(Default)]
pub(crate) struct Copies {
    pub(super) out: HeapFrag,
    long: CopyProgress,
    /// One of them is too large for any fragment: there will be no copy of it.
    pub(super) is_refused: bool,
}

impl Copies {
    /// The copy of `term`, which is the same until there is one.
    pub(super) fn copy(&mut self, term: Eterm, budget: &mut usize) -> Option<Eterm> {
        if term.is_immed() {
            return Some(term);
        }
        if !self.long.is_copying() {
            if let Some(words) = heap::copy_words_bounded(term, *budget / 2) {
                *budget -= (2 * words).min(*budget);
                return Some(heap::copy_sized_arg(term, &mut self.out, words));
            }
            *budget -= *budget / 2;
        }
        if *budget == 0 {
            return None;
        }
        match self.long.step(term, budget) {
            Ok((copy, _)) => {
                self.out.absorb(copy.frag);
                Some(copy.term)
            }
            Err(e) => {
                self.is_refused |= !e.is_trap();
                None
            }
        }
    }

    /// Gives back what there is; whether that is all.
    pub(crate) fn abort_step(&mut self, budget: &mut usize, bytes_per_work: usize) -> bool {
        let Self { out, long, .. } = self;
        long.abort_step(budget, bytes_per_work, || (!out.is_empty()).then(|| std::mem::take(out)))
    }
}

/// An answer, as far as it is made.
struct Answer {
    copies: Copies,
    /// The bits of the items, and the values of those that are done.
    values: [Eterm; Item::ALL.len() + 2],
    made: usize,
    /// The values of the keys.
    entries: ListBuilder,
    /// Of the item in hand: how far it is gone through, its elements, what it has of the one that comes next (the copy
    /// of the key, or the value a key was found to have), and a sum.
    at: u64,
    list: ListBuilder,
    had: Option<Eterm>,
    sum: usize,
    /// Where it is among what came with messages. (The process is not collected meanwhile.)
    received: OffheapAt,
    seek: Seek,
}

impl Answer {
    fn new() -> Self {
        Self {
            copies: Copies::default(),
            values: [Eterm::NIL; Item::ALL.len() + 2],
            made: 0,
            entries: ListBuilder::new(),
            at: 0,
            list: ListBuilder::new(),
            had: None,
            sum: 0,
            received: OffheapAt::default(),
            seek: Seek::default(),
        }
    }

    /// The answer, once it is all there. `question` is what is left of it.
    fn step(&mut self, p: &mut Process, question: &mut Question, self_asks: bool, budget: &mut usize) -> Option<Eterm> {
        match question {
            Question::Pair(item) => {
                let value = self.value(p, *item, self_asks, budget)?;
                if *item == Item::RegisteredName && value.is_nil() {
                    return Some(value);
                }
                Some(heap::make_tuple(&mut self.copies.out, &[atom(item.name()), value]))
            }
            Question::Values { items, keys } => {
                if self.made == 0 {
                    self.put(Eterm::small(*items as i64));
                }
                while *items != 0 {
                    let item = Item::ALL[items.trailing_zeros() as usize];
                    let value = self.value(p, item, self_asks, budget)?;
                    self.put(value);
                    *items &= *items - 1;
                }
                while keys.is_cons() {
                    if *budget == 0 {
                        return None;
                    }
                    let value = match self.had {
                        Some(value) => value,
                        None => {
                            let key = keys.head();
                            let found = p.dict.seek(key, &mut self.seek, budget)?;
                            self.seek = Seek::default();
                            *budget = budget.saturating_sub(ELEMENT);
                            let value = found.filter(|_| !p.sensitive).map(|i| p.dict.value(i));
                            *self.had.insert(value.unwrap_or(Eterm::UNDEFINED))
                        }
                    };
                    let value = self.copies.copy(value, budget)?;
                    self.had = None;
                    self.entries.push(&mut self.copies.out, value);
                    *keys = keys.tail();
                    if keys.is_nil() {
                        let entries = std::mem::take(&mut self.entries).finish(Eterm::NIL);
                        self.put(entries);
                    }
                }
                Some(heap::make_tuple(&mut self.copies.out, &self.values[..self.made]))
            }
        }
    }

    fn put(&mut self, value: Eterm) {
        self.values[self.made] = value;
        self.made += 1;
    }

    /// What `item` has, once it is all there.
    fn value(&mut self, p: &mut Process, item: Item, self_asks: bool, budget: &mut usize) -> Option<Eterm> {
        use crate::scope::current;
        // What a sensitive process holds reads as if there were none of it.
        if p.sensitive && matches!(item, Item::Messages | Item::Dictionary | Item::Binary) {
            return Some(Eterm::NIL);
        }
        match item {
            Item::Messages => self.list(budget, |_, at| {
                let (message, at) = p.mbox.message_after(at)?;
                Some((Part::Term(message), at))
            }),
            Item::Dictionary => self.list(budget, |_, at| {
                let entry = p.dict.slot(at as usize)?;
                Some((entry.map_or(Part::Nothing, |(key, value)| Part::Entry(key, value)), at + 1))
            }),
            Item::Links => self.list(budget, |out, at| {
                let link = p.links.get(at as usize)?;
                Some((Part::Made(heap::copy_term(link.peer, out)), at + 1))
            }),
            // The last one is the first.
            Item::Monitors => self.list(budget, |out, at| {
                let entry = &p.monitors[p.monitors.len().checked_sub(at as usize + 1)?];
                let MonEntry::Out { target, registered_name, .. } = *entry else {
                    return Some((Part::Nothing, at + 1));
                };
                // Boxed terms (remote pids) are copied, not shared.
                let target = heap::copy_term(target, out);
                let kind = if target.is_local_port() {
                    "port"
                } else if registered_name.is_none() && target.is_atom() {
                    "time_offset"
                } else {
                    "process"
                };
                let object = if let Some(name) = registered_name {
                    heap::make_tuple(out, &[Eterm::from_atom(name), crate::term::local_node()])
                } else {
                    target
                };
                Some((Part::Made(heap::make_tuple(out, &[atom(kind), object])), at + 1))
            }),
            Item::MonitoredBy => self.list(budget, |out, at| {
                if at as usize == p.monitors.len() {
                    return None;
                }
                let watcher = match p.monitors[at as usize] {
                    MonEntry::In { watcher, .. } if current().may_name(watcher) => Part::Made(heap::copy_term(watcher, out)),
                    _ => Part::Nothing,
                };
                Some((watcher, at + 1))
            }),
            Item::Suspending => self.list(budget, |out, at| {
                let &(pid, count) = p.suspensions.get(at as usize)?;
                if !scheduler::is_alive(pid) {
                    return Some((Part::Nothing, at + 1));
                }
                let pid = heap::copy_term(pid, out);
                let entry = [pid, Eterm::small(i64::from(count)), Eterm::small(0)];
                Some((Part::Made(heap::make_tuple(out, &entry)), at + 1))
            }),
            // Off-heap (refc) binaries the heap references: `{Id, Size, RefCount}`.
            Item::Binary => {
                let mut received = self.received;
                let told = self.list(budget, |out, at| {
                    let (young, old) = (&p.heap.mso, &p.heap.old_mso);
                    let i = at as usize;
                    let obj = match young.get(i).or_else(|| old.get(i - young.len())) {
                        Some(&obj) => Some(obj),
                        None => p.heap.frags.next_offheap(&mut received)?,
                    };
                    // SAFETY: MSO entries of `p` stay live while it is inspected.
                    let Some((id, size, refc)) = obj.and_then(|obj| unsafe { heap::refc_binary_info(obj) }) else {
                        return Some((Part::Nothing, at + 1));
                    };
                    // The number is where the binary is.
                    let id = if current().sees_addresses() { id as u64 } else { 0 };
                    let entry = [id, size as u64, refc as u64].map(|n| heap::make_uint(out, n));
                    Some((Part::Made(heap::make_tuple(out, &entry)), at + 1))
                });
                self.received = if told.is_some() { OffheapAt::default() } else { received };
                told
            }
            // `proc_lib:set_label/1` keeps it in the dictionary (OTP 27+ `process_info/2` item).
            Item::Label => match p.dict.get_in_place(atom("$process_label")).filter(|&label| label != Eterm::UNDEFINED) {
                Some(label) => self.copies.copy(label, budget),
                None => Some(Eterm::UNDEFINED),
            },
            Item::SequentialTraceToken => {
                let label = match crate::trace::seq_token_label(p) {
                    Some(label) => self.copies.copy(label, budget)?,
                    None => return Some(Eterm::NIL),
                };
                Some(crate::trace::seq_token_term(p, &mut self.copies.out, label))
            }
            Item::Memory => {
                while let Some(bytes) = p.mbox.message_bytes(self.at as usize) {
                    if *budget == 0 {
                        return None;
                    }
                    *budget -= 1;
                    self.sum += bytes;
                    self.at += 1;
                }
                self.at = 0;
                let messages = std::mem::take(&mut self.sum);
                Some(heap::make_uint(&mut self.copies.out, (p.memory_bytes_but_messages() + messages) as u64))
            }
            // Whether an alias, link or monitor of the process takes priority messages.
            Item::PriorityMessages => {
                let (aliases, links) = (p.aliases.len(), p.links.len());
                let takes = loop {
                    let i = self.at as usize;
                    let takes = if i < aliases {
                        p.aliases[i].1
                    } else if i < aliases + links {
                        p.links[i - aliases].priority
                    } else if let Some(entry) = p.monitors.get(i - aliases - links) {
                        matches!(entry, MonEntry::Out { priority: true, .. })
                    } else {
                        break false;
                    };
                    if takes {
                        break true;
                    }
                    if *budget == 0 {
                        return None;
                    }
                    *budget -= 1;
                    self.at += 1;
                };
                self.at = 0;
                Some(Eterm::from_bool(takes))
            }
            // (Each is a few words, or a trace of a depth with a bound.)
            _ => Some(info_value(p, &mut self.copies.out, item, self_asks)),
        }
    }

    /// The list of all parts that `next` has: it is given how far it has got, which is 0 at first, and tells how far
    /// that is with the part.
    fn list(&mut self, budget: &mut usize, mut next: impl FnMut(&mut HeapFrag, u64) -> Option<(Part, u64)>) -> Option<Eterm> {
        // (After a turn that ends in a part, that part is taken again.)
        while let Some((part, at)) = next(&mut self.copies.out, self.at) {
            let element = match part {
                Part::Nothing => None,
                Part::Made(element) => Some(element),
                Part::Term(term) => Some(self.copies.copy(term, budget)?),
                Part::Entry(key, value) => {
                    let key = match self.had {
                        Some(key) => key,
                        None => *self.had.insert(self.copies.copy(key, budget)?),
                    };
                    let value = self.copies.copy(value, budget)?;
                    self.had = None;
                    Some(heap::make_tuple(&mut self.copies.out, &[key, value]))
                }
            };
            if let Some(element) = element {
                self.list.push(&mut self.copies.out, element);
            }
            self.at = at;
            *budget = budget.saturating_sub(ELEMENT);
            if *budget == 0 {
                return None;
            }
        }
        self.at = 0;
        Some(std::mem::take(&mut self.list).finish(Eterm::NIL))
    }

    fn finish(&mut self, term: Eterm) -> OwnedTerm {
        OwnedTerm { term, frag: std::mem::take(&mut self.copies.out) }
    }
}

/// What `p` has to say to `question`, if that is little.
pub(super) fn tell_at_once(p: &mut Process, mut question: Question, self_asks: bool) -> Option<OwnedTerm> {
    let mut answer = Answer::new();
    let mut budget = AT_ONCE;
    if let Some(term) = answer.step(p, &mut question, self_asks, &mut budget) {
        return Some(answer.finish(term));
    }
    give_back(&mut answer.copies);
    None
}

/// Gives back at once what was made at once.
#[cold]
fn give_back(copies: &mut Copies) {
    while !copies.abort_step(&mut AT_ONCE.clone(), BYTES_PER_WORK) {}
}

/// An answer that a process owes.
pub(crate) struct Telling {
    complete: Completion,
    question: Question,
    /// The keys of the question.
    keys: HeapFrag,
    answer: Option<Box<Answer>>,
}

impl Telling {
    pub(super) fn new(complete: Completion, question: Question, keys: HeapFrag) -> Self {
        Self { complete, question, keys, answer: None }
    }

    /// The signal that has a process tell it: at once if it is little, else in turns, when it has had this one.
    pub(super) fn request(self) -> Request {
        Request::new(move |target| match target {
            Some(target) => self.begin(target),
            None => self.gone(),
        })
    }

    fn begin(self, p: &mut Process) {
        // Handling the request costs the process reductions, as in ERTS.
        p.reductions = p.reductions.saturating_add(PROCESS_INFO_REDS);
        match tell_at_once(p, self.question, self.complete.id == p.id) {
            Some(told) => self.finish(p, Ok(told)),
            None => self.put_off(p),
        }
    }

    /// Has `p` tell it in turns.
    pub(super) fn put_off(self, p: &mut Process) {
        p.tellings.push_back(self);
        p.pending_work |= WORK_TELL;
    }

    /// `p` is no more: there is nothing to tell.
    fn gone(self) {
        self.complete.finish(Ok(OwnedTerm::immediate(Eterm::UNDEFINED)));
    }

    fn finish(self, p: &mut Process, told: Result<OwnedTerm, Exc>) {
        p.discard_copy(self.keys);
        if let Err(Ok(told)) = self.complete.deliver(told) {
            // Nobody waits for it any more.
            p.discard_copy(told.frag);
        }
    }

    /// Gives up what is begun; whether nothing is left of it.
    fn abort_step(&mut self, budget: &mut usize, bytes_per_work: usize) -> bool {
        let done = self.answer.as_mut().is_none_or(|answer| answer.copies.abort_step(budget, bytes_per_work));
        if done {
            self.answer = None;
        }
        done
    }
}

/// `p` goes on with the first answer it owes; whether that is done. If not, only this may be done with `p` next.
pub(crate) fn tell(p: &mut Process, budget: &mut usize) -> bool {
    let Some(mut telling) = p.tellings.pop_front() else { return true };
    let is_refused = telling.answer.as_ref().is_some_and(|answer| answer.copies.is_refused);
    let told = if is_refused || p.scope.is_ending() {
        let error = if is_refused { Exc::system_limit() } else { Exc::badarg() };
        telling.abort_step(budget, BYTES_PER_WORK).then_some(Err(error))
    } else {
        let self_asks = telling.complete.id == p.id;
        let answer = telling.answer.get_or_insert_with(|| Box::new(Answer::new()));
        let term = answer.step(p, &mut telling.question, self_asks, budget);
        term.map(|term| Ok(answer.finish(term)))
    };
    let done = told.is_some();
    match told {
        Some(told) => telling.finish(p, told),
        None => p.tellings.push_front(telling),
    }
    if p.tellings.is_empty() {
        p.pending_work &= !WORK_TELL;
    }
    done
}

/// A process that ends owes nobody an answer: whoever waits for one gets to know. Whether that is all.
pub(crate) fn tell_no_more(p: &mut Process, budget: &mut usize, bytes_per_work: usize) -> bool {
    while let Some(mut telling) = p.tellings.pop_front() {
        if *budget == 0 || !telling.abort_step(budget, bytes_per_work) {
            p.tellings.push_front(telling);
            return false;
        }
        *budget = budget.saturating_sub(1);
        p.discard_copy(std::mem::take(&mut telling.keys));
        telling.gone();
    }
    true
}

#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests {
    use super::*;
    use crate::scope::testing::{body, outcome, owner, started, MB};
    use crate::term::eq_exact;
    use std::collections::VecDeque;

    /// Has `p` asked, as by a process that is `p` too, so that there is one that gets the answer.
    fn ask(p: &mut Process, question: Question, keys: HeapFrag) -> Response {
        let response = Arc::new(Mutex::new(None));
        let complete = Completion { id: p.id, response: Arc::clone(&response) };
        Telling::new(complete, question, keys).request().run(Some(p));
        response
    }

    fn told(response: &Response) -> Option<Result<OwnedTerm, Exc>> {
        response.lock().unwrap().take()
    }

    fn bits(items: &[Item]) -> u64 {
        items.iter().fold(0, |bits, item| bits | item.bit())
    }

    const ITEMS: [Item; 12] = [
        Item::Messages, Item::MessageQueueLen, Item::Binary, Item::Links, Item::Dictionary, Item::Label, Item::Monitors,
        Item::MonitoredBy, Item::Memory, Item::Suspending, Item::Status, Item::PriorityMessages,
    ];

    /// Gives `p` so many of each thing that it may have any number of, some of them long.
    fn furnish(p: &mut Process, many: i64) {
        let me = p.pid();
        let long = heap::make_list(p, &vec![Eterm::small(7); 10_000]);
        for i in 0..many {
            let message = if i % 1000 == 0 { long } else { heap::make_tuple(p, &[Eterm::small(i), Eterm::OK]) };
            p.mbox.push(OwnedTerm::copy_of(message), i % 3 == 0);
            let value = if i % 1000 == 1 { long } else { Eterm::small(i) };
            let key = heap::make_tuple(p, &[Eterm::small(i)]);
            p.dict.put(key, value);
            p.links.push(crate::process::Link { peer: Eterm::from_pid(1_000_000 + i as u64), priority: false });
            p.suspensions.push((me, i as u32));
            heap::make_binary(p, &[i as u8; 100]);
        }
        p.dict.put(atom("$process_label"), long);
        for _ in 0..many / 10 {
            scheduler::monitor(p, me);
        }
        // Only the last thing there is takes priority messages.
        let last = p.monitors.iter_mut().rev().find_map(|entry| match entry {
            MonEntry::Out { priority, .. } => Some(priority),
            MonEntry::In { .. } => None,
        });
        *last.expect("a monitor") = true;
    }

    /// What was asked for is of one moment, whatever comes while it is told; each turn does the work it is given and
    /// little more; and the answer does not depend on how much that is.
    #[test]
    fn a_long_answer_is_of_one_moment() {
        owner(|h| {
            let p = h.process();
            furnish(p, 5000);
            let messages: Vec<_> = p.mbox.terms().collect();
            let entries: Vec<_> = (0..).map_while(|i| p.dict.slot(i)).flatten().collect();
            let mut answers = Vec::new();
            for work in [300, 5000, 32 * 1024] {
                let mut wanted = HeapFrag::new();
                let keys: Vec<_> = [4001, 3, 9999].iter().map(|&i| heap::make_tuple(&mut wanted, &[Eterm::small(i)])).collect();
                let keys = heap::make_list(&mut wanted, &keys);
                let response = ask(p, Question::Values { items: bits(&ITEMS), keys }, wanted);
                assert!(told(&response).is_none() && p.tellings.len() == 1 && p.pending_work & WORK_TELL != 0);
                let came = p.shared().inbound.pending();
                let mut turns = 1;
                while !tell(p, &mut work.clone()) {
                    turns += 1;
                    assert!(told(&response).is_none());
                    let more = Signal::Msg(OwnedTerm::immediate(Eterm::OK));
                    p.shared().inbound.push(more);
                }
                assert!(turns > 200_000 / work, "{turns} turns of {work}");
                assert!(p.tellings.is_empty() && p.pending_work & WORK_TELL == 0);
                // (What came, and that there is the answer.)
                assert_eq!(p.shared().inbound.pending(), came + turns);
                assert_eq!(p.mbox.len(), messages.len());
                answers.push(told(&response).expect("an answer").expect("it is told"));
            }
            let first = answers[0].term();
            assert!(answers.iter().all(|answer| eq_exact(answer.term(), first)));
            let value = |item| value_of(first, item);
            assert!(value(Item::Messages).list_iter().zip(&messages).all(|(told, &message)| eq_exact(told, message)));
            assert_eq!(value(Item::Messages).list_iter().count(), messages.len());
            assert_eq!(value(Item::MessageQueueLen), Eterm::small(messages.len() as i64));
            let told = value(Item::Dictionary).list_iter().map(|entry| (entry.tuple_elems()[0], entry.tuple_elems()[1]));
            assert!(told.zip(&entries).all(|((k, v), &(key, value))| eq_exact(k, key) && eq_exact(v, value)));
            assert_eq!(value(Item::Dictionary).list_iter().count(), 5001);
            assert_eq!(value(Item::Label).list_iter().count(), 10_000);
            assert!(value(Item::Links).list_iter().eq(p.links.iter().map(|link| link.peer)));
            assert!(value(Item::Suspending).list_iter().map(|told| told.tuple_elems()[1]).eq((0..5000).map(Eterm::small)));
            assert_eq!(value(Item::Binary).list_iter().count(), 5000);
            assert_eq!(value(Item::Monitors).list_iter().count(), 500);
            assert_eq!(value(Item::PriorityMessages), Eterm::TRUE);
            let bytes: usize = (0..).map_while(|i| p.mbox.message_bytes(i)).sum();
            assert_eq!(value(Item::Memory).as_small(), Some((p.memory_bytes_but_messages() + bytes) as i64));
            let looked: Vec<_> = entries_of(first).list_iter().collect();
            assert!(looked[0].list_iter().count() == 10_000 && looked[1..] == [Eterm::small(3), Eterm::UNDEFINED]);
            // What the test has made up.
            (p.links, p.suspensions) = Default::default();
        });
    }

    /// Items of which the last is none are refused, and what was read of those before goes in turns.
    #[test]
    fn long_items_before_one_that_is_none_go_in_turns() {
        use crate::bif::{set_trap, take_trap, BIF_INFO_ITEMS};
        owner(|h| {
            let p = h.process();
            let mut items: Vec<_> = (0..40)
                .map(|i| {
                    let key = heap::make_list(p, &vec![Eterm::small(i); 10_000]);
                    heap::make_tuple(p, &[atom("dictionary"), key])
                })
                .collect();
            items.push(atom("none_of_them"));
            let items = heap::make_list(p, &items);
            let mut turns = [0, 0];
            let refused = loop {
                p.ctx.reds_left = 100;
                match read_items(p, items) {
                    Err(e) if e.is_trap() => {
                        let asking = take_trap::<Asking>(p, BIF_INFO_ITEMS).expect("what was read");
                        turns[usize::from(asking.is_bad)] += 1;
                        set_trap(p, BIF_INFO_ITEMS, *asking);
                    }
                    Err(e) => break e,
                    Ok(_) => panic!("read"),
                }
            };
            assert_eq!(refused, Exc::badarg());
            assert!(turns[0] > 40 && turns[1] > 1, "{turns:?}");
        });
    }

    /// Those that ask are told in the order in which they came, and what is little at once, whoever waits.
    #[test]
    fn a_short_answer_does_not_wait_for_a_long_one() {
        owner(|h| {
            let p = h.process();
            furnish(p, 5000);
            let long = [Item::Messages, Item::Dictionary].map(|item| ask(p, Question::Pair(item), HeapFrag::new()));
            let short = ask(p, Question::Pair(Item::MessageQueueLen), HeapFrag::new());
            let short = told(&short).expect("at once").expect("it is told");
            assert_eq!(short.term().tuple_elems()[1], Eterm::small(5000));
            for (i, response) in long.iter().enumerate() {
                assert_eq!(p.tellings.len(), 2 - i);
                while !tell(p, &mut 4000) {}
                assert!(told(response).is_some());
            }
            (p.links, p.suspensions) = Default::default();
        });
    }

    /// Of a process that ends while it tells, those that wait get to know that it is gone, and nothing is left of what
    /// it has made, which goes in turns too.
    #[test]
    fn a_process_that_ends_owes_no_answer() {
        let teller = body(|h| {
            let p = h.process();
            furnish(p, 5000);
            let mut before = None;
            for turns in [0, 1, 7, 200, 0] {
                let asked: VecDeque<_> = [Item::Messages, Item::Dictionary].map(|item| ask(p, Question::Pair(item), HeapFrag::new())).into();
                (0..turns).for_each(|_| assert!(!tell(p, &mut 1000)));
                let mut steps = 1;
                while !tell_no_more(p, &mut 2, 64) {
                    steps += 1;
                }
                assert!(p.tellings.is_empty());
                // (What there is to give back is in few pieces, each larger than the one before.)
                assert!(turns < 200 || steps > 5, "{steps} steps after {turns} turns");
                for response in asked {
                    assert_eq!(told(&response).unwrap().ok().unwrap().term(), Eterm::UNDEFINED);
                }
                p.pending_work &= !WORK_TELL;
                drop(p.shared().inbound.take_all());
                // (The first time leaves room for what is owed.)
                let bytes = p.scope.account().live_allocations().0;
                assert_eq!(bytes, *before.get_or_insert(bytes), "after {turns} turns");
            }
            (p.links, p.suspensions) = Default::default();
        });
        owner(|h| {
            let (s, scope) = started(h, 256 * MB, teller, Eterm::NIL);
            assert_eq!(outcome(h, &s, &scope), "{returned,normal}");
        });
    }
}
