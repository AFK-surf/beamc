//! Searches with programs that go back to choices they made: patterns that look around, refer to what
//! a group matched, or the like. They find the groups on the way. What a search keeps is in vectors
//! that its caller can measure, and [`Search::go_on`] stops wherever it is asked to.

use super::chars;
use super::program::{How, One, Op, Program, Text, FOUND, MANY, NONE as NO_OP};
use super::search::{clear, Groups, Limit, Rules, UNSET};
use super::{reach, vec_size};

/// What to undo, or where to go on, when what was tried fails.
enum Entry {
    Choice { pc: u32, frames: u32, at: usize },
    /// An [`Op::Run`] before `pc` ended at `at`, and may end earlier, down to `least`.
    Fewer { pc: u32, frames: u32, least: usize, at: usize },
    /// The one at `pc` ended at `at`, and may take `left` more.
    More { pc: u32, frames: u32, left: u16, at: usize },
    /// An [`Op::Back`] before `pc` went back to `at`, and may go less far, `left` times.
    Nearer { pc: u32, frames: u32, left: u32, at: usize },
    Group(u32, (usize, usize)),
    Open(u32, usize),
    Begin(usize),
    Reg(u32, usize),
    Frame(usize),
}

/// The characters an [`Op::Run`] has taken, up to `at`, and where it may end at the earliest.
struct Taken {
    at: usize,
    count: u16,
    least: usize,
}

impl Taken {
    /// Takes those that `takes` allows, `most` in all and `left` now, which it counts down.
    #[inline(always)]
    fn more(&mut self, text: Text, lo: u16, most: u16, left: &mut isize, takes: impl Fn(u32, usize) -> bool) {
        // Without a limit it does not matter how many there are when there are enough.
        while self.count < most || most == MANY {
            match text.next(self.at) {
                Some((c, length)) if *left > 0 && takes(c, self.at) => self.at += length,
                _ => break,
            }
            *left -= 1;
            if self.count < MANY {
                self.count += 1;
            }
            if self.count <= lo {
                self.least = self.at;
            }
        }
    }
}

/// A call of a group.
struct Frame {
    group: u32,
    /// Where it was called, in the program and in the text.
    back: u32,
    at: usize,
    /// The call it is part of, [`NONE`] if of none.
    outer: usize,
}

const NONE: usize = usize::MAX;

/// Choices given up before a search is: OTP's default `match_limit`.
const LIMIT: usize = 10_000_000;

/// What searches with a program keep for the next: there is one for each that runs.
#[derive(Default)]
pub(super) struct Store {
    groups: Groups,
    /// Where the groups that are not closed yet begin, and then the registers.
    regs: Vec<usize>,
    frames: Vec<Frame>,
    /// What the registers and groups were at each of `frames`, one after the other: they are so again
    /// after it.
    old_regs: Vec<usize>,
    old_groups: Groups,
    trail: Vec<Entry>,
}

impl Store {
    /// Bytes it holds besides itself.
    pub(super) fn size(&self) -> usize {
        vec_size(&self.groups)
            + vec_size(&self.regs)
            + vec_size(&self.frames)
            + vec_size(&self.old_regs)
            + vec_size(&self.old_groups)
            + vec_size(&self.trail)
    }

    fn cut_frames(&mut self, to: usize) {
        self.frames.truncate(to);
        self.old_regs.truncate(to * self.regs.len());
        self.old_groups.truncate(to * self.groups.len());
    }
}

pub(super) struct Search {
    store: Box<Store>,
    pc: u32,
    at: usize,
    /// Where this attempt began, and where the match does.
    pub from: usize,
    begin: usize,
    origin: usize,
    rules: Rules,
    /// Looks for where the next attempt may begin, from `from` on.
    seeking: bool,
    /// The call the ops belong to.
    frame: usize,
    /// How far the op at `pc` got that takes more than one step. The first was paid when it was begun.
    /// - [`Op::Run`]: the characters it has taken, and where it may end at the earliest;
    /// - [`Op::Back`]: how many characters it has gone back;
    /// - [`Op::Find`]: how many groups are not set;
    /// - [`Op::Same`]: where it is in the group, and in the text;
    /// - [`Op::Cut`]: where in the trail the next to keep goes, and the next to look at is.
    midway: Option<(usize, usize)>,
    /// The group that [`Op::Find`] found, for the op after it.
    found: u32,
    /// What was tried failed, and not all that is to be undone is.
    undoing: bool,
    failures: usize,
}

impl Search {
    pub(super) fn new(mut store: Box<Store>, program: &Program, origin: usize, rules: Rules) -> Self {
        store.groups.clear();
        store.groups.resize(program.groups, UNSET);
        // What is in one is not looked at before something is put there.
        store.regs.resize(program.groups + program.regs, 0);
        store.cut_frames(0);
        store.trail.clear();
        Self {
            store,
            pc: 0,
            at: origin,
            from: origin,
            begin: origin,
            origin,
            rules,
            seeking: !rules.anchored,
            frame: NONE,
            midway: None,
            found: 0,
            undoing: false,
            failures: 0,
        }
    }

    pub(super) fn into_store(self) -> Box<Store> {
        self.store
    }

    /// Goes on for `steps`, which it counts down; `None` when they are not enough. Whether there is a
    /// match, whose groups are in `groups` then.
    pub(super) fn go_on(&mut self, program: &Program, text: Text, groups: &mut Groups, steps: &mut isize) -> Option<Result<bool, Limit>> {
        loop {
            if self.seeking {
                if !self.seek(program, text, steps)? {
                    return Some(Ok(false));
                }
                self.seeking = false;
                (self.pc, self.at, self.begin, self.frame) = (0, self.from, self.from, NONE);
                self.store.cut_frames(0);
            }
            match self.attempt(program, text, steps)? {
                Ok(true) => {
                    clear(groups, program.groups);
                    groups.extend_from_slice(&self.store.groups);
                    groups[0] = (self.begin, self.at);
                    return Some(Ok(true));
                }
                Ok(false) if self.rules.anchored || self.from >= text.bytes.len() => return Some(Ok(false)),
                Ok(false) => {
                    self.from = text.after(self.from);
                    self.seeking = true;
                }
                Err(limit) => return Some(Err(limit)),
            }
        }
    }

    /// Goes on from `from` to where a match may begin; false if there is none.
    fn seek(&mut self, program: &Program, text: Text, steps: &mut isize) -> Option<bool> {
        let lead = &program.lead;
        if lead.has_starts() {
            return match lead.next_start(text.bytes, self.from, steps) {
                Ok(found) => {
                    self.from = found.map_or(self.from, |own| own.0);
                    Some(found.is_some())
                }
                Err(at) => {
                    self.from = at;
                    None
                }
            };
        }
        let Some(first) = &lead.first else { return Some(true) };
        loop {
            if *steps <= 0 {
                return None;
            }
            let rest = &text.bytes[self.from..];
            let part = &rest[..rest.len().min(reach(*steps, 8))];
            let passed = part.iter().position(|&byte| first[usize::from(byte)]).unwrap_or(part.len());
            self.from += passed;
            *steps -= (1 + passed / 8) as isize;
            while !text.is_boundary(self.from) {
                self.from += 1;
            }
            if self.from == text.bytes.len() {
                return Some(false);
            }
            if passed < part.len() {
                return Some(true);
            }
        }
    }

    /// Whether there is a match from `from` on.
    fn attempt(&mut self, program: &Program, text: Text, steps: &mut isize) -> Option<Result<bool, Limit>> {
        let Store { groups, regs, frames, old_regs, old_groups, trail } = &mut *self.store;
        let reg = |reg: u32| program.groups + reg as usize;
        let (mut pc, mut at) = (self.pc, self.at);
        // Every turn gets on: an op or an entry that is begun is paid, and one that is gone on with is not again.
        let mut undoing = core::mem::take(&mut self.undoing);
        loop {
            if *steps <= 0 {
                (self.pc, self.at, self.undoing) = (pc, at, undoing);
                return None;
            }
            if !undoing {
                *steps -= 1;
                // Whether what is tried fails here, or goes on at `pc` and `at`.
                let fails = match program.ops[pc as usize] {
                    Op::One(one) => match program.takes(one, text, at) {
                        Some(length) => {
                            at += length;
                            pc += 1;
                            false
                        }
                        _ => true,
                    },
                    Op::Run { one, lo, hi, how } => {
                        let mut left = *steps + isize::from(self.midway.is_some());
                        let (count, least) = self.midway.take().map_or((0, at), |own| (own.0 as u16, own.1));
                        let mut taken = Taken { at, count, least };
                        let most = if how == How::Lazy { lo } else { hi };
                        match one {
                            One::Set(set) => {
                                let set = program.set(set);
                                taken.more(text, lo, most, &mut left, |c, _| set.has(c));
                            }
                            One::Char(own) => taken.more(text, lo, most, &mut left, |c, _| c == own),
                            One::Any | One::Dot => taken.more(text, lo, most, &mut left, |_, at| program.takes(one, text, at).is_some()),
                        }
                        let Taken { count, least, .. } = taken;
                        at = taken.at;
                        *steps = left;
                        if left == 0 {
                            self.midway = Some((usize::from(count), least));
                            continue;
                        }
                        pc += 1;
                        let frames = frames.len() as u32;
                        match how {
                            _ if count < lo => {}
                            How::Greedy if at > least => trail.push(Entry::Fewer { pc, frames, least, at }),
                            How::Lazy if hi > lo => {
                                let left = if hi == MANY { MANY } else { hi - lo };
                                trail.push(Entry::More { pc: pc - 1, frames, left, at });
                            }
                            _ => {}
                        }
                        count < lo
                    }
                    Op::Assert(zero) => {
                        pc += 1;
                        !text.holds(zero, at, self.origin, program)
                    }
                    Op::Split(first, second) => {
                        trail.push(Entry::Choice { pc: second, frames: frames.len() as u32, at });
                        pc = first;
                        false
                    }
                    Op::Jump(to) => {
                        pc = to;
                        false
                    }
                    Op::Open(group) => {
                        trail.push(Entry::Open(group, regs[group as usize]));
                        regs[group as usize] = at;
                        pc += 1;
                        false
                    }
                    Op::Close(group) => {
                        let own = &mut groups[group as usize];
                        trail.push(Entry::Group(group, *own));
                        *own = (regs[group as usize], at);
                        pc += 1;
                        false
                    }
                    Op::Here(own) => {
                        trail.push(Entry::Reg(own, regs[reg(own)]));
                        regs[reg(own)] = at;
                        pc += 1;
                        false
                    }
                    Op::Loop { reg: own, body, greedy } => {
                        let out = pc + 1;
                        pc = out;
                        // A time that matched nothing would only be followed by more of them.
                        if regs[reg(own)] != at {
                            let (first, second) = if greedy { (body, out) } else { (out, body) };
                            trail.push(Entry::Choice { pc: second, frames: frames.len() as u32, at });
                            pc = first;
                        }
                        false
                    }
                    Op::Begin => {
                        trail.push(Entry::Begin(self.begin));
                        self.begin = at;
                        pc += 1;
                        false
                    }
                    Op::Mark(own, _) => {
                        let height = trail.len();
                        trail.push(Entry::Reg(own, regs[reg(own)]));
                        regs[reg(own)] = height;
                        pc += 1;
                        false
                    }
                    Op::Cut(own) => {
                        let mark = regs[reg(own)];
                        let left = reach(*steps, 1) + usize::from(self.midway.is_some());
                        let (mut kept, from) = self.midway.take().unwrap_or((mark, mark));
                        let upto = trail.len().min(from.saturating_add(left));
                        // What was changed has to be undone still when what came before is tried again.
                        for i in from..upto {
                            if !matches!(trail[i], Entry::Choice { .. } | Entry::Fewer { .. } | Entry::More { .. } | Entry::Nearer { .. }) {
                                trail.swap(kept, i);
                                kept += 1;
                            }
                        }
                        *steps = (left - (upto - from)) as isize;
                        if upto < trail.len() {
                            self.midway = Some((kept, upto));
                            continue;
                        }
                        trail.truncate(kept);
                        pc += 1;
                        false
                    }
                    Op::GoTo(own) => {
                        at = regs[reg(own)];
                        pc += 1;
                        false
                    }
                    Op::AtReg(own) => {
                        pc += 1;
                        at != regs[reg(own)]
                    }
                    Op::Back { min, max } => {
                        let from = self.midway.take().map_or(0, |own| own.0 as u32);
                        // Four for a step, and for the one that was paid.
                        let upto = max.min(from.saturating_add(u32::try_from(reach(*steps + 1, 4)).unwrap_or(u32::MAX)));
                        let mut count = from;
                        while count < upto {
                            let Some((_, length)) = text.last(at) else { break };
                            at -= length;
                            count += 1;
                        }
                        *steps -= ((count - from) as usize / 4) as isize;
                        if count == upto && upto < max {
                            *steps = 0;
                            self.midway = Some((count as usize, 0));
                            continue;
                        }
                        pc += 1;
                        if count > min {
                            trail.push(Entry::Nearer { pc, frames: frames.len() as u32, left: count - min, at });
                        }
                        count < min
                    }
                    Op::Find { name, no } => {
                        let named = &program.names.groups[name as usize];
                        let left = reach(*steps, 1) + usize::from(self.midway.is_some());
                        let from = self.midway.take().map_or(0, |own| own.0);
                        let part = &named[from..named.len().min(from.saturating_add(left.saturating_mul(4)))];
                        let set = part.iter().position(|&group| groups[group as usize] != UNSET);
                        let looked = set.map_or(part.len(), |own| own + 1);
                        *steps = left as isize - looked.div_ceil(4) as isize;
                        match set {
                            Some(own) => {
                                self.found = part[own];
                                pc += 1;
                                false
                            }
                            None if from + part.len() < named.len() => {
                                // The next turn begins with the rest, whatever is left of this one.
                                *steps = 0;
                                self.midway = Some((from + part.len(), 0));
                                continue;
                            }
                            None => {
                                pc = no;
                                no == NO_OP
                            }
                        }
                    }
                    Op::Same { group, caseless } => {
                        let (from, to) = groups[if group == FOUND { self.found } else { group } as usize];
                        let mut fails = (from, to) == UNSET;
                        if !fails {
                            let mut left = *steps + isize::from(self.midway.is_some());
                            let (mut own, mut other) = self.midway.take().unwrap_or((from, at));
                            while own < to && !fails && left > 0 {
                                // A part at once, if it is the very same.
                                let mut upto = to.min(own + 64);
                                while !text.is_boundary(upto) {
                                    upto -= 1;
                                }
                                let end = other + (upto - own);
                                if text.bytes.get(other..end) == Some(&text.bytes[own..upto]) {
                                    (own, other) = (upto, end);
                                    left -= 1;
                                    continue;
                                }
                                if !caseless {
                                    fails = true;
                                    break;
                                }
                                let mut looked = 0;
                                while own < upto && !fails {
                                    let (Some((a, length)), Some((b, longer))) = (text.next(own), text.next(other)) else {
                                        fails = true;
                                        break;
                                    };
                                    // Looking the cases of a character up takes longer.
                                    looked += if a == b || a.max(b) < 0x80 { 1 } else { 16 };
                                    fails = !alike(program, a, b);
                                    (own, other) = (own + length, other + longer);
                                }
                                left -= looked;
                            }
                            *steps = left;
                            if own < to && !fails {
                                self.midway = Some((own, other));
                                continue;
                            }
                            at = other;
                        }
                        pc += 1;
                        fails
                    }
                    Op::LineBreak => {
                        pc += 1;
                        match text.next(at) {
                            Some((0x0D, _)) if text.bytes.get(at + 1) == Some(&0x0A) => {
                                at += 2;
                                false
                            }
                            Some((c, length)) if chars::contains(program.breaks, c) => {
                                at += length;
                                false
                            }
                            _ => true,
                        }
                    }
                    Op::Zero(own) => {
                        trail.push(Entry::Reg(own, regs[reg(own)]));
                        regs[reg(own)] = 0;
                        pc += 1;
                        false
                    }
                    Op::Times { reg: own, out, lo, hi, greedy } => {
                        let count = regs[reg(own)];
                        let on = pc + 1;
                        pc = if count < usize::from(lo) {
                            on
                        } else if count >= usize::from(hi) {
                            out
                        } else {
                            let (first, second) = if greedy { (on, out) } else { (out, on) };
                            trail.push(Entry::Choice { pc: second, frames: frames.len() as u32, at });
                            first
                        };
                        false
                    }
                    Op::Count(own) => {
                        trail.push(Entry::Reg(own, regs[reg(own)]));
                        regs[reg(own)] += 1;
                        pc += 1;
                        false
                    }
                    Op::IfSet { group, no } => {
                        pc = if groups[group as usize] == UNSET { no } else { pc + 1 };
                        false
                    }
                    Op::Call(group) => {
                        // A group that calls itself before it takes a character does so for ever.
                        let mut outer = self.frame;
                        while outer != NONE && frames[outer].at == at {
                            if frames[outer].group == group {
                                return Some(Err(Limit));
                            }
                            outer = frames[outer].outer;
                            *steps -= 1;
                        }
                        *steps -= ((regs.len() + groups.len()) / 16) as isize;
                        frames.push(Frame {
                            group,
                            back: pc + 1,
                            at,
                            outer: self.frame,
                        });
                        old_regs.extend_from_slice(regs);
                        old_groups.extend_from_slice(groups);
                        trail.push(Entry::Frame(self.frame));
                        self.frame = frames.len() - 1;
                        pc = program.bodies[group as usize];
                        false
                    }
                    Op::Return(group) => {
                        pc += 1;
                        if self.frame != NONE && frames[self.frame].group == group {
                            let own = &frames[self.frame];
                            let count = regs.len();
                            *steps -= ((count + groups.len()) / 4) as isize;
                            for (i, (now, &old)) in regs.iter_mut().zip(&old_regs[self.frame * count..]).enumerate() {
                                if *now != old {
                                    trail.push(match (i as u32).checked_sub(program.groups as u32) {
                                        Some(i) => Entry::Reg(i, *now),
                                        None => Entry::Open(i as u32, *now),
                                    });
                                    *now = old;
                                }
                            }
                            for (i, (now, &old)) in groups.iter_mut().zip(&old_groups[self.frame * program.groups..]).enumerate() {
                                if *now != old {
                                    trail.push(Entry::Group(i as u32, *now));
                                    *now = old;
                                }
                            }
                            pc = own.back;
                            trail.push(Entry::Frame(self.frame));
                            self.frame = own.outer;
                        }
                        false
                    }
                    Op::Fail => true,
                    Op::Match => {
                        let rules = self.rules;
                        let unwanted = at == self.begin && (rules.never_empty || rules.nonempty && at == self.origin);
                        if !unwanted {
                            self.at = at;
                            return Some(Ok(true));
                        }
                        true
                    }
                };
                if !fails {
                    continue;
                }
                self.failures += 1;
                if self.failures > LIMIT {
                    return Some(Err(Limit));
                }
                undoing = true;
            }
            // Undoes what was done since the last choice, and takes the other side of that.
            let height = loop {
                if *steps <= 0 {
                    break None;
                }
                let Some(entry) = trail.pop() else {
                    return Some(Ok(false));
                };
                *steps -= 1;
                match entry {
                    Entry::Choice { pc: other, frames, at: place } => {
                        (pc, at) = (other, place);
                        break Some(frames as usize);
                    }
                    Entry::Fewer { pc: next, frames, least, at: place } => {
                        (pc, at) = (next, place - text.last(place).map_or(1, |(_, length)| length));
                        if at > least {
                            trail.push(Entry::Fewer { pc, frames, least, at });
                        }
                        break Some(frames as usize);
                    }
                    Entry::More { pc: run, frames, left, at: place } => {
                        let Op::Run { one, .. } = program.ops[run as usize] else { unreachable!("a run") };
                        let Some(length) = program.takes(one, text, place) else { continue };
                        (pc, at) = (run + 1, place + length);
                        if left > 1 {
                            trail.push(Entry::More { pc: run, frames, left: if left == MANY { MANY } else { left - 1 }, at });
                        }
                        break Some(frames as usize);
                    }
                    Entry::Nearer { pc: next, frames, left, at: place } => {
                        (pc, at) = (next, text.after(place));
                        if left > 1 {
                            trail.push(Entry::Nearer { pc, frames, left: left - 1, at });
                        }
                        break Some(frames as usize);
                    }
                    Entry::Group(group, old) => groups[group as usize] = old,
                    Entry::Open(group, old) => regs[group as usize] = old,
                    Entry::Begin(old) => self.begin = old,
                    Entry::Reg(own, old) => regs[reg(own)] = old,
                    Entry::Frame(old) => self.frame = old,
                }
            };
            let Some(height) = height else { continue };
            undoing = false;
            if height < frames.len() {
                frames.truncate(height);
                old_regs.truncate(height * regs.len());
                old_groups.truncate(height * groups.len());
            }
        }
    }
}

/// Whether the characters are the same but for the case.
fn alike(program: &Program, a: u32, b: u32) -> bool {
    if a == b {
        return true;
    }
    if a.max(b) < 0x80 {
        return (a as u8).eq_ignore_ascii_case(&(b as u8));
    }
    let mut cases = vec![(a, a)];
    chars::fold(&mut cases, program.unicode_case);
    chars::contains(&cases, b)
}
