//! `re`: OTP's regular expression BIFs (`re:compile/1,2`, `re:run/2,3`, `re:replace/3,4`,
//! `re:split/2,3`, `re:version/0`) with an engine of their own, so every target builds without a
//! PCRE C library.
//!
//! A compiled pattern is OTP's shape `{re_pattern, NumGroups, Unicode, UseCRLF, Ref}`; the program it
//! was compiled to is cached by its source and options. Uncompiled patterns given to
//! `run`/`replace`/`split` go through the same cache.
//!
//! Semantics follow PCRE (leftmost-first alternation, greedy and lazy quantifiers, classes,
//! anchors, `caseless`/`multiline`/`dotall`/`extended`/`ungreedy`, look-around, and
//! backreferences); without `unicode` the subject is matched byte-wise (latin-1), as PCRE
//! does without UTF.
//!
//! Soft real time: [`pcre`] reads a pattern, [`program`] and [`classes`] make a program of it, and
//! [`dfa`] or [`backtrack`] searches with that. Each of them counts what it does in steps and stops
//! when there are no more. What is around them goes on in the same way: [`input`] and [`options`] read
//! the arguments, [`patterns`] finds or makes the program, [`finder`] looks for one match after the
//! other, and [`output`] tells them. A [`Job`] is all of that for one call: when the process is out of
//! reductions the BIF traps with it (yields and is re-entered with the same arguments) and goes on from
//! there, so nothing is done twice. What was made so far is what the process, and so its scope, is
//! charged for. It is the same whatever the scope is, and however large the arguments are.

mod backtrack;
mod chars;
mod classes;
mod dfa;
mod finder;
mod input;
mod literals;
mod options;
mod output;
mod patterns;
mod pcre;
mod program;
mod search;

use crate::bif::{charge, BifResult, Exc, BIF_RE_COMPILE, BIF_RE_REPLACE, BIF_RE_RUN, BIF_RE_SPLIT, ELEMS_PER_RED};
use crate::process::Process;
use crate::term::Eterm;
use crate::{binary, bulk, heap};
use finder::{span_of, Asked, Chosen, Finder};
use input::{bytes_of, charge_bytes, is_spent, Input, Long, Sum};
use options::{CapSpec, CapType, Flags, Item, Options, Ret};
use output::{Letters, Parts, Pour, Telling, Template};
use patterns::{from_mp, make_mp, rest_of, Compiled, Fetch, Given};
pub(crate) use patterns::Patterns;
use pcre::Named;
use program::Text;
use search::{Want, UNSET};
use std::collections::BTreeSet;
use std::ops::Bound;
use std::sync::Arc;

fn a(s: &str) -> Eterm {
    crate::atom::atom(s)
}

/// The name of an atom term ("" for anything else).
fn atom_name(t: Eterm) -> &'static str {
    if t.is_atom() {
        crate::atom::name(t.atom_id()).unwrap_or("")
    } else {
        ""
    }
}

/// Steps for as long as the process has reductions: a step is a look at an op, a character or a few.
fn steps_left(p: &Process) -> isize {
    p.ctx.reds_left.clamp(1, beamc_core::abi::CONTEXT_REDS) as isize * ELEMS_PER_RED as isize
}

/// How many items `steps` allow to go through at `each` for a step.
fn reach(steps: isize, each: usize) -> usize {
    (steps.max(0) as usize).saturating_mul(each)
}

/// Charges for the steps that were taken of [`steps_left`]. What is begun is done, so there may be fewer
/// than none left: the process owes them.
fn charge_steps(p: &mut Process, had: isize, left: isize) {
    charge(p, 1 + (had - left) as i64 / ELEMS_PER_RED as i64);
}

/// Bytes of a list's items.
fn vec_size<T>(list: &Vec<T>) -> usize {
    list.capacity() * size_of::<T>()
}

/// Bytes of what is counted, with the counters.
fn arc_size<T: ?Sized>(own: &Arc<T>) -> usize {
    size_of_val(&**own) + 2 * size_of::<usize>()
}

pub(crate) fn chardata_utf8(t: Eterm, out: &mut Vec<u8>) -> Result<(), Exc> {
    crate::bif_ext::chardata_to_utf8(t, out)
}

/// The builtins.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum What {
    Compile,
    Import,
    Inspect,
    Run,
    Replace,
    Split,
}

impl What {
    fn trap(self) -> usize {
        match self {
            Self::Compile | Self::Import | Self::Inspect => BIF_RE_COMPILE,
            Self::Run => BIF_RE_RUN,
            Self::Replace => BIF_RE_REPLACE,
            Self::Split => BIF_RE_SPLIT,
        }
    }
}

/// What a call does next.
enum Stage {
    Options,
    /// `import`: whether the encoded section, whose sum this is, is the one that was exported.
    Check(Sum),
    /// Looks at the pattern.
    Pattern,
    Fetch(Box<Fetch>),
    /// The pattern is compiled.
    Compiled,
    /// `inspect`: its names, from the last to the one that was told last.
    NameList(Eterm, Option<Vec<u8>>),
    /// `compile` with `export`: the source, and the encoded section, whose sum this is.
    Export(Eterm, Eterm, Sum),
    /// The groups that are asked for, up to this one, the name of which may be being read.
    Groups(Long<Option<Named>>, Option<Input>),
    Template(Input),
    Pieces,
    Subject(Input),
    Search,
    Tell,
    Trim,
    Parts,
    Pour,
    /// The output is told as a list.
    Letters(Eterm, Letters),
}

/// How far it got.
enum Turn {
    /// To the next stage.
    Next,
    /// It takes another turn.
    Over,
    Done(Eterm),
}

/// One call, for as many turns as it takes.
struct Job {
    what: What,
    stage: Stage,
    options: Options,
    compiled: Option<Arc<Compiled>>,
    chosen: Chosen,
    want: Want,
    /// See [`Finder`].
    told: Option<BTreeSet<Named>>,
    /// For each name of several groups the one that is told of a match, and of which it is, plus one.
    picks: Vec<(usize, (usize, usize))>,
    /// Only there for `replace`.
    replacing: Option<Box<Replacing>>,
    /// A binary, once it has been read.
    subject: Eterm,
    finder: Option<Finder>,
    telling: Telling,
    parts: Parts,
    /// It fails for an option: `erl_stdlib_errors` explains that only when told, as ERTS does.
    bad_option: bool,
    /// The options say other things of newlines than the pattern, with which it cannot be searched.
    other_newlines: bool,
}

struct Replacing {
    /// The template, a binary, and what is in it.
    text: Eterm,
    template: Template,
    pour: Pour,
}

fn call(p: &mut Process, x: &[Eterm], what: What) -> BifResult {
    let mut job = match crate::bif::take_trap::<Job>(p, what.trap()) {
        Some(job) => *job,
        None => Job::new(what, x)?,
    };
    loop {
        match job.go_on(p, x) {
            Ok(Turn::Next) if !is_spent(p) => {}
            Ok(Turn::Done(told)) => return Ok(told),
            Ok(_) => return Err(crate::bif::set_trap(p, what.trap(), job)),
            Err(e) => {
                p.failure = job.bad_option.then_some(crate::process::Failure::Cause("badopt"));
                return Err(e);
            }
        }
    }
}

impl Job {
    fn new(what: What, x: &[Eterm]) -> Result<Self, Exc> {
        let (mut stage, mut options) = (Stage::Options, Eterm::NIL);
        match what {
            What::Compile => options = x.get(1).copied().unwrap_or(options),
            What::Run | What::Split => options = x.get(2).copied().unwrap_or(options),
            What::Replace => options = x.get(3).copied().unwrap_or(options),
            What::Import => options = exported(x[0])?[3],
            What::Inspect if x[1] == a("namelist") => stage = Stage::Pattern,
            What::Inspect => return Err(Exc::badarg()),
        }
        Ok(Self {
            what,
            stage,
            options: Options::new(options),
            compiled: None,
            chosen: Chosen::From(0),
            want: Want::Groups,
            told: None,
            picks: Vec::new(),
            replacing: None,
            subject: Eterm::NIL,
            finder: None,
            telling: Telling::new(),
            parts: Parts { count: 0, last: 0 },
            bad_option: false,
            other_newlines: false,
        })
    }

    fn compiled(&self) -> &Arc<Compiled> {
        self.compiled.as_ref().expect("fetched")
    }

    /// Goes on with the stage it is at.
    fn go_on(&mut self, p: &mut Process, x: &[Eterm]) -> Result<Turn, Exc> {
        let what = self.what;
        self.stage = match &mut self.stage {
            Stage::Options => {
                self.bad_option = matches!(what, What::Compile | What::Run);
                if !self.options.go_on(p, what)? {
                    return Ok(Turn::Over);
                }
                self.bad_option = false;
                match what {
                    What::Import => match sum_of_encoded(x[0])? {
                        Some(sum) => Stage::Check(sum),
                        None => Stage::Fetch(Box::new(Fetch::text(exported(x[0])?[2], self.options.flags)?)),
                    },
                    What::Compile => Stage::Fetch(Box::new(Fetch::text(x[0], self.options.flags)?)),
                    _ => return self.pattern(p, x),
                }
            }
            Stage::Check(sum) => {
                if !sum.go_on(p) {
                    return Ok(Turn::Over);
                }
                let source = imported_source(p, x[0], sum.crc)?;
                Stage::Fetch(Box::new(Fetch::text(source, self.options.flags)?))
            }
            Stage::Pattern => return self.pattern(p, x),
            Stage::Fetch(fetch) => match fetch.go_on(p)? {
                None => return Ok(Turn::Over),
                Some(Ok(c)) => {
                    self.compiled = Some(c);
                    Stage::Compiled
                }
                Some(Err((msg, offset))) => {
                    let report = what == What::Run && self.options.report_errors && from_mp(p, x[1]).is_none();
                    if what != What::Compile && !report {
                        return Err(Exc::badarg());
                    }
                    let msg = heap::make_charlist(p, &msg);
                    let mut error = heap::make_tuple(p, &[msg, Eterm::small(offset as i64)]);
                    if report {
                        error = heap::make_tuple(p, &[a("compile"), error]);
                    }
                    return Ok(Turn::Done(heap::make_tuple(p, &[a("error"), error])));
                }
            },
            Stage::Compiled => return self.begin(p, x),
            Stage::NameList(list, last) => {
                let c = self.compiled.as_ref().expect("fetched");
                let names = &c.names;
                let upto = last.as_deref().map_or(Bound::Unbounded, Bound::Excluded);
                let Some((name, &groups)) = names.by_name.range::<[u8], _>((Bound::Unbounded, upto)).next_back() else {
                    return Ok(Turn::Done(heap::make_tuple(p, &[x[1], *list])));
                };
                // OTP tells one once for each group if it was not told that they may be the same.
                let count = if c.flags.dupnames { 1 } else { names.groups[groups as usize].len() };
                let term = heap::make_binary(p, name);
                *list = heap::make_list_with_tail(p, &vec![term; count], *list);
                *last = Some(name.clone());
                charge(p, 1 + (count / ELEMS_PER_RED) as i64);
                return Ok(Turn::Next);
            }
            Stage::Export(source, encoded, sum) => {
                if !sum.go_on(p) {
                    return Ok(Turn::Over);
                }
                let mut header = [0; HEADER];
                header[..8].copy_from_slice(EXPORT_HEADER);
                header[8..12].copy_from_slice(&sum.crc.to_be_bytes());
                header[12] = BEAMRT_EXPORT_VERSION;
                header[13] = u8::from(self.options.flags.unicode);
                let header = heap::make_binary(p, &header);
                let exported = heap::make_tuple(p, &[a("re_exported_pattern"), header, *source, x[1], *encoded]);
                return Ok(Turn::Done(heap::make_tuple(p, &[a("ok"), exported])));
            }
            Stage::Groups(groups, name) => {
                let c = self.compiled.as_ref().expect("fetched");
                let CapSpec::List(items) = &self.options.spec else { unreachable!("there are items") };
                self.bad_option = true;
                let mut steps = 0;
                while let Some(item) = items.get(groups.len()) {
                    groups.push(match item {
                        Item::Group(group) => u32::try_from(*group).ok().filter(|_| *group <= c.groups).map(Named::Group),
                        Item::Name(t) if t.is_atom() => c.names.find(atom_name(*t).as_bytes()),
                        // What is no text names none.
                        Item::Name(t) if t.is_binary() && binary::as_bytes(*t).is_some() => c.names.find(bytes_of(t)),
                        Item::Name(t) => {
                            if name.is_none() {
                                *name = Some(Input::new(*t, c.flags.unicode)?);
                            }
                            let input = name.as_mut().expect("just now");
                            if !input.go_on(p)? {
                                return Ok(Turn::Over);
                            }
                            let own = c.names.find(bytes_of(&input.text()));
                            *name = None;
                            own
                        }
                    });
                    let own = groups.get(groups.len() - 1).copied().flatten();
                    if own.is_some_and(|own| own != Named::Group(0)) {
                        self.want = Want::Groups;
                    }
                    if matches!(own, Some(Named::Groups(_))) && self.picks.is_empty() {
                        self.picks = vec![(0, UNSET); c.names.groups.len()];
                    }
                    if self.options.global {
                        self.told.as_mut().expect("begun with").extend(own);
                    }
                    if crate::bif::budget_chunk(p, &mut steps) {
                        return Ok(Turn::Over);
                    }
                }
                self.bad_option = false;
                self.chosen = Chosen::List(std::mem::take(groups));
                return self.read(p, x);
            }
            Stage::Template(input) => {
                if !input.go_on(p)? {
                    return Ok(Turn::Over);
                }
                let own = Replacing { text: input.text(), template: Template::default(), pour: Pour::default() };
                self.replacing = Some(Box::new(own));
                Stage::Pieces
            }
            Stage::Pieces => {
                let own = self.replacing.as_mut().expect("a template");
                if !own.template.go_on(p, bytes_of(&own.text)) {
                    return Ok(Turn::Over);
                }
                self.want = if own.template.groups { Want::Groups } else { Want::Whole };
                return self.read(p, x);
            }
            Stage::Subject(input) => {
                if !input.go_on(p)? {
                    return Ok(Turn::Over);
                }
                self.subject = input.text();
                return self.search(p, x);
            }
            Stage::Search => return self.look(p, x),
            Stage::Tell => return Ok(self.tell(p)),
            Stage::Trim => {
                let finder = self.finder.as_ref().expect("searched with");
                if !self.parts.trim(p, finder, bytes_of(&self.subject).len(), self.options.group) {
                    return Ok(Turn::Over);
                }
                Stage::Parts
            }
            Stage::Parts => {
                let finder = self.finder.as_ref().expect("searched with");
                let c = &finder.compiled;
                let text = (bytes_of(&self.subject), c.flags.unicode);
                let ty = if self.options.ret == Ret::List { CapType::List } else { CapType::Binary };
                let parts = self.parts;
                let items = |p: &mut Process, i| {
                    charge(p, 1);
                    parts.items(finder, i)
                };
                let span = |_: &mut Process, i, item| Parts::span(finder, text.0.len(), i, item);
                let told = self.telling.go_on(p, (self.subject, text, ty), self.options.group, parts.count, items, span);
                return Ok(told.map_or(Turn::Over, Turn::Done));
            }
            Stage::Pour => {
                let finder = self.finder.as_ref().expect("searched with");
                let own = self.replacing.as_mut().expect("a template");
                if !own.pour.go_on(p, finder, bytes_of(&self.subject), (&own.template, bytes_of(&own.text)))? || !own.pour.out.flatten(p)? {
                    return Ok(Turn::Over);
                }
                let out = std::mem::take(&mut own.pour.out).into_vec();
                let out = heap::make_binary_from_vec(p, out);
                return Ok(self.replaced(out));
            }
            Stage::Letters(whole, letters) => {
                let c = self.compiled.as_ref().expect("fetched");
                let told = letters.go_on(p, (bytes_of(whole), c.flags.unicode));
                return Ok(told.map_or(Turn::Over, Turn::Done));
            }
        };
        Ok(Turn::Next)
    }

    // A short call goes from one of these to the next, each a little work, without coming back to `go_on`.

    fn pattern(&mut self, p: &mut Process, x: &[Eterm]) -> Result<Turn, Exc> {
        let pattern = x[usize::from(self.what != What::Inspect)];
        let extra = self.options.flags;
        // `^` and `$` may match elsewhere than they do in the compiled pattern.
        let own_flags = |own: Flags| Flags { anchored: own.anchored || extra.anchored, notbol: extra.notbol, noteol: extra.noteol, ..own };
        self.stage = Stage::Fetch(Box::new(match from_mp(p, pattern) {
            Some(Given::Compiled(c)) => {
                let flags = own_flags(c.flags);
                if flags == c.flags {
                    self.compiled = Some(c);
                    return self.begin(p, x);
                }
                Fetch::like(c, flags)
            }
            Some(Given::Source(source, flags)) => Fetch::text(source, own_flags(flags))?,
            None if self.what == What::Inspect => return Err(Exc::badarg()),
            None => Fetch::text(pattern, extra)?,
        }));
        Ok(Turn::Next)
    }

    /// What is done with the compiled pattern.
    fn begin(&mut self, p: &mut Process, x: &[Eterm]) -> Result<Turn, Exc> {
        let c = self.compiled.as_ref().expect("fetched");
        self.stage = match self.what {
            What::Compile if self.options.export => {
                // No longer than any source is.
                let encoded = [&ENCODED[..], &c.src].concat();
                charge_bytes(p, 2 * encoded.len());
                let source = heap::make_binary(p, &c.src);
                let encoded = heap::make_binary_from_vec(p, encoded);
                Stage::Export(source, encoded, Sum::new(encoded))
            }
            What::Compile => {
                let own = make_mp(p, Arc::clone(c))?;
                return Ok(Turn::Done(heap::make_tuple(p, &[a("ok"), own])));
            }
            What::Import => return make_mp(p, Arc::clone(c)).map(Turn::Done),
            What::Inspect => Stage::NameList(Eterm::NIL, None),
            What::Run | What::Replace | What::Split => {
                let options = &self.options;
                // A precompiled pattern's mode cannot be switched to Unicode at run time, nor can its newline
                // convention and \R meaning be changed. Where OTP looks for many matches it compiles the pattern
                // first, too, so that what it says itself has to be what the options say; but it sees that only
                // when it searches, see `search`.
                let others = options.newline.is_some_and(|nl| nl != c.newline) || options.bsr_anycrlf.is_some_and(|b| b != c.bsr_anycrlf);
                let many = options.global || self.what == What::Split;
                self.other_newlines = many && others;
                let unicode = options.flags.unicode && !c.flags.unicode;
                if unicode && self.what != What::Split || !many && others && from_mp(p, x[1]).is_some() {
                    return Err(Exc::badarg());
                }
                charge(p, 10);
                match (self.what, &options.spec) {
                    (What::Replace, _) => Stage::Template(Input::new(x[2], c.flags.unicode)?),
                    (_, CapSpec::List(items)) if items.len() > 0 => {
                        self.want = Want::Whole;
                        self.told = Some(BTreeSet::new());
                        Stage::Groups(Long::default(), None)
                    }
                    (_, spec) => {
                        self.chosen = match spec {
                            CapSpec::All => Chosen::From(0),
                            CapSpec::AllButFirst => Chosen::From(1),
                            CapSpec::First => Chosen::List(Long::of([Some(Named::Group(0))])),
                            // Without named groups `all_names` captures nothing.
                            CapSpec::AllNames if !c.names.is_empty() => {
                                charge(p, (c.names.groups.len() / ELEMS_PER_RED) as i64);
                                self.picks = vec![(0, UNSET); c.names.groups.len()];
                                Chosen::List(Long::of(c.names.by_name.values().map(|&at| Some(c.names.named(at)))))
                            }
                            CapSpec::AllNames | CapSpec::None | CapSpec::List(_) => Chosen::None,
                        };
                        // All the others that are told are in a list, too.
                        self.told = match &self.chosen {
                            Chosen::List(groups) if options.global => Some((0..groups.len()).filter_map(|i| *groups.get(i)?).collect()),
                            _ => None,
                        };
                        self.want = match (&self.chosen, spec) {
                            // Where the match begins has to be known.
                            (Chosen::None, _) if c.flags.firstline => Want::Whole,
                            (Chosen::None, _) => Want::Whether,
                            (_, CapSpec::First) => Want::Whole,
                            _ => Want::Groups,
                        };
                        return self.read(p, x);
                    }
                }
            }
        };
        Ok(Turn::Next)
    }

    /// Begins to read the subject.
    fn read(&mut self, p: &mut Process, x: &[Eterm]) -> Result<Turn, Exc> {
        let mut input = Input::new(x[0], self.compiled().flags.unicode)?;
        if input.go_on(p)? {
            self.subject = input.text();
            return self.search(p, x);
        }
        self.stage = Stage::Subject(input);
        Ok(Turn::Over)
    }

    /// The subject has been read.
    fn search(&mut self, p: &mut Process, x: &[Eterm]) -> Result<Turn, Exc> {
        let options = &self.options;
        let splits = self.what == What::Split;
        // Nothing is searched from behind the end, nor to split what is empty.
        let (length, unicode) = (bytes_of(&self.subject).len(), options.flags.unicode && !self.compiled().flags.unicode);
        if (self.other_newlines && options.offset <= length || unicode) && !(splits && length == 0) {
            return Err(Exc::badarg());
        }
        // As in OTP: where more matches than one are looked for, there are none after the end.
        if options.offset > 0 {
            let (c, bytes) = (self.compiled(), bytes_of(&self.subject));
            let text = Text::new(bytes, c.flags.unicode, c.newline);
            if options.offset > bytes.len() && !splits && !options.global || !text.is_boundary(options.offset) {
                return Err(Exc::badarg());
            }
        }
        let most = match options.parts {
            Some(parts) => parts - 1,
            None if splits || options.global => usize::MAX,
            None => 1,
        };
        let asked = Asked {
            offset: options.offset,
            notempty: options.notempty,
            notempty_atstart: options.notempty_atstart,
            want: self.want,
            most,
            splits,
        };
        self.finder = Some(Finder::new(Arc::clone(self.compiled()), asked, self.told.take()));
        self.look(p, x)
    }

    fn look(&mut self, p: &mut Process, x: &[Eterm]) -> Result<Turn, Exc> {
        let finder = self.finder.as_mut().expect("searched with");
        if !finder.go_on(p, bytes_of(&self.subject)) {
            self.stage = Stage::Search;
            return Ok(Turn::Over);
        }
        self.found(p, x)
    }

    /// All matches have been found.
    fn found(&mut self, p: &mut Process, x: &[Eterm]) -> Result<Turn, Exc> {
        let finder = self.finder.as_ref().expect("searched with");
        self.stage = match self.what {
            What::Split if bytes_of(&self.subject).is_empty() => return Ok(Turn::Done(Eterm::NIL)),
            What::Split => {
                self.parts = Parts::new(finder);
                if self.options.trim { Stage::Trim } else { Stage::Parts }
            }
            What::Replace if finder.count == 0 => {
                if self.options.ret == Ret::Iodata {
                    return Ok(Turn::Done(x[0]));
                }
                return Ok(self.replaced(self.subject));
            }
            What::Replace if self.replacing.as_ref().is_some_and(|own| own.template.bad) => return Err(Exc::badarg()),
            What::Replace => {
                self.replacing.as_mut().expect("a template").pour.out = bulk::OutBuf::new(bulk::exact_vec(bytes_of(&self.subject).len())?);
                Stage::Pour
            }
            _ if finder.count == 0 && finder.gave_up && self.options.report_errors => {
                return Ok(Turn::Done(heap::make_tuple(p, &[a("error"), a("match_limit")])));
            }
            _ if finder.count == 0 => return Ok(Turn::Done(crate::atom!("nomatch"))),
            _ if matches!(self.chosen, Chosen::None) => return Ok(Turn::Done(crate::atom!("match"))),
            _ => return Ok(self.tell(p)),
        };
        Ok(Turn::Next)
    }

    /// Tells the groups of the matches.
    fn tell(&mut self, p: &mut Process) -> Turn {
        let finder = self.finder.as_ref().expect("searched with");
        let c = &finder.compiled;
        let text = (bytes_of(&self.subject), c.flags.unicode);
        let (chosen, picks) = (&self.chosen, &mut self.picks);
        let whole = (self.subject, text, self.options.ty);
        let all = match chosen {
            Chosen::From(first) => {
                let items = |p: &mut Process, i| {
                    let row = finder.row(i);
                    let last = row.iter().rposition(|&span| span != UNSET).unwrap_or(0);
                    charge(p, 1 + ((row.len() - last) / ELEMS_PER_RED) as i64);
                    (last + 1).saturating_sub(*first)
                };
                self.telling.go_on(p, whole, true, finder.count, items, |_: &mut Process, i, item| finder.row(i)[first + item])
            }
            Chosen::List(groups) => {
                let span = |p: &mut Process, i, item| match groups.get(item).copied().flatten() {
                    Some(Named::Group(group)) => finder.found(i, group as usize),
                    Some(Named::Groups(name)) => {
                        let pick = &mut picks[name as usize];
                        if pick.0 != i + 1 {
                            let mut looked = 0;
                            *pick = (i + 1, span_of(&c.names, Named::Groups(name), finder.row(i), &mut looked));
                            charge(p, (looked / ELEMS_PER_RED) as i64);
                        }
                        pick.1
                    }
                    None => UNSET,
                };
                let items = |p: &mut Process, _| {
                    charge(p, 1);
                    groups.len()
                };
                self.telling.go_on(p, whole, true, finder.count, items, span)
            }
            Chosen::None => unreachable!("a match is all that is told"),
        };
        match all {
            None => {
                self.stage = Stage::Tell;
                Turn::Over
            }
            Some(all) => {
                let told = if self.options.global { all } else { all.head() };
                Turn::Done(heap::make_tuple(p, &[crate::atom!("match"), told]))
            }
        }
    }

    /// `out`, a binary, is what `replace` made.
    fn replaced(&mut self, out: Eterm) -> Turn {
        if self.options.ret != Ret::List {
            return Turn::Done(out);
        }
        self.stage = Stage::Letters(out, Letters::new((0, bytes_of(&out).len())));
        Turn::Next
    }
}

// ------------------------------------------------------------------------------------------
// re:compile/1,2 and re:import/1
// ------------------------------------------------------------------------------------------

const EXPORT_HEADER: &[u8; 8] = b"re-PCRE2";
/// [`EXPORT_HEADER`], the CRC-32 of the encoded section, its version and whether it is Unicode.
const HEADER: usize = 14;
const PCRE2_EXPORT_VERSION: u8 = 1;
/// Encoding version of beamrt's own encoded section (OTP falls back to the source for any
/// version it does not know, and so does beamrt).
const BEAMRT_EXPORT_VERSION: u8 = 0xBE;
/// What beamrt's own encoded section begins with, before the pattern source: magic
/// ("BERE", big-endian), major (big-endian), minor (little-endian), a reserved byte. The layout of
/// the first 8 bytes follows the PCRE2 serialization header, so tools that patch those fields work on
/// both.
const ENCODED: &[u8; 9] = b"BERE\0\x01\0\0\0";

/// `{re_exported_pattern, Header, Source, Options, Encoded}`.
fn exported(t: Eterm) -> Result<&'static [Eterm], Exc> {
    let own = if t.is_tuple() { t.tuple_elems() } else { &[] };
    match own {
        [tag, header, source, _, _] if *tag == a("re_exported_pattern") && header.is_binary() && source.is_binary() => Ok(own),
        _ => Err(Exc::badarg()),
    }
}

fn export_header(t: Eterm) -> Result<[u8; HEADER], Exc> {
    let mut header = [0; HEADER];
    if binary::byte_size(t) < HEADER as u64 {
        return Err(Exc::badarg());
    }
    bulk::copy_into(t, 0, &mut header);
    if header.starts_with(EXPORT_HEADER) { Ok(header) } else { Err(Exc::badarg()) }
}

/// The encoded section of an exported pattern, if it is of a version that is known, to be summed up.
fn sum_of_encoded(t: Eterm) -> Result<Option<Sum>, Exc> {
    let own = exported(t)?;
    match export_header(own[1])?[12] {
        PCRE2_EXPORT_VERSION | BEAMRT_EXPORT_VERSION if own[4].is_binary() => Ok(Some(Sum::new(own[4]))),
        PCRE2_EXPORT_VERSION | BEAMRT_EXPORT_VERSION => Err(Exc::badarg()),
        _ => Ok(None),
    }
}

/// The source of an exported pattern, the encoded section of which has the sum `crc`: what is in that, if
/// it is this build's, else OTP's portable source fallback.
fn imported_source(p: &mut Process, t: Eterm, crc: u32) -> Result<Eterm, Exc> {
    let own = exported(t)?;
    let header = export_header(own[1])?;
    if header[8..12] != crc.to_be_bytes() {
        return Err(Exc::badarg());
    }
    let mut first = [0; ENCODED.len()];
    if header[12] == BEAMRT_EXPORT_VERSION && binary::byte_size(own[4]) >= first.len() as u64 {
        bulk::copy_into(own[4], 0, &mut first);
        if first == *ENCODED {
            return Ok(rest_of(p, own[4], first.len()));
        }
    }
    Ok(own[2])
}

pub fn compile(p: &mut Process, x: &[Eterm]) -> BifResult {
    call(p, x, What::Compile)
}

/// Imports OTP's portable regex representation through its source fallback.
pub fn import(p: &mut Process, x: &[Eterm]) -> BifResult {
    call(p, x, What::Import)
}

pub fn inspect(p: &mut Process, x: &[Eterm]) -> BifResult {
    call(p, x, What::Inspect)
}

pub fn run(p: &mut Process, x: &[Eterm]) -> BifResult {
    call(p, x, What::Run)
}

pub fn internal_run(p: &mut Process, x: &[Eterm]) -> BifResult {
    if x[3] != Eterm::TRUE && x[3] != Eterm::FALSE {
        return Err(Exc::badarg());
    }
    // OTP's FirstCall flag lets PCRE skip repeated UTF-8 validation. The Rust
    // matcher validates its input regardless.
    run(p, &x[..3])
}

pub fn replace(p: &mut Process, x: &[Eterm]) -> BifResult {
    call(p, x, What::Replace)
}

pub fn split(p: &mut Process, x: &[Eterm]) -> BifResult {
    call(p, x, What::Split)
}

/// `re:version/0`.
pub fn version(p: &mut Process, _: &[Eterm]) -> BifResult {
    // The PCRE2 release whose syntax and semantics the front end follows, in
    // `re:version/0`'s "MAJ.MIN YYYY-MM-DD" form.
    Ok(heap::make_binary(p, b"10.45 2025-02-05"))
}

#[cfg(test)]
mod tests;
