//! The options of the builtins. They are read once, some in a turn, and what is read of them is kept.

use super::input::Long;
use super::{a, atom_name, pcre, What};
use crate::bif::{budget_chunk, Exc};
use crate::process::Process;
use crate::term::Eterm;

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(super) struct Flags {
    pub caseless: bool,
    pub multiline: bool,
    pub dotall: bool,
    pub extended: bool,
    pub ungreedy: bool,
    pub unicode: bool,
    pub anchored: bool,
    pub no_auto_capture: bool,
    pub dupnames: bool,
    pub dollar_endonly: bool,
    pub ucp: bool,
    pub firstline: bool,
    pub never_utf: bool,
    pub bsr_anycrlf: bool,
    pub newline: pcre::Newline,
    /// Run options that change what `^` / `$` may match (a pattern variant is compiled).
    pub notbol: bool,
    pub noteol: bool,
}

impl Flags {
    /// All of them.
    pub(super) fn bits(&self) -> u32 {
        [
            self.caseless,
            self.multiline,
            self.dotall,
            self.extended,
            self.ungreedy,
            self.unicode,
            self.anchored,
            self.no_auto_capture,
            self.dupnames,
            self.dollar_endonly,
            self.ucp,
            self.firstline,
            self.never_utf,
            self.bsr_anycrlf,
            self.notbol,
            self.noteol,
        ]
        .into_iter()
        .fold(self.newline as u32, |bits, flag| bits << 1 | u32::from(flag))
    }

    /// Flags of a pattern term written by an earlier beamrt (first eight options only).
    pub(super) fn from_bits(b: u8) -> Flags {
        Flags {
            caseless: b & 1 != 0,
            multiline: b & 2 != 0,
            dotall: b & 4 != 0,
            extended: b & 8 != 0,
            ungreedy: b & 16 != 0,
            unicode: b & 32 != 0,
            anchored: b & 64 != 0,
            no_auto_capture: b & 128 != 0,
            ..Flags::default()
        }
    }

    /// Applies one compile option; `Ok(false)` if `o` is not a compile option.
    fn apply(&mut self, o: Eterm) -> Result<bool, Exc> {
        if o.is_atom() {
            match atom_name(o) {
                "caseless" => self.caseless = true,
                "multiline" => self.multiline = true,
                "dotall" => self.dotall = true,
                "extended" => self.extended = true,
                "ungreedy" => self.ungreedy = true,
                "unicode" => self.unicode = true,
                "anchored" => self.anchored = true,
                "no_auto_capture" => self.no_auto_capture = true,
                "dupnames" => self.dupnames = true,
                "dollar_endonly" => self.dollar_endonly = true,
                "ucp" => self.ucp = true,
                "firstline" => self.firstline = true,
                "never_utf" => self.never_utf = true,
                "bsr_anycrlf" => self.bsr_anycrlf = true,
                "bsr_unicode" => self.bsr_anycrlf = false,
                // Optimisation hints with no effect on the result.
                "no_start_optimize" | "optimize" => {}
                _ => return Ok(false),
            }
            return Ok(true);
        }
        if o.is_tuple() && o.tuple_elems().len() == 2 && o.tuple_elems()[0] == a("newline") {
            self.newline = match atom_name(o.tuple_elems()[1]) {
                "lf" => pcre::Newline::Lf,
                "cr" => pcre::Newline::Cr,
                "crlf" => pcre::Newline::CrLf,
                "anycrlf" => pcre::Newline::AnyCrLf,
                "any" => pcre::Newline::Any,
                "nul" => pcre::Newline::Nul,
                _ => return Err(Exc::badarg()),
            };
            return Ok(true);
        }
        Ok(false)
    }

    pub(super) fn pcre_options(&self) -> pcre::Options {
        pcre::Options {
            caseless: self.caseless,
            multiline: self.multiline,
            dotall: self.dotall,
            extended: self.extended,
            ungreedy: self.ungreedy,
            unicode: self.unicode,
            no_auto_capture: self.no_auto_capture,
            dupnames: self.dupnames,
            dollar_endonly: self.dollar_endonly,
            ucp: self.ucp,
            newline: self.newline,
            bsr_anycrlf: self.bsr_anycrlf,
            never_utf: self.never_utf,
            notempty: false,
            notempty_atstart: false,
            notbol: self.notbol,
            noteol: self.noteol,
        }
    }
}

#[derive(Clone, Copy, PartialEq)]
pub(super) enum CapType {
    Index,
    List,
    Binary,
}

pub(super) enum CapSpec {
    All,
    AllButFirst,
    First,
    None,
    AllNames,
    List(Long<Item>),
}

/// A group that is asked for.
pub(super) enum Item {
    Group(usize),
    /// Its name, as it was given.
    Name(Eterm),
}

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Ret {
    Iodata,
    List,
    Binary,
}

pub(super) struct Options {
    pub flags: Flags,
    pub export: bool,
    pub global: bool,
    pub offset: usize,
    pub notempty: bool,
    pub notempty_atstart: bool,
    pub spec: CapSpec,
    pub ty: CapType,
    /// `{newline, NL}` / `bsr_*` given to run: must match the compiled pattern.
    pub newline: Option<pcre::Newline>,
    pub bsr_anycrlf: Option<bool>,
    /// `report_errors`: a compile error is returned as `{error, {compile, Err}}`.
    pub report_errors: bool,
    pub ret: Ret,
    /// `split`: so many parts at most, without those that are empty at the end; in lists of the
    /// parts and the groups after them.
    pub parts: Option<usize>,
    pub trim: bool,
    pub group: bool,
    /// The options that have not been read yet.
    rest: Eterm,
    /// The groups that have not been read yet of those the last `capture` asks for.
    asked: Eterm,
}

impl Options {
    pub(super) fn new(list: Eterm) -> Self {
        Self {
            flags: Flags::default(),
            export: false,
            global: false,
            offset: 0,
            notempty: false,
            notempty_atstart: false,
            spec: CapSpec::All,
            ty: CapType::Index,
            newline: None,
            bsr_anycrlf: None,
            report_errors: false,
            ret: Ret::Iodata,
            parts: None,
            trim: false,
            group: false,
            rest: list,
            asked: Eterm::NIL,
        }
    }

    /// Goes on reading them; false when it takes another turn.
    pub(super) fn go_on(&mut self, p: &mut Process, what: What) -> Result<bool, Exc> {
        let mut steps = 0;
        loop {
            if self.asked.is_cons() {
                let item = self.asked.head();
                self.asked = self.asked.tail();
                let CapSpec::List(items) = &mut self.spec else { unreachable!("it is being read") };
                items.push(if let Some(n) = item.as_small() {
                    Item::Group(usize::try_from(n).map_err(|_| Exc::badarg())?)
                } else if item.is_atom() || item.is_binary() || item.is_cons() {
                    Item::Name(item)
                } else {
                    return Err(Exc::badarg());
                });
            } else if !self.asked.is_nil() {
                return Err(Exc::badarg());
            } else if self.rest.is_cons() {
                self.option(self.rest.head(), what)?;
                self.rest = self.rest.tail();
            } else if self.rest.is_nil() {
                return Ok(true);
            } else {
                return Err(Exc::badarg());
            }
            if budget_chunk(p, &mut steps) {
                return Ok(false);
            }
        }
    }

    fn option(&mut self, o: Eterm, what: What) -> Result<(), Exc> {
        if self.flags.apply(o)? {
            if o.is_tuple() {
                self.newline = Some(self.flags.newline);
            } else if matches!(atom_name(o), "bsr_anycrlf" | "bsr_unicode") {
                self.bsr_anycrlf = Some(self.flags.bsr_anycrlf);
            }
            return Ok(());
        }
        let searches = matches!(what, What::Run | What::Replace | What::Split);
        if o.is_atom() {
            match atom_name(o) {
                "export" if !searches => self.export = true,
                "notempty" if searches => self.notempty = true,
                "notempty_atstart" if searches => self.notempty_atstart = true,
                "notbol" if searches => self.flags.notbol = true,
                "noteol" if searches => self.flags.noteol = true,
                "global" if matches!(what, What::Run | What::Replace) => self.global = true,
                "report_errors" if what == What::Run => self.report_errors = true,
                "trim" if what == What::Split => (self.parts, self.trim) = (None, true),
                "group" if what == What::Split => self.group = true,
                _ => return Err(Exc::badarg()),
            }
            return Ok(());
        }
        let own = if o.is_tuple() && searches { o.tuple_elems() } else { &[] };
        let &[key, value, ref more @ ..] = own else {
            return Err(Exc::badarg());
        };
        let count = || value.as_small().and_then(|n| usize::try_from(n).ok()).ok_or_else(Exc::badarg);
        match (atom_name(key), more) {
            ("offset", []) => self.offset = count()?,
            ("match_limit" | "match_limit_recursion", []) => {
                u32::try_from(count()?).map_err(|_| Exc::badarg())?;
            }
            ("capture", [] | [_]) if what == What::Run => {
                self.spec = match atom_name(value) {
                    "all" => CapSpec::All,
                    "all_but_first" => CapSpec::AllButFirst,
                    "first" => CapSpec::First,
                    "none" => CapSpec::None,
                    "all_names" => CapSpec::AllNames,
                    _ => {
                        self.asked = value;
                        CapSpec::List(Long::default())
                    }
                };
                self.ty = match more.first().map(|&ty| atom_name(ty)) {
                    None | Some("index") => CapType::Index,
                    Some("list") => CapType::List,
                    Some("binary") => CapType::Binary,
                    _ => return Err(Exc::badarg()),
                };
            }
            ("return", []) if what != What::Run => {
                self.ret = match atom_name(value) {
                    "iodata" => Ret::Iodata,
                    "list" => Ret::List,
                    "binary" => Ret::Binary,
                    _ => return Err(Exc::badarg()),
                }
            }
            ("parts", []) if what == What::Split => {
                self.parts = if value == a("infinity") { None } else { Some(count()?).filter(|&parts| parts > 0) };
                self.trim = self.parts.is_none() && value != a("infinity");
            }
            _ => return Err(Exc::badarg()),
        }
        Ok(())
    }
}
