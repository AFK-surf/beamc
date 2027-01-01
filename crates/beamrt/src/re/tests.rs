use super::*;

type Match = Vec<Option<(usize, usize)>>;

/// Compiled in turns of `steps`, whether or not there is one already.
fn made(src: &[u8], flags: Flags, steps: usize) -> Result<(Engine, Pattern), CompileError> {
    let mut compiling = begin(src, flags)?;
    loop {
        if let Some(made) = compiling.go_on(&mut { steps }) {
            return made.map_err(|e| (e.msg, e.offset));
        }
    }
}

fn compile_src(src: &[u8], flags: Flags) -> Result<Arc<Compiled>, CompileError> {
    match cached_pattern(src, flags) {
        Some(c) => Ok(c),
        None => made(src, flags, 7).map(|(engine, pattern)| keep_pattern(src, flags, Compiled::new(src, flags, engine, pattern))),
    }
}

/// Every match there is of what is `asked` for, found in turns of `steps`.
fn matches(c: &Arc<Compiled>, subj: &[u8], asked: Asked, steps: usize) -> Vec<Match> {
    let subject = Subject { own: Some(subj.to_vec()), checked: usize::MAX };
    let mut finder = Finder::over(Arc::clone(c), subject, asked);
    for _ in 0..1_000_000 {
        if finder.done {
            break;
        }
        finder.step(Eterm::NIL, &mut { steps });
    }
    let src = String::from_utf8_lossy(&c.src);
    assert!(finder.done, "{src:?} gets on with {steps}");
    assert_ne!(finder.gave_up, Some(GaveUp::Limit), "not that many choices");
    let group = |&own| if own == UNSET { None } else { Some(own) };
    let mut all: Vec<Match> = (0..finder.count).map(|i| finder.found(i).iter().map(group).collect()).collect();
    // No match begins before the one before it ends, nor does any part end before it begins.
    let mut from = asked.offset;
    for own in &all {
        let (begin, end) = own[0].expect("the match");
        assert!(from <= begin && own.iter().flatten().all(|part| part.0 <= part.1 && part.1 <= subj.len()), "{src:?}: {own:?}");
        from = end;
    }
    if finder.gave_up.is_some() {
        all.push(Match::new());
    }
    all
}

fn asked(offset: usize, most: usize) -> Asked {
    Asked { offset, notempty: false, notempty_atstart: false, want: Want::Groups, most, splits: false }
}

fn next_match(c: &Arc<Compiled>, subj: &[u8], at: usize) -> Option<Match> {
    matches(c, subj, asked(at, 1), usize::MAX).pop()
}

fn spans(src: &str, flags: Flags, subj: &str) -> Vec<(usize, usize)> {
    let c = compile_src(src.as_bytes(), flags).unwrap_or_else(|e| panic!("{src}: {e:?}"));
    matches(&c, subj.as_bytes(), asked(0, usize::MAX), usize::MAX).iter().map(|m| m[0].unwrap()).collect()
}

/// A pattern compiled twice: at once, and step by step, so that it backtracks even if it can do without.
struct Ways {
    own: Arc<Compiled>,
    other: Arc<Compiled>,
}

fn ways(src: &[u8], flags: Flags) -> Option<Ways> {
    let (engine, pattern) = made(src, flags, usize::MAX).ok()?;
    let own = Compiled::new(src, flags, engine, pattern);
    let (engine, pattern) = made(src, flags, 1).expect("as at once");
    assert_eq!(engine.is_regular(), own.engine.is_regular());
    let engine = if engine.is_regular() { engine.backtracking() } else { engine };
    let other = Compiled::new(src, flags, engine, pattern);
    assert!(!Arc::ptr_eq(&own, &other) && !other.engine.is_regular());
    Some(Ways { own, other })
}

/// Has every way to search `subj` find the same, from its midst on as well: all at once or in the smallest
/// steps, and by backtracking.
fn assert_one_answer(Ways { own, other }: &Ways, subj: &[u8]) {
    let flags = own.flags;
    let places = [0, subj.len() / 2].into_iter().filter(|&at| !own.flags.unicode || at == subj.len() || subj[at] & 0xC0 != 0x80);
    for offset in places {
        for (notempty, notempty_atstart) in [(false, false), (true, false), (false, true)] {
            for most in [1, usize::MAX] {
                let asked = Asked { notempty, notempty_atstart, ..asked(offset, most) };
                let told = || {
                    let (src, subj) = (String::from_utf8_lossy(&own.src), String::from_utf8_lossy(subj));
                    format!("{src:?} on {subj:?} from {offset}, {notempty} {notempty_atstart}, {flags:?}")
                };
                let found = matches(own, subj, asked, usize::MAX);
                assert_eq!(matches(own, subj, asked, 1), found, "{}", told());
                assert_eq!(matches(other, subj, asked, 1), found, "{}", told());
                let whole = |found: &[Match]| found.iter().map(|m| m.first().copied()).collect::<Vec<_>>();
                let less = matches(own, subj, Asked { want: Want::Whole, ..asked }, usize::MAX);
                assert_eq!(whole(&less), whole(&found), "{}", told());
                // Where it begins has to be known for this option.
                let any = Asked { want: if flags.firstline { Want::Whole } else { Want::Whether }, ..asked };
                let mut finder = Finder::over(Arc::clone(own), Subject { own: Some(subj.to_vec()), checked: usize::MAX }, any);
                while !finder.done {
                    finder.step(Eterm::NIL, &mut 2);
                }
                assert_eq!(finder.count != 0, found.first().is_some_and(|m| !m.is_empty()), "{}", told());
            }
        }
    }
}

#[test]
fn a_global_search_finds_what_otp_finds_after_an_empty_match() {
    for (src, subj, expected) in [
        ("|a", "aab", &[(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (3, 3)][..]),
        ("a??", "xab", &[(0, 0), (1, 1), (1, 2), (2, 2), (3, 3)]),
        ("|ab", "aab", &[(0, 0), (1, 1), (1, 3), (3, 3)]),
        ("a??b?", "aab", &[(0, 0), (0, 1), (1, 1), (1, 3), (3, 3)]),
        (r"\b|a", "aab", &[(0, 0), (0, 1), (1, 2), (3, 3)]),
        ("(?=a)|a", "aab", &[(0, 0), (0, 1), (1, 1), (1, 2)]),
        (r"$|\n", "a\n", &[(1, 1), (1, 2), (2, 2)]),
        (r"\Z", "\n", &[(0, 0), (1, 1)]),
        (".*?", "abc", &[(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3), (3, 3)]),
        ("(?:|a)(?:|b)", "ab", &[(0, 0), (0, 1), (1, 1), (1, 2), (2, 2)]),
    ] {
        let found = spans(src, Flags::default(), subj);
        assert_eq!(found, expected, "{src}");
    }
}

#[test]
fn every_way_to_search_finds_the_same() {
    let patterns: &[&str] = &[
        "", "a", "abc", "a*", "a*?", "a+b", "a{2,3}", "a{2,3}?", "a{2}", "(a)|b", "(a|ab)(c|bcd)(d*)", "[a-c]+x", "[^a]", ".", ".*",
        "^a", "a$", r"\Aa|b\z", r"\bfoo\b", r"\Boo", r"\w+", r"\s+", r"\d{1,3}", r"(\w+)=\1", r"(?i)AbC", r"(?i:a)b", "(?=a)", "(?!a).",
        "a(?=b)", "a(?!b)", "(?<=a)b", "(?<!a)b", "(?<=a|bc)d", "(?<!a|bc)d", "(?>a+)b", "a++b", "a*+a", "(?>a|ab)c", "(a|b)*c", "(a*)*", "(a*)+",
        "(?:a*)*b", "(a|b)*?c", "(abc|)+", "(a)?b", "((a)|b)+", r"a\Kb", r"\Ga", "(?(1)a|b)", "(a)?(?(1)b|c)", r"\((?:[^()]++|(?R))*\)", "(a(?1)?b)",
        "(?|(a)|(b))c", r"x\Rz", "(?m)^b$", "(?s)a.b", "a.b", "(?x) a b # c", r"\Z", r"foo\Z", r"(a|b)(?1)", r"(?:a?){3}a{3}", "(?:a|b|c|d)+?d", "(a+|b+)+c",
        r"(?i)(ab)\1", "[[:alpha:]]+", r"[\w-]+@\w+", r"(?=(\w+))\1:", r"(?<n>a)\k<n>", "(?:(a)|b)(?(1)c|d)", "(a?)*?b", "(?:){3}a", "(a|b|){2,4}c", "a|", "|a",
        // The way back goes on for long after where the match begins.
        "(ca*)?b", "(?:c[ab]*)?(b)", "((c)[^c]*|b)$", "(?:c[^d]*)?(b*)(?=)",
        "(?:a{0,2}){2}b", "(?=a*b)a", r"(?<=\ba)b", "[a-z]{2,}?b", r"\x{e9}", "(?!)", "(*FAIL)|a", "x*(?!y)",
        // What backtracks and takes more than a step: to compare, to forget choices, and to undo.
        r"(?i)(a+)b\1", r"(?i)(\w+) \w+ \1", r"(\w+) \w+ \1$", "(?>(a|b)*)c", "(?>(?:(a)|(b))*)(?<=b)c|b", r"(?>(a(?1)?b?))c", r"(?=(?:(a)|(b)|c)+)\1",
    ];
    let subjects: &[&str] = &[
        "", "a", "ab", "abc", "aaab", "aaaa", "abcabcabc", "foo bar foo", "ab=ab a=b", "abcd bcd", "((a)(b(c)))x", "aabb", "x\r\nz x\nz", "a\nb\n", "b\na",
        "aaaaaaaaab", "aaacaaaaabb", "ababababab", "ABab abAB", "foo\n", "a@b.c me-x@host", "word: word", "caab dcd", "  12 345", "bcbcbc",
    ];
    let (mut compiled, mut regular) = (0, 0);
    for src in patterns {
        for bits in [0, 2, 16 | 32 | 1] {
            let Some(ways) = ways(src.as_bytes(), Flags::from_bits(bits)) else {
                continue;
            };
            compiled += 1;
            regular += usize::from(ways.own.engine.is_regular());
            for subj in subjects {
                assert_one_answer(&ways, subj.as_bytes());
            }
        }
    }
    // Both kinds of search are there to be compared, and what cannot but backtrack.
    assert!(compiled > 200 && regular > 100 && compiled - regular > 80, "{regular} of {compiled}");
    for (src, unicode) in [(r"\w+", true), (r"(?i)\x{e9}+", true), ("é", true), ("[^é]+", true), (r"(?i)(é)\1", true), (r"(?<=é)x", true), (r"\x{e9}", false), (r"(?i)\x{e9}(?=x)", false)] {
        for ucp in [false, true] {
            let ways = ways(src.as_bytes(), Flags { unicode, ucp, ..Flags::default() }).expect(src);
            for subj in ["éÉx été", "Éé", "日本 x", "σς Σ"] {
                assert_one_answer(&ways, subj.as_bytes());
            }
            if !unicode {
                assert_one_answer(&ways, b"a\xe9x\xc9x\xff");
            }
        }
    }
    for newline in [pcre::Newline::Cr, pcre::Newline::CrLf, pcre::Newline::AnyCrLf, pcre::Newline::Any, pcre::Newline::Nul] {
        for src in ["^.*$", "a$", "(?m)^b", "(?m)a$", r"a\Z"] {
            for firstline in [false, true] {
                let ways = ways(src.as_bytes(), Flags { newline, firstline, ..Flags::default() }).expect(src);
                for subj in ["a\r\nb\r\n", "a\rb\r", "a\nb\n", "a\0b\0"] {
                    assert_one_answer(&ways, subj.as_bytes());
                }
            }
        }
    }
}

#[test]
fn every_way_to_search_finds_the_same_with_any_pattern() {
    let mut seed = 0x9E37_79B9_7F4A_7C15u64;
    let mut random = move |n: usize| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (seed % n as u64) as usize
    };
    fn pattern(random: &mut impl FnMut(usize) -> usize, depth: usize, out: &mut String) {
        let kinds = if depth == 0 { 6 } else { 17 };
        match random(kinds) {
            0..=2 => out.push(['a', 'b', 'c'][random(3)]),
            3 => out.push('.'),
            4 => out.push_str(["[ab]", "[^a]", r"\w", "b?", "^", "$"][random(6)]),
            5 => out.push_str([r"\b", "a*", "", "c+?", r"\G", "ab"][random(6)]),
            6..=8 => {
                pattern(random, depth - 1, out);
                pattern(random, depth - 1, out);
            }
            9 | 10 => {
                out.push('(');
                pattern(random, depth - 1, out);
                out.push('|');
                pattern(random, depth - 1, out);
                out.push(')');
            }
            11..=13 => {
                out.push_str(["(", "(?:"][random(2)]);
                pattern(random, depth - 1, out);
                out.push(')');
                out.push_str(["*", "+", "?", "{2}", "{1,2}", "*?", "+?", "??", "{0,2}?"][random(9)]);
            }
            14 => {
                out.push('(');
                pattern(random, depth - 1, out);
                out.push_str([r")\g{-1}", r")(?i)\g{-1}"][random(2)]);
            }
            _ => {
                out.push_str(["(?=", "(?!", "(?>", "(?<=", "(?<!"][random(5)]);
                pattern(random, depth - 1, out);
                out.push(')');
            }
        }
    }
    let (mut compiled, mut regular) = (0, 0);
    for _ in 0..1_000 {
        let mut src = String::new();
        pattern(&mut random, 3, &mut src);
        let subj: String = (0..random(9)).map(|_| ['a', 'b', 'c', '\n'][random(4)]).collect();
        if let Some(ways) = ways(src.as_bytes(), Flags::default()) {
            compiled += 1;
            regular += usize::from(ways.own.engine.is_regular());
            assert_one_answer(&ways, subj.as_bytes());
        }
    }
    assert!(compiled > 650 && regular > 300, "{regular} of {compiled}");
    // Parts that are called, from a look around as well, and have the match begin elsewhere.
    let (mut compiled, mut refused) = (0, 0);
    for _ in 0..1_000 {
        let mut part = || {
            let mut src = String::new();
            pattern(&mut random, 1, &mut src);
            src
        };
        let [a, b, before, after] = [(); 4].map(|()| part());
        // (More often where it has the match begin after its end.)
        let [before, after] = [before, after].map(|part| if random(3) == 0 { part } else { String::new() });
        let look = ["(?=", "(?=", "(?=", "(?<=", "(?!", "(?>", "(?<!", "(?:", "(?(?=", "(?(?<="][random(10)];
        let close = if look.starts_with("(?(") { ")a|b)" } else { ")" };
        let src = format!(r"(?(DEFINE)({a}\K{b})){before}{look}(?1){close}{after}");
        let subj: String = (0..random(9)).map(|_| ['a', 'b'][random(2)]).collect();
        if let Some(ways) = ways(src.as_bytes(), Flags::default()) {
            compiled += 1;
            refused += usize::from(matches(&ways.own, subj.as_bytes(), asked(0, usize::MAX), 3).last().is_some_and(|last| last.is_empty()));
            assert_one_answer(&ways, subj.as_bytes());
        }
    }
    assert!(compiled > 650 && refused > 50, "{refused} of {compiled}");
}

#[test]
fn pattern_cache_reuses_byte_keys_within_each_flag_set() {
    let source = b"^beamrt_cache_test$";
    let exact = compile_src(source, Flags::default()).expect("valid pattern");
    let flags = Flags {
        caseless: true,
        ..Flags::default()
    };
    let insensitive = compile_src(source, flags).expect("valid pattern");
    let owned_source = source.to_vec();
    let cached = compile_src(&owned_source, flags).expect("cached pattern");
    assert!(Arc::ptr_eq(&insensitive, &cached));
    assert!(next_match(&exact, b"BEAMRT_CACHE_TEST", 0).is_none());
    assert!(next_match(&insensitive, b"BEAMRT_CACHE_TEST", 0).is_some());
}

#[test]
fn perl_quoted_named_groups_and_k_backreferences_compile_like_pcre() {
    // earmark_parser's trailing-IAL regex (Elixir `~r<...>x`).
    let flags = Flags {
        extended: true,
        unicode: true,
        ..Flags::default()
    };
    let src = br" (?<!^)(?'ial'{: \s* [^}]+ \s* }) \s* \z ";
    let c = compile_src(src, flags).expect("(?'name'...) is valid PCRE");
    assert_eq!(c.names, vec![(b"ial".to_vec(), 1)]);
    let subj = b"# A classy headline{:.classy}";
    let m = next_match(&c, subj, 0).expect("trailing IAL match");
    assert_eq!(m[1].map(|(s, e)| &subj[s..e]), Some(&b"{:.classy}"[..]));
    // `\k'name'` and `\k{name}` back-references.
    for src in [&br"(?'w'\w+)=\k'w'"[..], &br"(?<w>\w+)=\k{w}"[..]] {
        let c = compile_src(src, Flags::default()).expect("named backref");
        assert_eq!(next_match(&c, b"ab=ab", 0).unwrap()[0], Some((0, 5)));
        assert!(next_match(&c, b"ab=cd", 0).is_none());
    }
    // Not a named group: `(?'` with an invalid name is left to the engine to reject.
    assert!(compile_src(br"(?'1x'a)", Flags::default()).is_err());
}

#[test]
fn a_search_that_backtracks_supports_lookaround_and_backreferences() {
    let flags = Flags {
        unicode: true,
        ..Flags::default()
    };
    let compiled = compile_src(br#"<a href="(?!#)([^"]*)""#, flags).expect("lookahead");
    let subj = br##"<a href="#toc">toc</a> <a href="https://example.com">ext</a>"##;
    let m = next_match(&compiled, subj, 0).expect("external link match");
    assert_eq!(
        m[0].map(|(s, e)| &subj[s..e]),
        Some(&br#"<a href="https://example.com""#[..])
    );
    assert_eq!(
        m[1].map(|(s, e)| &subj[s..e]),
        Some(&b"https://example.com"[..])
    );

    let backref = compile_src(br"(\w+)=\1", Flags::default()).expect("backref");
    let latin1 = b"\xff foo=foo bar=baz";
    let m2 = next_match(&backref, latin1, 0).expect("latin1 backref match");
    assert_eq!(m2[0].map(|(s, e)| &latin1[s..e]), Some(&b"foo=foo"[..]));
    // Without `unicode`, `\w`, `\s`, and `[\w]` stay strictly ASCII on latin-1 bytes.
    assert!(next_match(&backref, b"\xe9=\xe9", 0).is_none());
    let ws = compile_src(br"\s(?=a)", Flags::default()).expect("latin1 ws");
    assert!(next_match(&ws, b"\xa0a", 0).is_none());
    assert_eq!(next_match(&ws, b" a", 0).unwrap()[0], Some((0, 1)));
    let cls = compile_src(br"[\w]+(?==)", Flags::default()).expect("latin1 class");
    assert!(next_match(&cls, b"\xe9=", 0).is_none());
    assert_eq!(next_match(&cls, b"ab=", 0).unwrap()[0], Some((0, 2)));
    // As in PCRE, `\w` is ASCII-only even with `unicode` unless `ucp` is given.
    let uni_backref = compile_src(br"(\w+)=\1", flags).expect("unicode backref");
    let uni_subj = "é=é".as_bytes();
    assert!(next_match(&uni_backref, uni_subj, 0).is_none());
    let ucp = Flags { ucp: true, ..flags };
    let ucp_backref = compile_src(br"(\w+)=\1", ucp).expect("ucp backref");
    assert_eq!(
        next_match(&ucp_backref, uni_subj, 0).unwrap()[0],
        Some((0, uni_subj.len()))
    );

    assert!(compile_src(b"(unclosed", Flags::default()).is_err());
}

/// A long pattern is imported as it is compiled, one phase in a turn; what comes of it matches.
#[test]
#[cfg(not(target_arch = "wasm32"))]
fn a_long_pattern_is_imported_in_slices() {
    crate::scope::testing::owner(|h| {
        let wait = |h: &mut crate::process::Proc, f: fn(&mut Process, &[Eterm]) -> BifResult, args: &[Eterm]| {
            let mut turns = 1;
            loop {
                match f(h.process(), args) {
                    Err(e) if e.is_trap() => h.yield_now(),
                    answer => return (turns, answer.ok()),
                }
                turns += 1;
            }
        };
        let text = h.binary(&[&b"a|".repeat(20_000)[..], b"(b+)c"].concat());
        let options = h.list(&[a("export")]);
        let exported = wait(h, compile, &[text, options]).1.unwrap().tuple_elems()[1];
        let own = exported.tuple_elems();
        // As OTP reads it: an encoding it does not know is passed over for the source.
        let mut header = crate::binary::to_bytes(own[1]);
        header[12] = 0;
        let header = h.binary(&header);
        let source = h.binary(&[&b"d|".repeat(20_000)[..], b"(b+)c"].concat());
        let other = h.tuple(&[own[0], header, source, own[3], Eterm::NIL]);
        let subject = h.binary(b"xbbc");
        for exported in [exported, other] {
            let (turns, imported) = wait(h, import, &[exported]);
            // One that was compiled before is found.
            assert!(turns > 1 || exported != other);
            let found = wait(h, run, &[subject, imported.unwrap()]).1.unwrap();
            assert_eq!(found.to_string(), "{match,[{1,3},{1,2}]}");
        }
        let bad = h.binary(&[&b"a|".repeat(20_000)[..], b"("].concat());
        let bad = h.tuple(&[own[0], header, bad, own[3], Eterm::NIL]);
        assert!(wait(h, import, &[bad]).1.is_none());
        let long = h.binary(&vec![b'a'; pcre::MAX_SOURCE + 1]);
        let long = h.tuple(&[own[0], header, long, own[3], Eterm::NIL]);
        assert_eq!(wait(h, import, &[long]), (1, None));
    });
}

/// Expectations are OTP 29's results.
#[test]
fn pcre_front_end_matches_otp() {
    let nl = |n| Flags {
        newline: n,
        ..Flags::default()
    };
    let uni = Flags {
        unicode: true,
        ..Flags::default()
    };
    // (pattern, flags, subject, whole-match span or None for nomatch)
    type Case<'a> = (&'a [u8], Flags, &'a [u8], Option<(usize, usize)>);
    let cases: Vec<Case<'_>> = vec![
        (
            b"abcd$",
            nl(pcre::Newline::CrLf),
            b"abcdABCabcd\r\n",
            Some((7, 11)),
        ),
        (b"abcd$", nl(pcre::Newline::CrLf), b"abcdABCabcd\r", None),
        (b"abcd$", nl(pcre::Newline::CrLf), b"abcdABCabcd\n", None),
        (
            b"abcd$",
            nl(pcre::Newline::AnyCrLf),
            b"abcdABCabcd\r",
            Some((7, 11)),
        ),
        (b"abcd$", nl(pcre::Newline::Cr), b"abcdABCabcd\r\n", None),
        (
            b"abcd.*D",
            nl(pcre::Newline::Cr),
            b"abcdABCabcABC\nD",
            Some((0, 15)),
        ),
        (
            b"abcd.*D",
            Flags::default(),
            b"abcdABCabcABC\rD",
            Some((0, 15)),
        ),
        (b"(abc)\\223", Flags::default(), b"abc\x93", Some((0, 4))),
        (b"(abc)\\123", Flags::default(), b"abcS", Some((0, 4))),
        (b"^[A\\8B\\9C]+$", Flags::default(), b"A8B9C", Some((0, 5))),
        (
            b"\\((?:[^()]|(?R))*\\)",
            Flags::default(),
            b"(a(b)c)",
            Some((0, 7)),
        ),
        (b"(?|(a)|(b))c", Flags::default(), b"bc", Some((0, 2))),
        (b"\\h\\v", Flags::default(), b" \n", Some((0, 2))),
        (b"a\\Rb", Flags::default(), b"a\r\nb", Some((0, 4))),
        (b"\\Ga", Flags::default(), b"a", Some((0, 1))),
        (
            b"\\bfoo\\b(?!x)",
            Flags::default(),
            b"a foo b",
            Some((2, 5)),
        ),
        (b"\\bfoo\\b(?!x)", uni, b"a foo b", Some((2, 5))),
        (
            br"\A\b_((?:__|[\s\S])+?)_\b|^\*((?:\*\*|[\s\S])+?)\*(?!\*)",
            Flags::default(),
            b"*em*",
            Some((0, 4)),
        ),
        (b"\\w", uni, "\u{e5}".as_bytes(), None),
    ];
    for (pat, flags, subj, want) in cases {
        let c = compile_src(pat, flags).unwrap_or_else(|e| {
            panic!("{} failed to compile: {e:?}", String::from_utf8_lossy(pat))
        });
        let got = next_match(&c, subj, 0).and_then(|m| m[0]);
        assert_eq!(got, want, "pattern {}", String::from_utf8_lossy(pat));
    }
    // PCRE keeps the captures of the final empty loop iteration.
    let c = compile_src(b"(abc|)+", Flags::default()).expect("empty iteration");
    let m = next_match(&c, b"abcabcabc", 0).expect("match");
    assert_eq!((m[0], m[1]), (Some((0, 9)), Some((9, 9))));
    let c = compile_src(b"(a|b)+c", Flags::default()).expect("plain loop");
    let m = next_match(&c, b"abc", 0).expect("match");
    assert_eq!(m[1], Some((1, 2)));
    // What is nested deeply takes no more than what is written.
    let loops = format!("{}{}", "(".repeat(40), ")*".repeat(40));
    let mut cond = String::from("a");
    for _ in 0..40 {
        cond = format!("(?(?={cond})b|c)");
    }
    let class = format!("{}[{}]?{}", "(".repeat(120), "a".repeat(4000), ")*".repeat(120));
    let deep = format!("{}(?:{})?{}", "(".repeat(120), "a".repeat(4000), ")*".repeat(120));
    for src in [loops, cond, class, deep] {
        let c = compile_src(src.as_bytes(), Flags::default()).expect("small enough");
        assert!(c.engine.size() < 1 << 20, "{} bytes for {}", c.engine.size(), src.len());
    }
    let e = compile_src(b"((a{1000}){1000}){1000}", Flags::default()).err().expect("too large");
    assert_eq!(e.0, pcre::TOO_LARGE);
    // From an offset the whole subject is seen, however much PCRE2 checks of it with `unicode`.
    for unicode in [false, true] {
        let flags = Flags { unicode, ..Flags::default() };
        let c = compile_src(br"(?<!\Ba)", flags).expect("lookbehind");
        assert_eq!(next_match(&c, b"aaa", 2), None);
        let c = compile_src(br"(?<=(?>(\B|c))?)", flags).expect("lookbehind");
        assert_eq!(next_match(&c, b"Ac11", 2), Some(vec![Some((2, 2)), Some((2, 2))]));
    }
    // Subroutine calls restore the caller's captures (PCRE), recursion works.
    let c = compile_src(b"(a|b)(?1)", Flags::default()).expect("call");
    let m = next_match(&c, b"ab", 0).expect("match");
    assert_eq!(m[1], Some((0, 1)));
    // What this cannot run like PCRE does not compile.
    for pat in [
        &b"\\X"[..],
        b"a(*SKIP)(*FAIL)|b",
        b"a(*ACCEPT)b",
        b"a(?C1)b",
        b"(?(R)a|b)",
    ] {
        assert!(
            compile_src(pat, Flags::default()).is_err(),
            "{}",
            String::from_utf8_lossy(pat)
        );
    }
    // Error offsets point into the pattern.
    assert_eq!(
        compile_src(b"ab(c", Flags::default()).err().map(|e| e.0),
        Some("missing closing parenthesis".to_string())
    );
}

/// A reference to a group so many before or behind counts the groups of its own branch only.
#[test]
fn a_relative_reference_is_to_a_group_there_is() {
    let max = usize::MAX;
    for src in [
        "(?|(a)|(?-1))".to_owned(), "(?|(a)(b)|(c)(?-2))".into(), r"(?|(a)|\g{-1})".into(), r"(?|(a)|\g<-1>)".into(), "(?|(a)|(?(-1)b))".into(), "(?|(a)|(b))(?-2)".into(),
        format!("(a)(?+{max})"), format!("(a)(b)(?+{max})"), format!(r"(a)\g<+{max}>"), format!("(a)(?(+{max})b)"), format!("(a)(?-{max})"),
    ] {
        let told = compile_src(src.as_bytes(), Flags::default()).err().map(|e| e.0);
        assert_eq!(told.as_deref(), Some("reference to non-existent subpattern"), "{src}");
    }
    // Of groups with the same number the first is called.
    assert_eq!(spans("(?|(a)|(b)(?-1))", Flags::default(), "bba"), [(1, 3)]);
    assert_eq!(spans("(?|(a)|(b))(?-1)", Flags::default(), "bba"), [(1, 3)]);
}

/// Whatever the pattern and the subject are, what a turn takes is what the process has: it is all in
/// the steps, and there is an end to them.
#[test]
fn compiling_and_searching_take_turns() {
    const TURN: usize = 4000 * ELEMS_PER_RED;
    const MOST: usize = 30;
    let text = "a".repeat(20_000);
    for (src, turns) in [
        // Every place starts a match that goes on to the end.
        ("(a+)+[bc]", 1),
        ("(?:a|a)*[bc]", 1),
        ("a*a*a*a*a*[bc]", 1),
        // Many states.
        ("(?:a|b)*a(?:a|b){12}[cd]", 1),
        ("[ab]{0,900}[cd]", 10),
        // One that is large.
        ("(?:(?:a?){200}){200}[bc]", MOST),
        (r"(?:(?:(?:(?:a?){50}){50})*)*[bc]", 5),
        // These backtrack from each place to every other.
        (r"(a*)\1[bc]", MOST),
        ("(a+)+(?!a)[bc]", MOST),
    ] {
        let c = compile_src(src.as_bytes(), Flags::default()).unwrap();
        let subject = Subject { own: Some(text.as_bytes().to_vec()), checked: usize::MAX };
        let mut finder = Finder::over(c, subject, asked(0, usize::MAX));
        let mut took = 0;
        while !finder.done && took < MOST {
            let mut left = TURN;
            finder.step(Eterm::NIL, &mut left);
            // Not one that did nothing.
            assert!(left < TURN, "{src}");
            took += 1;
        }
        assert!(took >= turns, "{took} turns for {src}");
        assert_eq!(finder.count, 0, "{src}");
    }
    for (src, turns) in [
        ("a|".repeat(100_000), 5),
        ("[^a]".repeat(50_000), 5),
        (r"\p{L}".repeat(200), 1),
        ("(".repeat(200) + &"a?".repeat(20_000) + &")*".repeat(200), 2),
    ] {
        let flags = Flags { unicode: true, ucp: true, caseless: true, ..Flags::default() };
        let mut compiling = begin(src.as_bytes(), flags).unwrap();
        let mut took = 1;
        while compiling.go_on(&mut { TURN }).is_none() {
            took += 1;
        }
        assert!(took >= turns, "{took} turns for {src:.10}");
    }
}

/// What `run` answers, of a pattern, options and a subject that are binaries or lists of terms.
#[cfg(not(target_arch = "wasm32"))]
fn told(h: &mut crate::process::Proc, subject: &str, pattern: &str, options: &[Eterm]) -> String {
    let args = [h.binary(subject.as_bytes()), h.binary(pattern.as_bytes()), h.list(options)];
    loop {
        match run(h.process(), &args) {
            Err(e) if e.is_trap() => h.yield_now(),
            answer => return answer.expect("an answer").to_string(),
        }
    }
}

/// Of `capture` options the last counts, with names of its own.
#[test]
#[cfg(not(target_arch = "wasm32"))]
fn the_names_of_one_capture_are_not_those_of_another() {
    crate::scope::testing::owner(|h| {
        let mut named = |names: &[&str]| {
            let names: Vec<_> = names.iter().map(|name| a(name)).collect();
            let names = h.list(&names);
            h.tuple(&[a("capture"), names])
        };
        let (x, y, both) = (named(&["x"]), named(&["y"]), named(&["y", "x"]));
        let pattern = "(?<x>a)(?<y>b)";
        assert_eq!(told(h, "ab", pattern, &[x, y]), "{match,[{1,1}]}");
        assert_eq!(told(h, "ab", pattern, &[both, x]), "{match,[{0,1}]}");
        assert_eq!(told(h, "ab", pattern, &[x, both]), "{match,[{1,1},{0,1}]}");
        // It counts as a whole: the type of another is not kept, nor is it looked at.
        let mut typed = |groups, ty| h.tuple(&[a("capture"), groups, a(ty)]);
        let (all, nonsense) = (typed(a("all"), "binary"), typed(a("all"), "nonsense"));
        let first = h.tuple(&[a("capture"), a("first")]);
        assert_eq!(told(h, "ab", pattern, &[all, first]), "{match,[{0,2}]}");
        let name = h.binary(b"y");
        let names = h.list(&[name]);
        let y_as_binary = h.tuple(&[a("capture"), names, a("binary")]);
        assert_eq!(told(h, "ab", pattern, &[nonsense, y_as_binary]), "{match,[<<\"b\">>]}");
        let args = [h.binary(b"ab"), h.binary(pattern.as_bytes()), h.list(&[first, nonsense])];
        assert_eq!(run(h.process(), &args), Err(Exc::badarg()));
        // Nor those of a call before, which failed.
        let bad = h.list(&[y, a("no_such_option")]);
        let args = [h.binary(b"ab"), h.binary(pattern.as_bytes()), bad];
        assert_eq!(run(h.process(), &args), Err(Exc::badarg()));
        let (split_by, options) = (h.binary(b"b"), h.list(&[y]));
        assert!(split(h.process(), &[args[0], split_by, options]).is_ok());
        assert_eq!(told(h, "ab", pattern, &[x]), "{match,[{0,1}]}");
    });
}

/// What refers to groups takes no longer, and no more room, the more groups there are.
#[test]
#[cfg(not(target_arch = "wasm32"))]
fn what_refers_to_many_groups_is_as_quick_as_to_one() {
    let took = |src: &str| {
        let took = || {
            let begun = std::time::Instant::now();
            made(src.as_bytes(), Flags::default(), usize::MAX).expect("small enough");
            begun.elapsed()
        };
        took().min(took())
    };
    let groups = "(a)".repeat(20_000);
    let calls: String = (1..=20_000).map(|group| format!("(?{group})")).collect();
    let (ahead, behind) = (took(&format!("{groups}(?:{calls})")), took(&format!("{groups}(?<={calls})")));
    assert!(behind < ahead * 10, "{behind:?} for calls in a look behind, {ahead:?} for others");
    use crate::scope::testing::*;
    owner(|h| {
        let entry = body(|h| {
            let src = "(?<n>a)|".repeat(5000) + &r"\k<n>".repeat(5000);
            let args = [h.binary(src.as_bytes()), h.list(&[a("dupnames")])];
            let answer = loop {
                match compile(h.process(), &args) {
                    Err(e) if e.is_trap() => h.yield_now(),
                    answer => break answer.expect("an answer"),
                }
            };
            assert_eq!(answer.to_string(), r#"{error,{"regular expression is too large",0}}"#);
        });
        let (s, scope) = started(h, 64 * MB, entry, Eterm::NIL);
        assert_eq!(outcome(h, &s, &scope), "{returned,normal}");
    });
}

/// A group that is called from a look around may have the match begin after its end or before the search does.
/// That is an error, as in OTP 29.1.2, which these are the answers of.
#[test]
#[cfg(not(target_arch = "wasm32"))]
fn a_match_that_would_begin_elsewhere_is_an_error() {
    crate::scope::testing::owner(|h| {
        let (ahead, behind) = (r"(?(DEFINE)(aa\K))(?=(?1))", r"(?(DEFINE)(a\Ka))(?<=(?1))");
        let behind_b = format!("{behind}b");
        // Longer than what is copied.
        let long = "a".repeat(100) + "b";
        let offset = h.tuple(&[a("offset"), Eterm::small(2)]);
        let whole = h.tuple(&[a("capture"), a("all"), a("binary")]);
        let text = h.tuple(&[a("capture"), a("all"), a("list")]);
        let global = a("global");
        let wrong = "error internal_error";
        for (f, subject, pattern, option, answer) in [
            (run as fn(&mut Process, &[Eterm]) -> BifResult, "aaaab", ahead, None, wrong),
            (run, "aaaab", ahead, Some(whole), wrong),
            (run, &long, ahead, Some(whole), wrong),
            (run, "aaaab", ahead, Some(text), wrong),
            (run, "aaaab", ahead, Some(global), wrong),
            (run, "aaaab", behind, None, "{match,[{1,1}]}"),
            (run, "aaaab", behind, Some(offset), wrong),
            (run, "aaaab", behind, Some(a("firstline")), "{match,[{1,1}]}"),
            (run, "aaaab", &behind_b, Some(global), "{match,[[{3,2}]]}"),
            (run, "aaaab", r"(?(DEFINE)(a\Ka))(?=(?1))aaa", None, "{match,[{1,2}]}"),
            (split, "aaaab", ahead, None, wrong),
            (split, "aaaab", behind, None, wrong),
        ] {
            let options = h.list(option.as_slice());
            let args = [h.binary(subject.as_bytes()), h.binary(pattern.as_bytes()), options];
            let told = f(h.process(), &args).map_or_else(|e| format!("error {}", e.reason), |t| t.to_string());
            assert_eq!(told, answer, "{pattern} on {subject}, {option:?}");
        }
        let replaced = |h: &mut crate::process::Proc, pattern: &str| {
            let args = [h.binary(b"aaaab"), h.binary(pattern.as_bytes()), h.binary(b"x"), Eterm::NIL];
            replace(h.process(), &args).map_or_else(|e| format!("error {}", e.reason), |t| t.to_string())
        };
        assert_eq!(replaced(h, ahead), wrong);
        assert_eq!(replaced(h, &behind_b), "<<\"aaax\">>");
    });
}

/// A look behind may be as long as in OTP, which is less far for one that varies in length.
#[test]
fn a_look_behind_has_the_limits_of_otp() {
    for src in ["a{65535}", "a{300}|b", "(a|bc)a{253}", "(?=a{300,400})b"] {
        let src = format!("(?<={src})c");
        assert!(compile_src(src.as_bytes(), Flags::default()).is_ok(), "{src}");
    }
    let varies = "branch too long in variable-length lookbehind assertion";
    for (src, why) in [
        ("(?<=a{65535}a)c", "lookbehind assertion is too long"),
        ("(?<=(?:a{1000}){66})c", "lookbehind assertion is too long"),
        ("(?<=a{0,256})c", varies),
        ("(?<!a{0,256})c", varies),
        ("(?<=a{300}|b?)c", varies),
        ("(?<=b?|a{300})c", varies),
        ("(?<=(a|bc)a{254})c", varies),
        ("(?<=a{0,100}(?<=a{0,256}))c", varies),
        (r"(a{0,300})(?<=\1)c", varies),
        ("(?<=a*)c", "length of lookbehind assertion is not limited"),
    ] {
        assert_eq!(compile_src(src.as_bytes(), Flags::default()).err().expect(src).0, why, "{src}");
    }
}

/// How long a look behind is takes no stack to find out, however deep its groups call each other.
#[test]
#[cfg(not(target_arch = "wasm32"))]
fn the_length_of_a_look_behind_takes_no_stack() {
    let small = std::thread::Builder::new().stack_size(128 << 10);
    let found = small.spawn(|| {
        let calls: String = (2..=5000).map(|group| format!("(b|(?{group}))")).collect();
        let src = format!("(?(DEFINE){calls}(a))(?<=(?1))c").into_bytes();
        // Not kept with the others: what those are in would be made here, if this is the first.
        let (engine, pattern) = made(&src, Flags::default(), 7).expect("a length");
        next_match(&Compiled::new(&src, Flags::default(), engine, pattern), b"cac", 0).map(|found| found[0])
    });
    assert_eq!(found.unwrap().join().unwrap(), Some(Some((2, 3))));
    // One that is a part of itself has none.
    for src in ["(?(DEFINE)(a|b(?2))(c|(?1)))(?<=(?1))", "(?<=(a(?1)?))"] {
        let refused = made(src.as_bytes(), Flags::default(), usize::MAX).err().expect(src);
        assert_eq!(refused.0, "length of lookbehind assertion is not limited");
    }
}
