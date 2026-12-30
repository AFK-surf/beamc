use super::finder::same_told;
use super::patterns::{begin, CompileError};
use super::search::{Engine, Pattern};
use super::*;

type Match = Vec<Option<(usize, usize)>>;

/// Compiled in turns of `steps`, whether or not there is one already.
fn made(src: &[u8], flags: Flags, steps: isize) -> Result<(Engine, Pattern), CompileError> {
    let mut compiling = begin(src, flags)?;
    loop {
        if let Some(made) = compiling.go_on(&mut { steps }) {
            return made.map_err(|e| (e.msg, e.offset));
        }
    }
}

fn compile_src(src: &[u8], flags: Flags) -> Result<Arc<Compiled>, CompileError> {
    made(src, flags, 7).map(|(engine, pattern)| Compiled::new(flags, engine, pattern))
}

/// Every match there is of what is `asked` for, found in turns of `steps`.
fn matches(c: &Arc<Compiled>, subj: &[u8], asked: Asked, steps: isize) -> Vec<Match> {
    let mut finder = Finder::new(Arc::clone(c), asked, None);
    for _ in 0..1_000_000 {
        if finder.done {
            break;
        }
        finder.steps(subj, &mut { steps });
    }
    assert!(finder.done, "{:?} gets on with {steps}", String::from_utf8_lossy(&c.src));
    assert!(!finder.gave_up, "not that many choices");
    let group = |own| if own == UNSET { None } else { Some(own) };
    (0..finder.count).map(|i| (0..finder.width()).map(|own| group(finder.found(i, own))).collect()).collect()
}

fn asked(offset: usize, most: usize) -> Asked {
    Asked { offset, notempty: false, notempty_atstart: false, want: Want::Groups, most, splits: false }
}

fn next_match(c: &Arc<Compiled>, subj: &[u8], at: usize) -> Option<Match> {
    matches(c, subj, asked(at, 1), isize::MAX).pop()
}

fn spans(src: &str, flags: Flags, subj: &str) -> Vec<(usize, usize)> {
    let c = compile_src(src.as_bytes(), flags).unwrap_or_else(|e| panic!("{src}: {e:?}"));
    matches(&c, subj.as_bytes(), asked(0, usize::MAX), isize::MAX).iter().map(|m| m[0].unwrap()).collect()
}

/// A pattern compiled twice: at once, and step by step, so that it backtracks even if it can do without.
struct Ways {
    own: Arc<Compiled>,
    other: Arc<Compiled>,
}

fn ways(src: &[u8], flags: Flags) -> Option<Ways> {
    let (engine, pattern) = made(src, flags, isize::MAX).ok()?;
    let own = Compiled::new(flags, engine, pattern);
    let (engine, pattern) = made(src, flags, 1).expect("as at once");
    assert_eq!(engine.is_regular(), own.engine.is_regular());
    let engine = if engine.is_regular() { engine.backtracking() } else { engine };
    let other = Compiled::new(flags, engine, pattern);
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
                let found = matches(own, subj, asked, isize::MAX);
                assert_eq!(matches(own, subj, asked, 1), found, "{}", told());
                assert_eq!(matches(other, subj, asked, 1), found, "{}", told());
                let whole = |found: &[Match]| found.iter().map(|m| m[0]).collect::<Vec<_>>();
                let less = matches(own, subj, Asked { want: Want::Whole, ..asked }, isize::MAX);
                assert_eq!(whole(&less), whole(&found), "{}", told());
                // Where it begins has to be known for this option.
                let any = Asked { want: if flags.firstline { Want::Whole } else { Want::Whether }, ..asked };
                let mut finder = Finder::new(Arc::clone(own), any, None);
                while !finder.done {
                    finder.steps(subj, &mut 2);
                }
                assert_eq!(finder.count != 0, !found.is_empty(), "{}", told());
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
        "(?:a{0,2}){2}b", "(?=a*b)a", r"(?<=\ba)b", "[a-z]{2,}?b", r"\x{e9}", "(?!)", "(*FAIL)|a", "x*(?!y)",
        // What backtracks and takes more than a step: to compare, to forget choices, and to undo.
        r"(?i)(a+)b\1", r"(?i)(\w+) \w+ \1", r"(\w+) \w+ \1$", "(?>(a|b)*)c", "(?>(?:(a)|(b))*)(?<=b)c|b", r"(?>(a(?1)?b?))c", r"(?=(?:(a)|(b)|c)+)\1",
    ];
    let subjects: &[&str] = &[
        "", "a", "ab", "abc", "aaab", "aaaa", "abcabcabc", "foo bar foo", "ab=ab a=b", "abcd bcd", "((a)(b(c)))x", "aabb", "x\r\nz x\nz", "a\nb\n", "b\na",
        "ABab abAB", "foo\n", "a@b.c me-x@host", "word: word", "caab dcd", "  12 345", "bcbcbc",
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
}

#[test]
#[cfg(not(target_arch = "wasm32"))]
fn a_pattern_is_found_again_by_its_source_and_its_options() {
    crate::scope::testing::owner(|h| {
        let source = b"^beamrt_cache_test$";
        let mut fetch = |flags: Flags| {
            let source = h.binary(source);
            let made = Fetch::text(source, flags).unwrap().go_on(h.process()).ok().flatten();
            made.expect("in a turn").expect("valid pattern")
        };
        let caseless = Flags { caseless: true, ..Flags::default() };
        let (exact, insensitive) = (fetch(Flags::default()), fetch(caseless));
        assert!(Arc::ptr_eq(&insensitive, &fetch(caseless)));
        assert!(next_match(&exact, b"BEAMRT_CACHE_TEST", 0).is_none());
        assert!(next_match(&insensitive, b"BEAMRT_CACHE_TEST", 0).is_some());
    });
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
    assert_eq!(c.names.find(b"ial"), Some(Named::Group(1)));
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

/// Whatever the pattern and the subject are, what a turn takes is what the process has: it is all in
/// the steps, there is an end to them, and what comes of them is what it is.
#[test]
fn compiling_and_searching_take_turns() {
    const TURN: isize = 4000 * ELEMS_PER_RED as isize;
    /// Turns until the match is found that ends with the text, or that there is none.
    fn turns(src: &str, length: usize, end: &str, found: bool) -> usize {
        let c = compile_src(src.as_bytes(), Flags::default()).unwrap();
        let text = "a".repeat(length) + end;
        let mut finder = Finder::new(c, asked(0, 1), None);
        let mut took = 0;
        while !finder.done {
            let mut left = TURN;
            finder.steps(text.as_bytes(), &mut left);
            // Not one that did nothing.
            assert!(left < TURN, "{src}");
            took += 1;
            assert!(took < 10_000, "{src}");
        }
        assert!(!finder.gave_up, "{src}");
        assert_eq!(finder.count, usize::from(found), "{src}");
        if found {
            assert_eq!(finder.found(0, 0).1, text.len(), "{src}");
        }
        took
    }
    for (src, length, least) in [
        // Every place starts a match that goes on to the end.
        ("(a+)+[bc]", 600_000, 2),
        ("(?:a|a)*[bc]", 600_000, 2),
        ("a*a*a*a*a*[bc]", 600_000, 2),
        // Many states.
        ("(?:a|b)*a(?:a|b){12}[cb]", 600_000, 2),
        ("[ab]{0,900}[cb]", 20_000, 10),
        // One that is large.
        ("(?:(?:a?){200}){200}[bc]", 40, 2),
        (r"(?:(?:(?:(?:a?){50}){50})*)*[bc]", 2_000, 5),
        // These backtrack from each place to every other.
        (r"(a*)\1[bc]", 200, 2),
        ("(a+)+(?!a)[bc]", 15, 2),
    ] {
        let took = [("", false), ("b", true), (" b", !src.contains("(a+)+") && !src.contains("{12}"))].map(|(end, found)| turns(src, length, end, found));
        assert!(took.into_iter().max() >= Some(least), "{took:?} turns for {src}");
    }
    for (src, subject, least) in [
        ("a|".repeat(40_000), "A".to_string(), 5),
        ("^".to_string() + &"[^a]".repeat(50_000), "b".repeat(50_000), 5),
        (r"\p{L}".repeat(200), "é".repeat(200), 1),
        ("(".repeat(200) + &"a?".repeat(20_000) + &")*".repeat(200), "a".repeat(9), 2),
    ] {
        let flags = Flags { unicode: true, ucp: true, caseless: true, ..Flags::default() };
        let mut compiling = begin(src.as_bytes(), flags).unwrap();
        let mut took = 1;
        let made = loop {
            if let Some(made) = compiling.go_on(&mut { TURN }) {
                break made;
            }
            took += 1;
        };
        assert!(took >= least, "{took} turns for {src:.10}");
        let (engine, pattern) = made.expect("it can be compiled");
        let found = next_match(&Compiled::new(flags, engine, pattern), subject.as_bytes(), 0).expect("it matches");
        assert_eq!(found[0], Some((0, subject.len())), "{src:.10}");
    }
}

/// What it takes to say whether the same is told of two matches is the groups that are looked at: no more
/// than up to the first of a name that is set, and none after the first that differs.
#[test]
fn groups_are_counted_as_they_are_looked_at() {
    const MANY: usize = 1_000;
    let c = compile_src(&b"(?<n>)".repeat(MANY), Flags { dupnames: true, ..Flags::default() }).unwrap();
    let names = &c.names;
    let name = names.find(b"n").unwrap();
    assert!(matches!(name, Named::Groups(_)));
    // Only `set` is.
    let row = |set: usize| (0..=MANY).map(|group| if group == set { (1, 1) } else { UNSET }).collect::<Vec<_>>();
    let (none, first, last) = (row(0), row(1), row(MANY));
    for (own, span, least) in [(&none, UNSET, MANY), (&first, (1, 1), 1), (&last, (1, 1), MANY)] {
        let mut looked = 0;
        assert_eq!((span_of(names, name, own, &mut looked), looked), (span, least));
    }
    // Groups come before names.
    for (group, a, b, same, took) in [
        (2, &none, &none, true, 2 + 2 * MANY),
        (2, &none, &last, false, 2 + 2 * MANY),
        (2, &none, &first, false, 2 + MANY + 1),
        (2, &first, &first, true, 2 + 2),
        // Another group with the name, at the same place.
        (2, &first, &last, true, 2 + 1 + MANY),
        (1, &first, &last, false, 2),
    ] {
        let told = [name, Named::Group(group)].into_iter().collect();
        let mut looked = 0;
        assert_eq!((same_told(names, &told, a, b, &mut looked), looked), (same, took));
    }
}

/// The steps it takes to find the first match in `aa`, in turns of so many, and how many those are.
fn spent(src: &str, turn: isize, regular: bool) -> (isize, isize) {
    let c = compile_src(src.as_bytes(), Flags { dupnames: true, ..Flags::default() }).unwrap();
    assert_eq!(c.engine.is_regular(), regular, "{src:.20}");
    let mut finder = Finder::new(c, asked(0, 1), None);
    let (mut spent, mut turns) = (0, 0);
    while !finder.done {
        let mut steps = turn;
        finder.steps(b"aa", &mut steps);
        (spent, turns) = (spent + turn - steps, turns + 1);
        assert!(turns < 100_000);
    }
    assert_eq!(finder.count, 1);
    (spent, turns)
}

/// Of the groups with a name those are paid for that are looked at until one is set, however long the turn is.
#[test]
fn groups_are_paid_for_until_one_is_set() {
    const MANY: usize = 4_000;
    let unset = format!("(?:b{})?", "(?<n>)".repeat(MANY));
    for turn in [16, 112, 1_600, 64_000] {
        // The first is set, or the last, or none, which the condition asks for.
        let [first, last, none] = [format!("(?<n>a){unset}\\k<n>"), format!("{unset}(?<n>a)\\k<n>"), format!("{unset}(?(<n>)b|a)")].map(|src| spent(&src, turn, false));
        println!("{first:?} {last:?} {none:?} in turns of {turn}");
        for more in [last, none] {
            let looked = more.0 - first.0 - (MANY / 4) as isize;
            assert!(looked.abs() <= 16 + more.1, "{first:?} {more:?} in turns of {turn}");
        }
    }
}

/// The way through a match is paid for by the ops on it, where it is the automaton that finds it as where not.
#[test]
fn the_way_through_a_match_is_paid_for() {
    const MANY: usize = 4_000;
    for (src, regular) in [("()".repeat(MANY) + "a", true), ("()".repeat(MANY) + "(?=a)", false), (format!("(?:{}a|b)+", "()".repeat(MANY)), true)] {
        let all = spent(&src, 64_000, regular);
        assert!(all.0 >= (2 * MANY / 4) as isize, "{src:.10}: {all:?}");
        for turn in [16, 112, 1_600] {
            let own = spent(&src, turn, regular);
            println!("{src:.10}: {all:?}, {own:?} in turns of {turn}");
            assert!((own.0 - all.0).abs() <= 2 * own.1, "{src:.10}: {all:?}, {own:?} in turns of {turn}");
        }
    }
}

/// What a search costs does not depend on how much of a turn is left where it is begun or goes on: what is
/// done past the end of one is owed.
#[cfg(not(target_arch = "wasm32"))]
#[test]
fn what_is_done_past_the_end_of_a_turn_is_charged() {
    const MANY: usize = 4_000;
    let names = "(?<n>)".repeat(MANY);
    // Reductions, but for the one that each turn costs whatever it does, and turns.
    let cost = |h: &mut crate::process::Proc, src: &str, told: bool, reds: i64| {
        let c = compile_src(src.as_bytes(), Flags { dupnames: true, ..Flags::default() }).unwrap();
        let told = told.then(|| c.names.find(b"n").into_iter().collect());
        let mut finder = Finder::new(c, Asked { want: Want::Groups, ..asked(0, usize::MAX) }, told);
        let (p, text) = (h.process(), b"xa".repeat(20));
        let (mut spent, mut turns) = (0, 0);
        loop {
            p.ctx.reds_left = reds;
            let done = finder.go_on(p, &text);
            (spent, turns) = (spent + reds - p.ctx.reds_left - 1, turns + 1);
            if done {
                assert_eq!(finder.count, 20, "{src:.20}");
                return (spent, turns);
            }
            assert!(turns < 1_000_000);
        }
    };
    crate::scope::testing::owner(move |h| {
        for (src, told, least) in [
            // An empty match before each `a`, which is found again from there: all groups with the name are compared.
            (format!("(?=a)(?:b{names})?"), true, 20 * 2 * MANY),
            // The registers of a call are kept, and compared when it returns.
            (format!("(?=a)(?:b{names})?(?<own>)(?&own)"), true, 20 * 2 * MANY),
            // Without groups to look at twice.
            ("(?=a)(?:b(?<n>))?".to_string(), true, 1),
        ] {
            let (all, turns) = cost(h, &src, told, beamc_core::abi::CONTEXT_REDS);
            assert!(all as usize >= least / ELEMS_PER_RED, "{src:.20}: {all} for {least}");
            for reds in [1, 7, 100] {
                let (some, more) = cost(h, &src, told, reds);
                println!("{src:.20}: {all} in {turns}, {some} in {more} of {reds}");
                // (Each turn may leave less than a reduction uncharged.)
                assert!(some < all + turns && all < some + more, "{src:.20}: {all} in {turns} turns, {some} in {more} of {reds}");
            }
        }
    });
}

/// Calls `f` until it is done; how many turns that took, and what came of it.
#[cfg(not(target_arch = "wasm32"))]
fn turns_of(h: &mut crate::process::Proc, f: fn(&mut Process, &[Eterm]) -> BifResult, args: &[Eterm]) -> (usize, BifResult) {
    let mut turns = 1;
    loop {
        let answer = f(h.process(), args);
        // What a turn does and is only charged for afterwards is little.
        assert!(h.process().ctx.reds_left > -600, "{} left", h.process().ctx.reds_left);
        match answer {
            Err(e) if e.is_trap() => h.yield_now(),
            answer => return (turns, answer),
        }
        turns += 1;
    }
}

/// Calls made at random and what OTP 29.1.2 answers: `tests/otp_diff/re_calls.escript` makes them.
#[test]
#[cfg(not(target_arch = "wasm32"))]
fn calls_are_answered_as_in_otp() {
    crate::scope::testing::owner(|h| {
        let calls = h.binary(include_bytes!("../../tests/otp_diff/re_calls.etf"));
        let calls = turns_of(h, crate::bif_ext::binary_to_term, &[calls]).1.expect("a term");
        let mut told = std::collections::BTreeMap::<_, usize>::new();
        let mut bad = Vec::new();
        for call in calls.list_iter() {
            let &[function, args, expected] = call.tuple_elems() else { unreachable!() };
            let f = match atom_name(function) {
                "run" => run,
                "split" => split,
                "replace" => replace,
                other => panic!("{other} is no such function"),
            };
            let args: Vec<_> = args.list_iter().collect();
            let answer = match turns_of(h, f, &args).1 {
                Err(e) if e == Exc::badarg() => a("badarg"),
                Err(e) => panic!("{function}{} fails with {e:?}", h.list(&args)),
                Ok(answer) => answer,
            };
            let kind = if expected.is_atom() { atom_name(expected) } else { "match" };
            *told.entry((atom_name(function), kind)).or_default() += 1;
            if !crate::term::eq_exact(answer, expected) {
                bad.push(format!("{function}{}\n  is {answer}\n not {expected}", h.list(&args)));
            }
        }
        assert!(bad.is_empty(), "{} of {told:?}:\n{}", bad.len(), bad[..bad.len().min(40)].join("\n"));
        for kind in [("run", "match"), ("run", "nomatch"), ("run", "badarg"), ("split", "badarg"), ("replace", "badarg"), ("split", "match"), ("replace", "match")] {
            assert!(told[&kind] > 20, "{told:?}");
        }
    });
}

/// A call that takes its scope past the limit gives up its turn, and what it is at is all that it does then.
/// One the scope of which is stopped goes on to the next border, and is not seen again.
#[test]
#[cfg(not(target_arch = "wasm32"))]
fn a_call_goes_no_further_than_its_scope() {
    use crate::scope::testing::*;
    /// What it has told: lists, what is in the last, pieces of text, characters by the 64.
    fn progress(h: &mut crate::process::Proc) -> usize {
        let Some(job) = h.process().trap.as_ref().and_then(|trap| trap.saved::<Job>()) else { return 0 };
        let letters = if let Stage::Letters(_, letters) = &job.stage { letters.at } else { 0 };
        job.telling.progress() + job.replacing.as_ref().map_or(0, |own| own.pour.progress()) + letters / 64
    }
    type Call = (&'static str, fn(&mut Process, &[Eterm]) -> BifResult, fn(&mut crate::process::Proc) -> Vec<Eterm>);
    let calls: [Call; 4] = [
        ("run", run, |h| {
            let options = [a("global"), h.tuple(&[a("capture"), a("all"), a("list")])];
            vec![h.binary(&b"abcdef".repeat(100_000)), h.binary(b"(ab)(cd)e"), h.list(&options)]
        }),
        ("split", split, |h| {
            let options = [h.tuple(&[a("return"), a("list")])];
            vec![h.binary(&b"abcdef,".repeat(200_000)), h.binary(b","), h.list(&options)]
        }),
        ("replace", replace, |h| {
            let options = [a("global")];
            vec![h.binary(&b"a".repeat(100_000)), h.binary(b"a"), h.binary(&[b'x'; 1_000]), h.list(&options)]
        }),
        ("replace, as a list", replace, |h| {
            let options = [a("global"), h.tuple(&[a("return"), a("list")])];
            vec![h.binary(&b"a".repeat(2_000_000)), h.binary(b"b"), h.binary(b"c"), h.list(&options)]
        }),
    ];
    owner(move |h| {
        for (name, f, args) in calls {
            let entry = body(move |h| {
                let args = args(h);
                loop {
                    match f(h.process(), &args) {
                        Err(e) if e.is_trap() => {}
                        // There is no room for what comes next, and nothing was taken.
                        Err(e) => assert_eq!(e.reason, Eterm::SYSTEM_LIMIT, "{name}"),
                        Ok(_) => panic!("{name}: there is no room for that"),
                    }
                    // (The process may be on another thread than before: `scope::current()`, which is that of the
                    // thread, is not for a function that goes on after a turn.)
                    if h.process().scope.is_ending() {
                        // The turn was over with that, and there is nothing in the rest of it.
                        assert!(h.process().ctx.reds_left <= 0, "{name}");
                        let begun = progress(h);
                        let _ = f(h.process(), &args);
                        assert!(progress(h) <= begun + 1, "{name}");
                        h.yield_now();
                        unreachable!("the scope has ended");
                    }
                    h.yield_now();
                }
            });
            let (s, scope) = started(h, 24 << 20, entry, Eterm::NIL);
            assert_eq!(outcome(h, &s, &scope), "memory_exceeded", "{name}");
        }
        // One that is stopped while it tells what was found ends at the next border.
        let entry = body(|h| {
            let args = [h.binary(&vec![b'a'; 200_000]), h.binary(b"a"), h.list(&[a("global")])];
            loop {
                assert!(run(h.process(), &args).is_err_and(|e| e.is_trap()));
                let job = h.process().trap.as_ref().and_then(|trap| trap.saved::<Job>()).expect("it goes on");
                if matches!(job.stage, Stage::Tell) {
                    h.process().scope.island().stop();
                    // What it goes on with then is no more than what it was at.
                    h.process().ctx.reds_left = 1;
                    assert!(run(h.process(), &args).is_err_and(|e| e.is_trap()));
                    h.yield_now();
                    unreachable!("the scope was stopped");
                }
                h.yield_now();
            }
        });
        let (s, scope) = started(h, 1 << 30, entry, Eterm::NIL);
        assert_ne!(outcome(h, &s, &scope), "{returned,normal}");
    });
}

/// However large what a call is given or makes is, it is gone through in as many turns as that takes: a
/// process has 4000 reductions for one, and each stands for 1024 bytes that are copied, or for 16 of what
/// is looked at one after the other.
#[test]
#[cfg(not(target_arch = "wasm32"))]
fn all_that_a_call_goes_through_takes_turns() {
    crate::scope::testing::owner(|h| {
        fn is_long(name: &str, took: usize, least: usize) {
            assert!(took >= least, "{name}: {took} turns, not {least}");
        }
        let (word, none) = (h.binary(b"b"), Eterm::NIL);
        let unicode = h.list(&[a("unicode")]);
        // The subject: bytes that are only looked at, chardata, and a list of small binaries.
        let long = h.binary(&vec![b'a'; 40 << 20]);
        let (took, told) = turns_of(h, run, &[long, word, unicode]);
        assert_eq!(told, Ok(a("nomatch")));
        is_long("text", took, 10);
        let letters = h.list(&vec![Eterm::small(0xE9); 400_000]);
        let (took, told) = turns_of(h, run, &[letters, word, unicode]);
        assert_eq!(told, Ok(a("nomatch")));
        is_long("characters", took, 400_000 / 64_000);
        let binaries = h.list(&vec![word; 400_000]);
        let (took, told) = turns_of(h, run, &[binaries, word, none]);
        assert_eq!(told.unwrap().to_string(), "{match,[{0,1}]}");
        is_long("binaries", took, 400_000 / 64_000);
        // The pattern: one that is read and skipped, and one that becomes a program.
        let comments = h.binary(&[&b"(?#)".repeat(60_000)[..], b"b"].concat());
        let ways = h.binary(&[&b"a|".repeat(100_000)[..], b"b"].concat());
        for pattern in [comments, ways] {
            let (took, told) = turns_of(h, run, &[word, pattern, none]);
            assert_eq!(told.unwrap().to_string(), "{match,[{0,1}]}");
            is_long("pattern", took, 3);
        }
        // The options, and the groups that are asked for: the last ones count, in their order.
        let options = h.list(&[&vec![a("global"); 400_000][..], &[a("notempty")]].concat());
        let (took, told) = turns_of(h, run, &[word, word, options]);
        assert_eq!(told.unwrap().to_string(), "{match,[[{0,1}]]}");
        is_long("options", took, 400_000 / 64_000);
        let name = h.binary(b"n");
        let groups = [Eterm::small(0), name, Eterm::small(9)].repeat(100_000);
        let groups = h.list(&groups);
        let capture = h.tuple(&[a("capture"), groups, a("binary")]);
        let options = h.list(&[capture]);
        let named = h.binary(b"(?<n>)b");
        let (took, told) = turns_of(h, run, &[word, named, options]);
        let told = told.unwrap().tuple_elems()[1];
        assert_eq!(told.list_iter().count(), 300_000);
        assert!(told.list_iter().enumerate().all(|(i, own)| own.to_string() == if i % 3 == 0 { "<<\"b\">>" } else { "<<>>" }));
        is_long("groups", took, 3 * 300_000 / 64_000);
        // The template: one that is long, and one that is used often.
        let template = h.binary(&b"\\1x".repeat(200_000));
        let list = h.tuple(&[a("return"), a("list")]);
        let options = h.list(&[list]);
        let (took, told) = turns_of(h, replace, &[word, named, template, options]);
        let told = told.unwrap();
        assert_eq!(told.list_iter().count(), 200_000);
        assert!(told.list_iter().all(|own| own == Eterm::small(i64::from(b'x'))));
        is_long("template", took, 1_000_000 / 64_000);
        let template = h.binary(&vec![b'y'; 1 << 20]);
        let (subject, options) = (h.binary(&[b'b'; 40]), h.list(&[a("global")]));
        let (took, told) = turns_of(h, replace, &[subject, word, template, options]);
        assert_eq!(crate::binary::byte_size(told.unwrap()), 40 << 20);
        is_long("output", took, 10);
        // What is empty at the end is looked at, and left out.
        let subject = h.binary(&vec![b'b'; 300_000]);
        let options = h.list(&[a("trim")]);
        let (took, told) = turns_of(h, split, &[subject, word, options]);
        assert_eq!(told, Ok(Eterm::NIL));
        is_long("parts", took, 300_000 / 16_000);
        // A sum over what was exported, wherever it begins.
        let options = h.list(&[a("export")]);
        let exported = turns_of(h, compile, &[word, options]).1.unwrap().tuple_elems()[1];
        let own = exported.tuple_elems();
        let encoded = h.binary(&vec![7; 20 << 20]);
        let mut header = crate::binary::to_bytes(own[1]);
        header[8..12].copy_from_slice(&crate::bif_apps::crc32_update(0, bytes_of(&encoded)).to_be_bytes());
        let header = h.binary(&header);
        let exported = h.tuple(&[own[0], header, own[2], own[3], encoded]);
        let (took, told) = turns_of(h, import, &[exported]);
        is_long("sum", took, 5);
        let told = turns_of(h, run, &[word, told.unwrap()]).1;
        assert_eq!(told.unwrap().to_string(), "{match,[{0,1}]}");
    });
}

/// Options can be repeated without end: each is counted, in every builtin that takes them, and so is what
/// a `capture` asks for.
#[test]
#[cfg(not(target_arch = "wasm32"))]
fn long_lists_of_options_take_turns() {
    const MANY: usize = 400_000;
    crate::scope::testing::owner(|h| {
        let (b, x) = (h.binary(b"b"), h.binary(b"x"));
        let options = h.list(&vec![a("caseless"); MANY]);
        let same = h.tuple(&[a("newline"), a("lf")]);
        let tuples = h.list(&vec![same; MANY]);
        let groups = h.list(&vec![Eterm::small(0); MANY]);
        let capture = h.tuple(&[a("capture"), groups, a("index")]);
        let captures = h.list(&[capture]);
        type Call<'a> = (&'a str, fn(&mut Process, &[Eterm]) -> BifResult, Vec<Eterm>);
        let calls: [Call; 6] = [
            ("compile", compile, vec![b, options]),
            ("run", run, vec![b, b, options]),
            ("split", split, vec![b, b, options]),
            ("replace", replace, vec![b, b, x, options]),
            ("tuples", run, vec![b, b, tuples]),
            ("capture", run, vec![b, b, captures]),
        ];
        for (name, f, args) in calls {
            let (took, told) = turns_of(h, f, &args);
            assert!(took >= MANY / 64_000, "{name}: {took} turns");
            let told = told.unwrap_or_else(|e| panic!("{name} fails with {e:?}"));
            match name {
                "compile" => assert_eq!(told.tuple_elems()[0], a("ok")),
                "split" => assert_eq!(told.to_string(), "[<<>>,<<>>]"),
                "replace" => assert_eq!(told.to_string(), "<<\"x\">>"),
                "capture" => assert_eq!(told.tuple_elems()[1].list_iter().count(), MANY),
                _ => assert_eq!(told.to_string(), "{match,[{0,1}]}"),
            }
        }
    });
}

/// Telling what was found takes turns of its own, also of rows that there is nothing in.
#[test]
#[cfg(not(target_arch = "wasm32"))]
fn matches_are_told_in_turns() {
    const MANY: usize = 100_000;
    crate::scope::testing::owner(|h| {
        let subject = h.binary(&vec![b'a'; MANY]);
        let [global, group] = [a("global"), a("group")];
        let [but_first, first, list] = [("capture", "all_but_first"), ("capture", "first"), ("return", "list")].map(|(key, of)| h.tuple(&[a(key), a(of)]));
        type Call<'a> = (fn(&mut Process, &[Eterm]) -> BifResult, &'a str, &'a [Eterm], usize, fn(Eterm, usize) -> bool);
        // A list of what is at one place, which is an `a`.
        fn one_place(row: Eterm, i: usize) -> bool {
            row.is_cons() && row.tail() == Eterm::NIL && row.head().is_tuple() && *row.head().tuple_elems() == [Eterm::small(i as i64), Eterm::small(1)]
        }
        // How many lists or parts there are, and whether one is what it has to be at its place.
        let calls: [Call; 6] = [
            (run, "a", &[global, but_first], MANY, |row, _| row == Eterm::NIL),
            (run, "a(b)?", &[global, but_first], MANY, |row, _| row == Eterm::NIL),
            (run, "(a)", &[global, but_first], MANY, one_place),
            (run, "a", &[global, first], MANY, one_place),
            (split, "a", &[], MANY + 1, |part, _| part.is_binary() && bytes_of(&part).is_empty()),
            (split, "a", &[group, list], MANY + 1, |own, _| own.is_cons() && own.head() == Eterm::NIL && own.tail() == Eterm::NIL),
        ];
        for (f, pattern, options, count, is_told) in calls {
            let args = [subject, h.binary(pattern.as_bytes()), h.list(options)];
            let mut paused = 0;
            let answer = loop {
                match f(h.process(), &args) {
                    Err(e) if e.is_trap() => {}
                    answer => break answer.expect("an answer"),
                }
                let left = h.process().ctx.reds_left;
                let job = h.process().trap.as_ref().and_then(|trap| trap.saved::<Job>()).expect("it goes on");
                if matches!(job.stage, Stage::Tell | Stage::Parts) && job.telling.progress() > 0 {
                    paused += 1;
                    assert!(left > -100, "{pattern}: {left} left");
                }
                h.yield_now();
            };
            assert!(paused >= MANY / ELEMS_PER_RED / 4_000, "{pattern}: {paused} turns");
            let rows = if answer.is_tuple() { answer.tuple_elems()[1] } else { answer };
            assert_eq!(rows.list_iter().count(), count, "{pattern}");
            for (i, row) in rows.list_iter().enumerate() {
                assert!(is_told(row, i), "{pattern}: {row} at {i}");
            }
        }
    });
}

/// The options that a pattern begins with are read in turns, the last of a kind counts, and what they say
/// is what OTP 29.1.2 takes it for.
#[test]
fn options_before_the_pattern_are_read_in_turns() {
    // Nothing but these takes more than one turn.
    let zeros = "0".repeat(100_000);
    for (src, steps) in [("(*LF)".repeat(50_000) + "(*CR)a$", 250_000), (format!("(*CR)(*LIMIT_MATCH={zeros}1)a$"), 100_000)] {
        let mut compiling = begin(src.as_bytes(), Flags::default()).unwrap();
        let mut turns = 1;
        let (engine, pattern) = loop {
            match compiling.go_on(&mut { 1_000 }) {
                Some(made) => break made.unwrap(),
                None => turns += 1,
            }
        };
        assert!(turns >= steps / 1_000, "{turns} turns for {src:.20}");
        let c = Compiled::new(Flags::default(), engine, pattern);
        assert_eq!(next_match(&c, b"a\r", 0), Some(vec![Some((0, 1))]), "{src:.20}");
        assert_eq!(next_match(&c, b"a\n", 0), None, "{src:.20}");
    }
    let plain = Flags::default();
    let never = Flags { never_utf: true, ..plain };
    let unicode = Flags { unicode: true, ..never };
    for (src, flags, error) in [
        ("(*LIMIT_MATCH=)a", plain, Some(14)),
        ("(*LIMIT_MATCH=x)a", plain, Some(14)),
        ("(*LIMIT_MATCH=1x)a", plain, Some(15)),
        ("(*LIMIT_MATCH=1", plain, Some(15)),
        ("(*LF)(*LIMIT_MATCH=-1)a", plain, Some(19)),
        ("(*LIMIT_MATCH=4294967295)a", plain, Some(23)),
        ("(*LIMIT_MATCH=429496728)a", plain, None),
        ("(*LIMIT_HEAP=0)(*LIMIT_DEPTH=5)(*LIMIT_RECURSION=5)a", plain, None),
        ("(*UTF)a", never, Some(6)),
        ("(*LF)(*UTF)a", never, Some(11)),
        ("(*UTF)(*LF)a", never, Some(11)),
        ("(*LF)a", unicode, Some(5)),
        ("a", unicode, Some(0)),
        ("(*LF)a", never, None),
    ] {
        assert_eq!(compile_src(src.as_bytes(), flags).err().map(|e| e.1), error, "{src}");
    }
    for (src, subject, expected) in [
        ("(*NOTEMPTY)a*?", "a", &[(0, 1)][..]),
        ("(*NOTEMPTY)a*?", "ba", &[(1, 2)]),
        ("(*NOTEMPTY)", "ba", &[]),
        ("(*NOTEMPTY_ATSTART)a*?", "ba", &[(1, 1), (1, 2)]),
        ("(*LF)(*NOTEMPTY_ATSTART)x?", "ba", &[(1, 1), (2, 2)]),
    ] {
        assert_eq!(spans(src, plain, subject), expected, "{src}");
    }
}

/// What a pattern says itself of newlines cannot be changed, where OTP 29.1.2 compiles it before it is used.
#[test]
#[cfg(not(target_arch = "wasm32"))]
fn a_pattern_keeps_its_newlines() {
    crate::scope::testing::owner(|h| {
        let subject = h.binary(b"a\rb");
        let [cr, lf] = [a("cr"), a("lf")].map(|kind| h.tuple(&[a("newline"), kind]));
        let (any, only, global) = (a("bsr_unicode"), a("bsr_anycrlf"), a("global"));
        for (src, option, fits) in [
            ("(*CR)a", cr, true),
            ("(*CR)a", lf, false),
            ("(*LF)a", cr, false),
            ("a", lf, true),
            ("a", cr, false),
            ("(*BSR_ANYCRLF)a", only, true),
            ("(*BSR_ANYCRLF)a", any, false),
            ("a", only, false),
        ] {
            let pattern = h.binary(src.as_bytes());
            let compiled = turns_of(h, compile, &[pattern]).1.expect("it can be").tuple_elems()[1];
            let (one, all) = (h.list(&[option]), h.list(&[global, option]));
            let mut is = |f, args: &[Eterm], fits: bool| {
                let answer = turns_of(h, f, args).1;
                assert_eq!(answer.map(|_| ()), if fits { Ok(()) } else { Err(Exc::badarg()) }, "{src} {option}");
            };
            is(run, &[subject, compiled, one], fits);
            is(run, &[subject, pattern, one], true);
            // Options are those of the pattern, unless that says something else.
            let same = fits || src == "a";
            is(run, &[subject, pattern, all], same);
            is(split, &[subject, pattern, one], same);
            is(split, &[Eterm::NIL, pattern, one], true);
            // Nothing is searched from behind the end.
            let late = h.tuple(&[a("offset"), Eterm::small(4)]);
            let (one, all) = (h.list(&[late, option]), h.list(&[late, global, option]));
            let mut is = |f, args: &[Eterm], fits: bool| {
                let answer = turns_of(h, f, args).1;
                assert_eq!(answer.map(|_| ()), if fits { Ok(()) } else { Err(Exc::badarg()) }, "{src} {option} from behind the end");
            };
            is(run, &[subject, compiled, all], true);
            is(run, &[subject, pattern, all], true);
            is(split, &[subject, compiled, one], true);
            is(run, &[subject, compiled, one], false);
        }
        // Its mode is another matter.
        let bytes = h.binary(b"a");
        let compiled = turns_of(h, compile, &[bytes]).1.expect("it can be").tuple_elems()[1];
        let late = h.tuple(&[a("offset"), Eterm::small(4)]);
        let options = h.list(&[a("unicode"), late]);
        assert_eq!(turns_of(h, split, &[Eterm::NIL, compiled, options]).1, Ok(Eterm::NIL));
        assert_eq!(turns_of(h, split, &[subject, compiled, options]).1, Err(Exc::badarg()));
        let options = h.list(&[a("unicode"), late, global]);
        assert_eq!(turns_of(h, run, &[Eterm::NIL, compiled, options]).1, Err(Exc::badarg()));
    });
}

/// Reads a subject in turns of `reds`: how many they are, what they are charged, and the text there is.
#[cfg(not(target_arch = "wasm32"))]
fn read_in_turns(h: &mut crate::process::Proc, subject: Eterm, unicode: bool, reds: i64) -> (i64, i64, Option<Vec<u8>>) {
    let mut input = Input::new(subject, unicode).expect("a list or a binary");
    let (mut turns, mut charged) = (0, 0);
    loop {
        turns += 1;
        h.process().ctx.reds_left = reds;
        let answer = input.go_on(h.process());
        let took = reds - h.process().ctx.reds_left;
        assert!(took <= reds + 65, "{took} of {reds} in a turn");
        charged += took;
        match answer {
            Ok(false) => assert!(took >= reds, "{took} of {reds} in a turn that ends early"),
            Ok(true) => return (turns, charged, Some(crate::binary::to_bytes(input.text()))),
            Err(e) => {
                assert_eq!(e, Exc::badarg());
                return (turns, charged, None);
            }
        }
    }
}

#[test]
#[cfg(not(target_arch = "wasm32"))]
fn every_element_of_a_subject_that_is_a_list_is_counted() {
    const MANY: usize = 64_000;
    crate::scope::testing::owner(|h| {
        let (x, letter, empty) = (h.binary(b"x"), Eterm::small(120), h.binary(b""));
        let one = h.list(&[letter]);
        for (element, length) in [(letter, 1), (x, 1), (one, 1), (Eterm::NIL, 0), (empty, 0)] {
            let subject = h.list(&vec![element; MANY]);
            for unicode in [false, true] {
                let (turns, charged, text) = read_in_turns(h, subject, unicode, 100);
                assert_eq!(text, Some(vec![b'x'; length * MANY]), "{element}");
                let least = (MANY / ELEMS_PER_RED) as i64;
                assert!(charged >= least && turns >= least / 165, "{element}: {charged} in {turns} turns");
            }
        }
        // Lists in lists, each the first element of the one around it.
        let deep = (0..MANY).fold(Eterm::NIL, |inner, _| h.list(&[inner, letter]));
        let (turns, charged, text) = read_in_turns(h, deep, true, 100);
        assert_eq!(text, Some(vec![b'x'; MANY]));
        assert!(charged >= 2 * (MANY / ELEMS_PER_RED) as i64 && turns > 40, "{charged} in {turns} turns");
    });
}

#[test]
#[cfg(not(target_arch = "wasm32"))]
fn a_large_binary_in_a_subject_that_is_a_list_takes_turns() {
    crate::scope::testing::owner(|h| {
        // Characters of three bytes: a part can end inside one.
        let text = "\u{4e2d}".repeat(3 << 20);
        let whole = h.binary(text.as_bytes());
        // One that does not begin at a byte.
        let shifted: Vec<u8> = (0..=text.len())
            .map(|i| (if i == 0 { 0 } else { text.as_bytes()[i - 1] << 7 }) | text.as_bytes().get(i).map_or(0, |b| b >> 1))
            .collect();
        let shifted = h.binary(&shifted);
        let shifted = heap::make_sub_binary(h.process(), shifted, 1, text.len() as u64 * 8);
        for (element, unicode) in [(whole, false), (whole, true), (shifted, true)] {
            let subject = h.list(&[element]);
            let (turns, charged, told) = read_in_turns(h, subject, unicode, 100);
            assert!(told.as_deref() == Some(text.as_bytes()));
            let least = (text.len() / bulk::COPY_BYTES_PER_RED) as i64;
            assert!(charged >= least && turns >= least / 165, "{charged} in {turns} turns");
        }
    });
}

/// A character can go on in the next binary, wherever that is, and in nothing else.
#[test]
#[cfg(not(target_arch = "wasm32"))]
fn a_character_goes_on_in_the_next_binary() {
    crate::scope::testing::owner(|h| {
        let text = "a\u{e9}\u{4e2d}\u{1f600}z".as_bytes();
        for (i, j) in (0..=text.len()).flat_map(|i| (i..=text.len()).map(move |j| (i, j))) {
            let [first, second, third] = [&text[..i], &text[i..j], &text[j..]].map(|part| h.binary(part));
            let inner = h.list(&[second]);
            let outer = h.cons(inner, third);
            let subject = h.list(&[first, Eterm::NIL, outer]);
            assert_eq!(read_in_turns(h, subject, true, 1).2.as_deref(), Some(text), "{i} {j}");
            let subject = h.list(&[first, Eterm::small(120), second, third]);
            let whole = std::str::from_utf8(&text[..i]).is_ok();
            assert_eq!(read_in_turns(h, subject, true, 1).2.is_some(), whole, "{i} {j}");
        }
        for (element, unicode) in [(0x100, false), (-1, false), (0xD800, true), (0x11_0000, true)] {
            let subject = h.list(&[Eterm::small(97), Eterm::small(element)]);
            assert_eq!(read_in_turns(h, subject, unicode, 1).2, None, "{element}");
        }
    });
}

/// What OTP 29.1.2 can compile can be compiled here, at the most of it that it can; more can, too.
#[test]
fn what_otp_has_room_for_there_is_room_for() {
    let names = |n: usize| "(?<n>)".repeat(n);
    for (src, flags, subject) in [
        ("a".repeat(32_764), Flags::default(), "a".repeat(32_764)),
        ("[^a]".repeat(32_764), Flags::default(), "b".repeat(32_764)),
        ("[ab]".repeat(1_985), Flags::default(), "ab".repeat(993)[..1_985].to_string()),
        ("a?".repeat(32_764), Flags::default(), "aa".to_string()),
        ("a|".repeat(13_105), Flags::default(), "a".to_string()),
        ("(a)".repeat(6_552), Flags::default(), "a".repeat(6_552)),
        ("()".repeat(8_191), Flags::default(), String::new()),
        (names(8_191), Flags { dupnames: true, ..Flags::default() }, String::new()),
        ("(?:a|b)".repeat(5_040), Flags::default(), "b".repeat(5_040)),
        (r"\w".repeat(65_529), Flags::default(), "a".repeat(65_529)),
        (r"\b".repeat(65_529) + "a", Flags::default(), "a".to_string()),
        (r"\R".repeat(65_529), Flags::default(), "\n".repeat(65_529)),
        (r"\pL".repeat(21_843), Flags { unicode: true, ..Flags::default() }, "é".repeat(21_843)),
        ("a{1000}?".repeat(16) + "a", Flags::default(), "a".repeat(16_001)),
        (r"\R{1000}".repeat(16) + "a", Flags::default(), "\n".repeat(16_000) + "a"),
        ("a{65535}".to_string(), Flags::default(), "a".repeat(65_535)),
        (r"(a)\1{1000}".repeat(3), Flags::default(), "a".repeat(3_003)),
        (r"(a)".to_string() + &r"(?<=\1)".repeat(10_000), Flags::default(), "a".to_string()),
    ] {
        // From one place: from each, a test takes too long.
        let flags = Flags { anchored: true, ..flags };
        let c = compile_src(src.as_bytes(), flags).unwrap_or_else(|e| panic!("{src:.10}: {e:?}"));
        let whole = next_match(&c, subject.as_bytes(), 0).unwrap_or_else(|| panic!("{src:.10} does not match"))[0];
        assert_eq!(whole, Some((0, subject.len())), "{src:.10}");
    }
    for src in ["a{1000}".repeat(16_382), r"\R{1000}".repeat(16_382), r"(a)".to_string() + &r"\1{1000}".repeat(1_000)] {
        assert!(compile_src(src.as_bytes(), Flags::default()).is_ok(), "{src:.10}");
    }
    // How often OTP has these repeated, exactly and at most.
    for (body, exactly, at_most) in [
        ("a", 8_191, 4_369),
        ("ab", 6_552, 3_855),
        (r"\w", 9_361, 4_681),
        (r"\w\w", 8_191, 4_369),
        (r"\w?", 8_191, 4_369),
        (r"\w?\w?\w?\w?\w?\w?\w?\w?", 2_978, 2_259),
        (r"(?:\w?\w?\w?\w?\w?\w?\w?\w?){100}", 29, 29),
        (r"(?:\w\w\w\w\w\w\w\w){10}", 448, 428),
        (r"\w+", 8_191, 4_369),
        (r"\w+\w+\w+\w+", 4_680, 3_120),
        ("|", 7_281, 4_095),
        ("|||||||", 2_427, 1_927),
        ("a{1000}", 6_552, 3_855),
        (r"\w{0,1000}", 6_552, 3_855),
        (r"\w{0,1000}\w{0,1000}\w{0,1000}", 3_640, 2_621),
        ("(a)", 4_095, 2_849),
        (r"\b\b\b\b\b\b\b\b", 4_680, 3_120),
    ] {
        for src in [format!("(?:{body}){{{exactly}}}"), format!("(?:{body}){{0,{at_most}}}")] {
            let made = compile_src(src.as_bytes(), Flags::default());
            assert!(made.is_ok(), "{src}: {:?}", made.err());
        }
    }
    for (src, offset) in [("()".repeat(8_192), None), ("(?<".to_string() + &"n".repeat(129) + ">)", Some(132))] {
        let error = compile_src(src.as_bytes(), Flags::default()).err().expect("OTP refuses it");
        assert!(offset.is_none_or(|offset| offset == error.1), "{src:.10}: {error:?}");
    }
}

/// Groups of one name, as OTP 29.1.2 tells them, and what else the options say of them.
#[test]
#[cfg(not(target_arch = "wasm32"))]
fn groups_are_told_by_their_names() {
    crate::scope::testing::owner(|h| {
        let mut told = |f: fn(&mut Process, &[Eterm]) -> BifResult, subject: &str, pattern: &str, options: &str| {
            // The options as a term: `[...]` of what stands here for one.
            let capture = |h: &mut crate::process::Proc, of: &str, ty: &str| {
                let items: Vec<_> = of.split(',').filter(|own| !own.is_empty()).map(|own| own.parse().map_or_else(|_| h.binary(own.as_bytes()), Eterm::small)).collect();
                let items = h.list(&items);
                h.tuple(&[a("capture"), items, a(ty)])
            };
            let options: Vec<_> = options.split_whitespace().map(|own| match own.split_once(':') {
                Some((name @ ("newline" | "return" | "capture"), kind)) => h.tuple(&[a(name), a(kind)]),
                Some((ty, of)) => capture(h, of, ty),
                None => a(own),
            }).collect();
            let args = [h.binary(subject.as_bytes()), h.binary(pattern.as_bytes()), h.list(&options)];
            turns_of(h, f, &args).1.expect("an answer").to_string()
        };
        // One number for the groups in several branches, and what is after them.
        assert_eq!(told(run, "bcd", "(?|(a)|(?<n>b)(c))(d)", "index:n,1,2,3"), "{match,[{0,1},{0,1},{1,1},{2,1}]}");
        assert_eq!(told(run, "axz", "(?|(a)(x)|(b))(z)", "index:1,2,3"), "{match,[{0,1},{1,1},{2,1}]}");
        // The first that is set of those with a name, wherever that is.
        assert_eq!(told(run, "b", "(?:(?<n>a)|(?<n>b)|(?<n>c))", "dupnames binary:n"), "{match,[<<\"b\">>]}");
        assert_eq!(told(run, "ab", "(?<n>a)(?<n>b)", "dupnames binary:n"), "{match,[<<\"a\">>]}");
        assert_eq!(told(run, "c", "(?:(?<n>a)|(?<n>b))?c", "dupnames index:n"), "{match,[{-1,0}]}");
        assert_eq!(told(run, "abcb", "(?:(?<n>a)|(?<n>b)|(?<m>c))", "dupnames global index:n,m"), "{match,[[{0,1},{-1,0}],[{1,1},{-1,0}],[{-1,0},{2,1}],[{3,1},{-1,0}]]}");
        // As often as it is asked for, in that order.
        assert_eq!(told(run, "xab", "(?<n>a)|(?<m>x)|(?<n>b)", "dupnames global binary:n,m,n,0,n"), "{match,[[<<>>,<<\"x\">>,<<>>,<<\"x\">>,<<>>],[<<\"a\">>,<<>>,<<\"a\">>,<<\"a\">>,<<\"a\">>],[<<\"b\">>,<<>>,<<\"b\">>,<<\"b\">>,<<\"b\">>]]}");
        // Of several options the last counts, with all that is in it.
        assert_eq!(told(run, "ab", "(?<a>a)(?<b>b)", "binary:a binary:b"), "{match,[<<\"b\">>]}");
        assert_eq!(told(run, "ab", "(?<a>a)(?<b>b)", "binary:b binary:a"), "{match,[<<\"a\">>]}");
        assert_eq!(told(run, "ab", "(?<a>a)(?<b>b)", "binary:a,b index:"), "match");
        // An empty match that is found once more, with other groups, is told if those are.
        assert_eq!(told(run, "\rab", "(?<x>(\\s\\K)?)", "global capture:first"), "{match,[[{1,0}],[{2,0}],[{3,0}]]}");
        assert_eq!(told(run, "\rab", "(?<x>(\\s\\K)?)", "global capture:all"), "{match,[[{1,0},{0,1},{0,1}],[{1,0},{1,0}],[{2,0},{2,0}],[{3,0},{3,0}]]}");
        for (subject, pattern, options, expected) in [
            ("aab", r"(a)\K|()", "index:0,9", "{match,[[{1,0},{-1,0}],[{2,0},{-1,0}],[{3,0},{-1,0}]]}"),
            ("aab", r"(a)\K|()", "index:2", "{match,[[{-1,0}],[{-1,0}],[{2,0}],[{3,0}]]}"),
            ("aab", r"(a)\K|()", "index:1", "{match,[[{0,1}],[{1,1}],[{-1,0}],[{-1,0}]]}"),
            // Of those with a name the one that is meant counts, whichever that is.
            ("aab", r"(a)\K(?<x>)|(?=(?<x>))", "dupnames index:x", "{match,[[{1,0}],[{2,0}],[{3,0}]]}"),
            ("aab", r"(a)\K(?<x>)|(?=(?<x>))", "dupnames capture:all_names", "{match,[[{1,0}],[{2,0}],[{3,0}]]}"),
            ("aab", r"(a)\K(?<x>)|(?=(?<x>))", "dupnames index:x,1", "{match,[[{1,0},{0,1}],[{2,0},{1,1}],[{2,0},{-1,0}],[{3,0},{-1,0}]]}"),
            ("aab", r"(a)\K(?<x>)|(?=(?<x>))", "dupnames index:2", "{match,[[{1,0}],[{2,0}],[{-1,0}],[{-1,0}]]}"),
            // Asked with every kind of groups that may be told.
            ("ab", r"(a)\K|()|(z)", "capture:all", "{match,[[{1,0},{0,1}],[{1,0},{-1,0},{1,0}],[{2,0},{-1,0},{2,0}]]}"),
            ("ab", r"(a)\K|()|(z)", "capture:first", "{match,[[{1,0}],[{2,0}]]}"),
            ("ab", r"(a)\K|()|(z)", "index:0", "{match,[[{1,0}],[{2,0}]]}"),
            ("ab", r"(a)\K|()|(z)", "index:0,1", "{match,[[{1,0},{0,1}],[{1,0},{-1,0}],[{2,0},{-1,0}]]}"),
            ("ab", r"(a)\K|()|(z)", "index:0,2", "{match,[[{1,0},{-1,0}],[{1,0},{1,0}],[{2,0},{2,0}]]}"),
            ("ab", r"(a)\K|()|(z)", "index:0,3", "{match,[[{1,0},{-1,0}],[{2,0},{-1,0}]]}"),
            ("ab", r"(a)\K|()|(z)", "index:3", "{match,[[{-1,0}],[{-1,0}]]}"),
            ("ab", r"(a)\K|()|(z)", "index:0,99", "{match,[[{1,0},{-1,0}],[{2,0},{-1,0}]]}"),
            ("ab", r"(a)\K|()|(z)", "index:0,nosuch", "{match,[[{1,0},{-1,0}],[{2,0},{-1,0}]]}"),
            ("ab", r"(a)\K|(?=b)|(z)", "capture:all", "{match,[[{1,0},{0,1}],[{1,0}]]}"),
            ("ab", r"(a)\K|(?=b)|(z)", "capture:first", "{match,[[{1,0}]]}"),
            ("ab", r"(a)\K|(?=b)|(z)", "index:0", "{match,[[{1,0}]]}"),
            ("ab", r"(a)\K|(?=b)|(z)", "index:0,1", "{match,[[{1,0},{0,1}],[{1,0},{-1,0}]]}"),
            ("ab", r"(a)\K|(?=b)|(z)", "index:0,2", "{match,[[{1,0},{-1,0}]]}"),
            ("ab", r"(a)\K|(?=b)|(z)", "index:0,3", "{match,[[{1,0},{-1,0}]]}"),
            ("ab", r"(a)\K|(?=b)|(z)", "index:3", "{match,[[{-1,0}]]}"),
            ("ab", r"(a)\K|(?=b)|(z)", "index:0,99", "{match,[[{1,0},{-1,0}]]}"),
            ("ab", r"(a)\K|(?=b)|(z)", "index:0,nosuch", "{match,[[{1,0},{-1,0}]]}"),
        ] {
            assert_eq!(told(run, subject, pattern, &format!("global {options}")), expected, "{pattern} {options}");
        }
        // Where OTP is mistaken: docs/OTP29_CONFORMANCE.md.
        assert_eq!(told(run, "b", "(?J)(?<n>a)|(?<n>b)", "list:n"), "{match,[\"b\"]}");
        assert_eq!(told(run, "ab", "(a)(b)", "global list:0 index:0,1,2"), "{match,[[{0,2},{0,1},{1,1}]]}");
        assert_eq!(told(split, "aab", r"|aa\K", "return:list"), "[\"aa\",\"b\",[]]");
        // `firstline`: up to the first newline, of the kind that is one, and only where a match begins.
        for (newline, subject, expected) in [
            ("lf", "a\nb", "nomatch"),
            ("lf", "a\rb", "{match,[{2,1}]}"),
            ("cr", "a\rb", "nomatch"),
            ("cr", "a\nb", "{match,[{2,1}]}"),
            ("crlf", "a\r\nb", "nomatch"),
            ("crlf", "a\nb", "{match,[{2,1}]}"),
            ("crlf", "a\rb", "{match,[{2,1}]}"),
            ("anycrlf", "a\rb", "nomatch"),
            ("anycrlf", "a\nb", "nomatch"),
            ("any", "a\x0bb", "nomatch"),
            ("anycrlf", "a\x0bb", "{match,[{2,1}]}"),
        ] {
            assert_eq!(told(run, subject, "b", &format!("firstline newline:{newline}")), expected, "{newline} {subject:?}");
        }
        assert_eq!(told(run, "a\nb", r"\nb", "firstline"), "{match,[{1,2}]}");
        assert_eq!(told(run, "a\nb", r"a\n\Kb", "firstline"), "{match,[{2,1}]}");
    });
}
