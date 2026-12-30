//! The `records` BIFs against OTP 29.1.2 (`erts/emulator/beam/erl_record.c`). Every expected
//! string is the `~p` output OTP 29.1.2 printed for the same call, as
//! `try {ok, F()} catch error:R -> {error, R} end`.

mod common;

use beamrt::atom::atom;
use beamrt::bif::BifResult;
use beamrt::term::Eterm as E;
use beamrt::{Proc, SpawnOpts};
use common::spawn_and_wait;

fn run(test: impl FnOnce(&mut Proc) + Send + 'static) {
    beamrt::bif::link_all_bif_families();
    let exit = spawn_and_wait(test, SpawnOpts::default());
    assert_eq!(
        exit.term,
        E::NORMAL,
        "test process exited with {}",
        exit.term
    );
}

fn show(r: BifResult) -> String {
    match r {
        Ok(v) => format!("{{ok,{v}}}"),
        Err(e) => format!("{{error,{}}}", e.reason),
    }
}

fn map(p: &mut Proc, pairs: &[(E, E)]) -> E {
    beamrt::map::from_pairs(p.process(), pairs)
}

fn exported(p: &mut Proc, b: bool) -> E {
    map(p, &[(atom("is_exported"), E::from_bool(b))])
}

fn pair(p: &mut Proc, k: E, v: i64) -> E {
    p.tuple(&[k, E::small(v)])
}

#[test]
fn records_create_takes_a_field_list_and_needs_no_definition() {
    run(|p| {
        let yes = exported(p, true);
        let no = exported(p, false);
        let (other, q, x, y) = (atom("other"), atom("q"), atom("x"), atom("y"));
        let create = |p: &mut Proc, m: E, n: E, fs: E, o: E| {
            show(p.call_bif("records", "create", &[m, n, fs, o]))
        };
        let x1 = pair(p, x, 1);
        let fs = p.list(&[x1]);
        assert_eq!(create(p, other, q, fs, yes), "{ok,#other:q{x = 1}}");
        let (y1, x2) = (pair(p, y, 1), pair(p, x, 2));
        let fs = p.list(&[y1, x2]);
        assert_eq!(create(p, other, q, fs, yes), "{ok,#other:q{y = 1,x = 2}}");
        assert_eq!(create(p, other, atom("e"), E::NIL, no), "{ok,#other:e{}}");

        let m = map(p, &[(x, E::small(1))]);
        let empty = map(p, &[]);
        assert_eq!(create(p, other, q, m, empty), "{error,badarg}");
        assert_eq!(create(p, other, q, m, yes), "{error,badarg}");
        assert_eq!(
            create(p, E::small(1), q, E::NIL, yes),
            "{error,{badrecord,q}}"
        );
        assert_eq!(
            create(p, other, E::small(2), E::NIL, yes),
            "{error,{badrecord,2}}"
        );
        let notmap = atom("notmap");
        assert_eq!(
            create(p, other, q, E::NIL, notmap),
            "{error,{badmap,notmap}}"
        );
        assert_eq!(create(p, other, q, E::NIL, empty), "{error,badarg}");
        let extra = map(
            p,
            &[(atom("is_exported"), E::TRUE), (atom("extra"), E::small(1))],
        );
        assert_eq!(create(p, other, q, E::NIL, extra), "{error,badarg}");
        let wrong_key = map(p, &[(atom("other"), E::TRUE)]);
        assert_eq!(create(p, other, q, E::NIL, wrong_key), "{error,badarg}");
        let not_bool = map(p, &[(atom("is_exported"), atom("maybe"))]);
        assert_eq!(create(p, other, q, E::NIL, not_bool), "{error,badarg}");

        let improper = beamrt::heap::make_list_with_tail(p.process(), &[x1], atom("tail"));
        assert_eq!(create(p, other, q, improper, yes), "{error,badarg}");
        let fs = p.list(&[x1, x]);
        assert_eq!(create(p, other, q, fs, yes), "{error,badarg}");
        let triple = p.tuple(&[x, E::small(1), E::small(2)]);
        let fs = p.list(&[triple]);
        assert_eq!(create(p, other, q, fs, yes), "{error,badarg}");
        let k = p.list(&[E::small(i64::from(b'k'))]);
        let k1 = pair(p, k, 1);
        let fs = p.list(&[k1]);
        assert_eq!(
            create(p, other, q, fs, yes),
            "{error,{badfield,{{other,q},\"k\"}}}"
        );
        // Elements are checked in list order: the bad key comes before the bad element.
        let fs = p.list(&[k1, atom("bad")]);
        assert_eq!(
            create(p, other, q, fs, yes),
            "{error,{badfield,{{other,q},\"k\"}}}"
        );
        let x2 = pair(p, x, 2);
        let fs = p.list(&[x1, x2]);
        assert_eq!(create(p, other, q, fs, yes), "{error,badarg}");
        // Duplicates are only rejected after every key passed the atom check.
        let one3 = pair(p, E::small(1), 3);
        let fs = p.list(&[x1, x2, one3]);
        assert_eq!(
            create(p, other, q, fs, yes),
            "{error,{badfield,{{other,q},1}}}"
        );
    });
}

#[test]
fn records_accessors_and_update_match_otp() {
    run(|p| {
        let yes = exported(p, true);
        let no = exported(p, false);
        let (other, q, x, y, z) = (atom("other"), atom("q"), atom("x"), atom("y"), atom("z"));
        let (y1, x2) = (pair(p, y, 1), pair(p, x, 2));
        let fs = p.list(&[y1, x2]);
        let r = p
            .call_bif("records", "create", &[other, q, fs, yes])
            .unwrap();
        let r0 = p
            .call_bif("records", "create", &[other, atom("e"), E::NIL, no])
            .unwrap();
        let call = |p: &mut Proc, f: &str, a: &[E]| show(p.call_bif("records", f, a));

        assert_eq!(call(p, "get_field_names", &[r]), "{ok,[y,x]}");
        assert_eq!(call(p, "is_exported", &[r]), "{ok,true}");
        assert_eq!(call(p, "is_exported", &[r0]), "{ok,false}");
        assert_eq!(call(p, "get_module", &[r]), "{ok,other}");
        assert_eq!(call(p, "get_name", &[r]), "{ok,q}");
        assert_eq!(call(p, "get_field_names", &[r0]), "{ok,[]}");

        assert_eq!(call(p, "get", &[x, r]), "{ok,2}");
        assert_eq!(call(p, "get", &[z, r]), "{error,badarg}");
        let sx = p.list(&[E::small(i64::from(b'x'))]);
        assert_eq!(call(p, "get", &[sx, r]), "{error,badarg}");
        let tup = p.tuple(&[q, E::small(1)]);
        assert_eq!(call(p, "get", &[x, tup]), "{error,badarg}");
        let tq = p.tuple(&[q]);
        assert_eq!(call(p, "get_module", &[tq]), "{error,badarg}");
        assert_eq!(call(p, "get_name", &[E::small(1)]), "{error,badarg}");
        assert_eq!(
            call(p, "get_field_names", &[E::small(1)]),
            "{error,{badrecord,1}}"
        );
        assert_eq!(
            call(p, "is_exported", &[E::small(1)]),
            "{error,{badrecord,1}}"
        );

        let x9 = map(p, &[(x, E::small(9))]);
        let y9 = map(p, &[(y, E::small(9))]);
        let z9 = map(p, &[(z, E::small(9))]);
        let wild = atom("_");
        assert_eq!(
            call(p, "update", &[r, other, q, x9]),
            "{ok,#other:q{y = 1,x = 9}}"
        );
        assert_eq!(
            call(p, "update", &[r, atom("nomod"), wild, x9]),
            "{ok,#other:q{y = 1,x = 9}}"
        );
        assert_eq!(
            call(p, "update", &[r, E::small(1), wild, y9]),
            "{ok,#other:q{y = 9,x = 2}}"
        );
        assert_eq!(
            call(p, "update", &[r, other, atom("r"), x9]),
            "{error,{badrecord,r}}"
        );
        assert_eq!(
            call(p, "update", &[r, E::small(1), q, x9]),
            "{error,{badrecord,q}}"
        );
        assert_eq!(
            call(p, "update", &[r, other, E::small(1), x9]),
            "{error,{badrecord,1}}"
        );
        let x9l = pair(p, x, 9);
        let lst = p.list(&[x9l]);
        assert_eq!(
            call(p, "update", &[r, other, q, lst]),
            "{error,{badmap,[{x,9}]}}"
        );
        let empty = map(p, &[]);
        assert_eq!(
            p.call_bif("records", "update", &[r, other, q, empty]),
            Ok(r)
        );
        assert_eq!(
            call(p, "update", &[r, other, q, z9]),
            "{error,{badfield,{{other,q},z}}}"
        );
        let notrec = atom("notrec");
        assert_eq!(
            call(p, "update", &[notrec, other, q, x9]),
            "{error,{badrecord,notrec}}"
        );
        let notmap = atom("notmap");
        assert_eq!(
            call(p, "update", &[notrec, other, q, notmap]),
            "{error,{badrecord,notrec}}"
        );
    });
}

/// `is_exported` belongs to each record: creating the same shape with the other flag leaves
/// earlier records alone, and the two are different terms.
#[test]
fn records_keep_their_own_is_exported() {
    run(|p| {
        let (m, q, x) = (atom("m"), atom("q"), atom("x"));
        let x1 = pair(p, x, 1);
        let fs = p.list(&[x1]);
        let yes = exported(p, true);
        let no = exported(p, false);
        let t = p.call_bif("records", "create", &[m, q, fs, yes]).unwrap();
        let f = p.call_bif("records", "create", &[m, q, fs, no]).unwrap();
        let is_exp = |p: &mut Proc, r: E| p.call_bif("records", "is_exported", &[r]).unwrap();
        assert_eq!(is_exp(p, t), E::TRUE);
        assert_eq!(is_exp(p, f), E::FALSE);
        assert!(!beamrt::term::eq_exact(t, f));
    });
}

/// With several unknown fields `update/4` reports one of them (OTP takes the first in map key
/// order, atom index order for atoms: `erl_record.c:836-915`).
#[test]
fn records_update_reports_one_unknown_field() {
    run(|p| {
        let (m, q, x) = (atom("m"), atom("q"), atom("x"));
        let x1 = pair(p, x, 1);
        let fs = p.list(&[x1]);
        let yes = exported(p, true);
        let r = p.call_bif("records", "create", &[m, q, fs, yes]).unwrap();
        let (a, b) = (atom("zz_a"), atom("zz_b"));
        let ups = map(p, &[(a, E::small(1)), (b, E::small(2))]);
        let got = show(p.call_bif("records", "update", &[r, m, q, ups]));
        assert!(
            got == "{error,{badfield,{{m,q},zz_a}}}" || got == "{error,{badfield,{{m,q},zz_b}}}",
            "{got}"
        );
    });
}
