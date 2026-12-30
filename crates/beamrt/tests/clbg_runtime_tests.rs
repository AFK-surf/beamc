//! Runtime pieces the CLBG programs need (Track 8A): `open_port({fd, In, Out}, _)`, `re`,
//! group leaders and the `user` I/O server, and the lock-free BIF / NIF lookup.

use beamrt::atom;
use beamrt::bif;
use beamrt::heap;
use beamrt::process::Proc;
use beamrt::scheduler::{self, SpawnOpts};
use beamrt::term::Eterm;
use std::io::{Read, Write};
use std::os::fd::AsRawFd;
use std::time::{Duration, Instant};

fn a(s: &str) -> Eterm {
    atom::atom(s)
}

fn run(f: impl FnOnce(&mut Proc) + Send + 'static) {
    // No compiled program descriptor here: link the `re` family by hand.
    bif::link_all_bif_families();
    let r = scheduler::spawn_and_wait(
        f,
        SpawnOpts {
            stack_reserve: 64 << 20,
            ..Default::default()
        },
    );
    assert_eq!(format!("{}", r.term), "normal");
}

fn s(t: Eterm) -> String {
    format!("{t}")
}

fn bin(p: &mut Proc, b: &str) -> Eterm {
    p.binary(b.as_bytes())
}

fn charlist(p: &mut Proc, s: &str) -> Eterm {
    heap::make_charlist(p.process(), s)
}

fn call(p: &mut Proc, m: &str, f: &str, args: &[Eterm]) -> Eterm {
    p.call_bif(m, f, args)
        .unwrap_or_else(|e| panic!("{m}:{f}/{} raised {e:?}", args.len()))
}

fn next_msg(p: &mut Proc) -> String {
    s(p.receive_any(Some(Duration::from_secs(5)))
        .expect("message within 5 s"))
}

// ------------------------------------------------------------------------------------------
// G2: {fd, In, Out} ports
// ------------------------------------------------------------------------------------------

#[test]
fn fd_port_line_mode_input_then_exit_normal_message() {
    let (r, mut w) = std::io::pipe().unwrap();
    let rfd = r.as_raw_fd();
    run(move |p| {
        let name = p.tuple(&[a("fd"), Eterm::small(rfd as i64), Eterm::small(1)]);
        let line = p.tuple(&[a("line"), Eterm::small(4)]);
        let opts = p.list(&[a("in"), a("binary"), line]);
        let port = call(p, "erlang", "open_port", &[name, opts]);
        assert!(port.is_port());
        // OTP 29: "ab" eol; "cdefgh\r\n" -> noeol "cdef", eol "gh"; trailing "xy" at EOF is
        // noeol; then {'EXIT', Port, normal}, as the owner traps exits.
        call(p, "erlang", "process_flag", &[a("trap_exit"), a("true")]);
        w.write_all(b"ab\ncdefgh\r\nxy").unwrap();
        drop(w);
        let ps = s(port);
        assert_eq!(next_msg(p), format!("{{{ps},{{data,{{eol,<<\"ab\">>}}}}}}"));
        assert_eq!(
            next_msg(p),
            format!("{{{ps},{{data,{{noeol,<<\"cdef\">>}}}}}}")
        );
        assert_eq!(next_msg(p), format!("{{{ps},{{data,{{eol,<<\"gh\">>}}}}}}"));
        assert_eq!(
            next_msg(p),
            format!("{{{ps},{{data,{{noeol,<<\"xy\">>}}}}}}")
        );
        assert_eq!(next_msg(p), format!("{{'EXIT',{ps},normal}}"));
        drop(r);
    });
}

#[test]
fn fd_port_stream_input_with_eof_option() {
    let (r, mut w) = std::io::pipe().unwrap();
    let rfd = r.as_raw_fd();
    run(move |p| {
        let name = p.tuple(&[a("fd"), Eterm::small(rfd as i64), Eterm::small(1)]);
        let opts = p.list(&[a("in"), a("eof")]);
        let port = call(p, "erlang", "open_port", &[name, opts]);
        w.write_all(b"hi").unwrap();
        drop(w);
        let ps = s(port);
        assert_eq!(next_msg(p), format!("{{{ps},{{data,\"hi\"}}}}"));
        assert_eq!(next_msg(p), format!("{{{ps},eof}}"));
        // With `eof` the port stays open until closed.
        assert_eq!(s(call(p, "erlang", "port_close", &[port])), "true");
        drop(r);
    });
}

#[test]
fn fd_port_output_writes_iolists_to_the_descriptor() {
    let (mut r, w) = std::io::pipe().unwrap();
    let wfd = w.as_raw_fd();
    run(move |p| {
        let name = p.tuple(&[a("fd"), Eterm::small(0), Eterm::small(wfd as i64)]);
        let opts = p.list(&[a("out"), a("binary")]);
        let port = call(p, "erlang", "open_port", &[name, opts]);
        let b = bin(p, "GGCC\n");
        let c = charlist(p, "TT");
        let io = p.list(&[b, c, Eterm::small(b'\n' as i64)]);
        assert_eq!(s(call(p, "erlang", "port_command", &[port, io])), "true");
        // `Port ! {self(), {command, Data}}` from the owner.
        let d = bin(p, "end\n");
        let cmd = p.tuple(&[a("command"), d]);
        let me = p.pid();
        let msg = p.tuple(&[me, cmd]);
        call(p, "erlang", "send", &[port, msg]);
        call(p, "erlang", "port_close", &[port]);
        drop(w);
    });
    let mut out = String::new();
    r.read_to_string(&mut out).unwrap();
    assert_eq!(out, "GGCC\nTT\nend\n");
}

#[test]
fn fd_port_rejects_bad_descriptors() {
    run(|p| {
        let name = p.tuple(&[a("fd"), Eterm::small(-1), Eterm::small(1)]);
        let opts = p.list(&[a("out")]);
        assert!(p.call_bif("erlang", "open_port", &[name, opts]).is_err());
    });
}

#[test]
fn fd_port_with_a_two_tuple_name_is_badarg() {
    run(|p| {
        let name = p.tuple(&[a("fd"), Eterm::small(0)]);
        let opts = p.list(&[]);
        let e = p.call_bif("erlang", "open_port", &[name, opts]).unwrap_err();
        assert_eq!(e.reason, Eterm::BADARG);
    });
}

// ------------------------------------------------------------------------------------------
// G4: re
// ------------------------------------------------------------------------------------------

#[test]
fn re_compile_run_global_caseless_counts_like_regexredux() {
    run(|p| {
        let pat = charlist(p, "agggtaaa|tttaccct");
        let opts = p.list(&[a("caseless")]);
        let r = call(p, "re", "compile", &[pat, opts]);
        let e = r.tuple_elems();
        assert_eq!(e[0], a("ok"));
        let mp = e[1];
        assert_eq!(s(mp.tuple_elems()[0]), "re_pattern");
        let subj = bin(p, "xxAGGGTAAAyytttaccctAgggtaaa");
        let g = p.list(&[a("global")]);
        let m = call(p, "re", "run", &[subj, mp, g]);
        assert_eq!(s(m), "{match,[[{2,8}],[{12,8}],[{20,8}]]}");
        let none = bin(p, "acgt");
        assert_eq!(s(call(p, "re", "run", &[none, mp, g])), "nomatch");
    });
}

#[test]
fn re_literal_brackets_and_posix_classes() {
    run(|p| {
        for (subject, pattern, expected) in [
            ("[", "[[]", "{match,[{0,1}]}"),
            ("]", "[]]", "{match,[{0,1}]}"),
            ("A", "[^[]", "{match,[{0,1}]}"),
            ("x[9]", r"[[\](),[:digit:]]+", "{match,[{1,3}]}"),
            ("x[a]", r"[[\](),[:digit:]]+", "{match,[{1,1}]}"),
            ("ab", "(?x)a # [\n [bc]", "{match,[{0,2}]}"),
            ("ab#", "(?x:a # [\n [bc])#", "{match,[{0,3}]}"),
            ("ab#", "(?x)a # [\n (?-x:[bc]#)", "{match,[{0,3}]}"),
        ] {
            let subject = bin(p, subject);
            let pattern = bin(p, pattern);
            assert_eq!(s(call(p, "re", "run", &[subject, pattern])), expected);
        }
    });
}

#[test]
fn re_run_capture_types_offset_and_groups() {
    run(|p| {
        let subj = bin(p, "key=val; k2=v2");
        let pat = bin(p, "(\\w+)=(\\w+)");
        let ty = p.tuple(&[a("capture"), a("all_but_first"), a("binary")]);
        let opts = p.list(&[ty]);
        assert_eq!(
            s(call(p, "re", "run", &[subj, pat, opts])),
            "{match,[<<\"key\">>,<<\"val\">>]}"
        );
        let ty = p.tuple(&[a("capture"), a("first"), a("list")]);
        let off = p.tuple(&[a("offset"), Eterm::small(5)]);
        let opts = p.list(&[ty, off]);
        assert_eq!(
            s(call(p, "re", "run", &[subj, pat, opts])),
            "{match,[\"k2=v2\"]}"
        );
        // Unset groups (OTP 29.1.2): left out at the end with `all`, `{-1,0}` / `[]` when
        // asked for explicitly.
        let pat2 = bin(p, "(x)?k");
        let o = p.list(&[]);
        assert_eq!(s(call(p, "re", "run", &[subj, pat2, o])), "{match,[{0,1}]}");
        let k = bin(p, "k");
        let pat3 = bin(p, "(k)(x)?");
        let l = p.list(&[Eterm::small(1), Eterm::small(2)]);
        let c = p.tuple(&[a("capture"), l, a("list")]);
        let o = p.list(&[c]);
        assert_eq!(s(call(p, "re", "run", &[k, pat3, o])), "{match,[\"k\",[]]}");
        let l = p.list(&[Eterm::small(2)]);
        let c = p.tuple(&[a("capture"), l, a("index")]);
        let o = p.list(&[c]);
        assert_eq!(s(call(p, "re", "run", &[k, pat3, o])), "{match,[{-1,0}]}");
        let none = p.tuple(&[a("capture"), a("none")]);
        let o = p.list(&[none]);
        assert_eq!(s(call(p, "re", "run", &[subj, pat, o])), "match");
    });
}

#[test]
fn re_replace_global_with_backrefs_and_return_types() {
    run(|p| {
        // regexredux's final patterns, in order, on a small text.
        let mut text = bin(p, "tHaNt aND caN HaS WaS a BY <x>|ab|cd|");
        for (pat, rep) in [
            ("tHa[Nt]", "<4>"),
            ("aND|caN|Ha[DS]|WaS", "<3>"),
            ("a[NSt]|BY", "<2>"),
            ("<[^>]*>", "|"),
            ("\\|[^|][^|]*\\|", "-"),
        ] {
            let pt = charlist(p, pat);
            let rp = charlist(p, rep);
            let ret = p.tuple(&[a("return"), a("binary")]);
            let o = p.list(&[ret, a("caseless"), a("global"), a("never_utf")]);
            text = call(p, "re", "replace", &[text, pt, rp, o]);
        }
        // Checked against OTP 29.1.2 `re:replace/4` with the same options.
        assert_eq!(s(text), "<<\"- - - |-cd|\">>");
        let subj = bin(p, "a-b c-d");
        let pt = bin(p, "(\\w)-(\\w)");
        let rp = bin(p, "\\2+\\1[&]");
        let ret = p.tuple(&[a("return"), a("list")]);
        let o = p.list(&[a("global"), ret]);
        assert_eq!(
            s(call(p, "re", "replace", &[subj, pt, rp, o])),
            "\"b+a[a-b] d+c[c-d]\""
        );
    });
}

#[test]
fn re_compile_error_split_and_unicode() {
    run(|p| {
        let bad = bin(p, "a(b");
        let r = call(p, "re", "compile", &[bad]);
        assert_eq!(r.tuple_elems()[0], a("error"));
        let subj = bin(p, "a,b,,c,,");
        let pt = bin(p, ",");
        assert_eq!(
            s(call(p, "re", "split", &[subj, pt])),
            "[<<\"a\">>,<<\"b\">>,<<>>,<<\"c\">>,<<>>,<<>>]"
        );
        let o = p.list(&[a("trim")]);
        assert_eq!(
            s(call(p, "re", "split", &[subj, pt, o])),
            "[<<\"a\">>,<<\"b\">>,<<>>,<<\"c\">>]"
        );
        // unicode: byte offsets into the UTF-8 encoding, like PCRE.
        let u = charlist(p, "héllo");
        let pt = charlist(p, "l+");
        let o = p.list(&[a("unicode")]);
        assert_eq!(s(call(p, "re", "run", &[u, pt, o])), "{match,[{3,2}]}");
    });
}

#[test]
fn re_global_run_traps_and_stays_correct_on_many_matches() {
    run(|p| {
        // 3 * MATCHES_PER_SLICE + 7 matches: the BIF traps between slices.
        let n = 3 * beamrt::re::MATCHES_PER_SLICE + 7;
        let text = "ab".repeat(n);
        let subj = p.binary(text.as_bytes());
        let pt = bin(p, "b");
        let none = p.tuple(&[a("capture"), a("first"), a("index")]);
        let o = p.list(&[a("global"), none]);
        let r = call(p, "re", "run", &[subj, pt, o]);
        let l = r.tuple_elems()[1];
        assert_eq!(l.proper_list_len(), Some(n));
        assert_eq!(
            s(l.list_iter().last().unwrap()),
            format!("[{{{},1}}]", 2 * n - 1)
        );
    });
}

// ------------------------------------------------------------------------------------------
// G1: group leaders and the `user` I/O server
// ------------------------------------------------------------------------------------------

#[test]
fn group_leader_defaults_to_user_and_is_inherited_and_settable() {
    run(|p| {
        let gl = call(p, "erlang", "group_leader", &[]);
        assert!(gl.is_pid());
        assert_eq!(call(p, "erlang", "whereis", &[a("user")]), gl);
        let me = p.pid();
        let child = p.spawn(move |q| {
            let g = q.call_bif("erlang", "group_leader", &[]).unwrap();
            let m = q.tuple(&[a("gl"), g]);
            q.send(me, m);
            q.receive_any(None);
            let g = q.call_bif("erlang", "group_leader", &[]).unwrap();
            let m = q.tuple(&[a("gl2"), g]);
            q.send(me, m);
        });
        assert_eq!(next_msg(p), format!("{{gl,{}}}", s(gl)));
        // group_leader(Self, Child) from the parent.
        assert_eq!(s(call(p, "erlang", "group_leader", &[me, child])), "true");
        p.send(child, a("go"));
        assert_eq!(next_msg(p), format!("{{gl2,{}}}", s(me)));
    });
}

#[test]
fn user_server_answers_the_io_protocol() {
    run(|p| {
        let gl = call(p, "erlang", "group_leader", &[]);
        let me = p.pid();
        let req = |p: &mut Proc, r: Eterm| -> String {
            let reff = p.make_ref();
            let tag = s(reff);
            let m = p.tuple(&[a("io_request"), me, reff, r]);
            p.send(gl, m);
            let reply = p
                .receive(
                    |m| m.is_tuple() && m.tuple_elems().len() == 3 && s(m.tuple_elems()[1]) == tag,
                    Some(Duration::from_secs(5)),
                )
                .expect("io_reply");
            assert_eq!(reply.tuple_elems()[0], a("io_reply"));
            s(reply.tuple_elems()[2])
        };
        let empty = bin(p, "");
        let r = p.tuple(&[a("put_chars"), a("unicode"), empty]);
        assert_eq!(req(p, r), "ok");
        let l = p.list(&[a("binary")]);
        let r = p.tuple(&[a("setopts"), l]);
        assert_eq!(req(p, r), "ok");
        assert_eq!(req(p, a("getopts")), "[{binary,true},{encoding,unicode}]");
        let bl = p.tuple(&[a("binary"), Eterm::FALSE]);
        let l = p.list(&[bl]);
        let r = p.tuple(&[a("setopts"), l]);
        assert_eq!(req(p, r), "ok");
        // `{put_chars, Enc, M, F, A}` with an unknown function is an error, not a crash.
        let args = p.list(&[]);
        let r = p.tuple(&[a("put_chars"), a("unicode"), a("no_mod"), a("f"), args]);
        assert_eq!(req(p, r), "{error,put_chars}");
        let r = p.tuple(&[a("bogus")]);
        assert_eq!(req(p, r), "{error,request}");
        let n = Eterm::small(1);
        let pc = p.tuple(&[a("put_chars"), a("latin1"), empty]);
        let gc = p.tuple(&[a("get_geometry"), n]);
        let l = p.list(&[pc, gc]);
        let r = p.tuple(&[a("requests"), l]);
        assert_eq!(req(p, r), "{error,request}");
    });
}

#[test]
fn net_kernel_dflag_unicode_io_is_true() {
    run(|p| {
        let me = p.pid();
        assert_eq!(
            call(p, "net_kernel", "dflag_unicode_io", &[me]),
            Eterm::TRUE
        );
    });
}

// ------------------------------------------------------------------------------------------
// P0-c: lock-free BIF lookup, NIF lookup short-circuit
// ------------------------------------------------------------------------------------------

#[test]
fn bif_lookup_table_resolves_every_bif_and_nothing_else() {
    for (i, b) in bif::BIFS.iter().enumerate() {
        let got = bif::lookup(a(b.module), a(b.name), b.arity as usize).unwrap();
        let e = &bif::BIFS[got];
        // Duplicated MFAs (none today) resolve to the last registration.
        assert_eq!(
            (e.module, e.name, e.arity),
            (b.module, b.name, b.arity),
            "BIF #{i}"
        );
    }
    assert_eq!(bif::lookup(a("erlang"), a("put"), 3), None);
    assert_eq!(bif::lookup(a("no_such_mod"), a("put"), 2), None);
    assert_eq!(bif::lookup(Eterm::small(1), a("put"), 2), None);
    assert_eq!(bif::lookup(a("erlang"), a("put"), 300), None);
}

#[test]
fn bif_and_nif_lookup_are_fast() {
    let (m, f) = (a("erlang"), a("put"));
    assert!(bif::lookup(m, f, 2).is_some());
    let t = Instant::now();
    let mut hits = 0usize;
    for i in 0..1_000_000u32 {
        hits += bif::lookup(m, f, 2 + (i & 1) as usize).is_some() as usize;
        hits += beamrt::nif::lookup(m.atom_id(), f.atom_id(), 2).is_some() as usize;
    }
    let ns = t.elapsed().as_nanos() as f64 / 1e6;
    assert_eq!(hits, 500_000);
    eprintln!("bif::lookup + nif::lookup: {ns:.1} ns per pair");
    // Debug build on a loaded host: generous; release is a few ns.
    assert!(ns < 2_000.0, "{ns} ns per lookup pair");
}

// ------------------------------------------------------------------------------------------
// GC: `collect(p, need)` must leave `need` free words (knucleotide at benchmark size)
// ------------------------------------------------------------------------------------------

#[test]
fn gc_collect_leaves_need_words_free_with_a_large_old_heap() {
    run(|p| {
        // A large list that survives two minor GCs ends up in the old heap.
        let elems: Vec<Eterm> = (0..30_000).map(Eterm::small).collect();
        let big = heap::make_list(p.process(), &elems);
        p.push_root(big);
        p.gc(false);
        p.gc(false);
        assert!(p.process().heap.old.is_some());
        // Then much more young live data than the previous GC's live estimate: the minor
        // pass spills and the first fullsweep (sized from young live data only) spills
        // again, because the old heap is copied too.
        let young: Vec<Eterm> = (0..6_000).map(Eterm::small).collect();
        let l = heap::make_list(p.process(), &young);
        p.push_root(l);
        let need = 2;
        let proc_ = p.process();
        proc_.ctx.saved_pc = 0;
        beamrt::gc::collect(proc_, need, false);
        assert!(
            proc_.heap_free() >= need,
            "GC left {} free words, {need} needed",
            proc_.heap_free()
        );
        assert_eq!(p.root(0).proper_list_len(), Some(30_000));
        assert_eq!(p.root(1).proper_list_len(), Some(6_000));
    });
}

// ------------------------------------------------------------------------------------------
// Registry: an exiting process must not unregister a name it no longer owns
// ------------------------------------------------------------------------------------------

#[test]
fn exit_after_unregister_keeps_the_new_owners_name() {
    run(|p| {
        let name = a("clbg_collector");
        let me = p.pid();
        // A registers the name, unregisters it, tells us, and exits once B holds it.
        let first = p.spawn(move |q| {
            assert!(q.register(name));
            q.call_bif("erlang", "unregister", &[name]).unwrap();
            q.send(me, a("unregistered"));
            q.receive_any(None);
        });
        assert_eq!(next_msg(p), "unregistered");
        assert!(p.register(name));
        let mref = p.monitor(first);
        p.send(first, a("exit"));
        let down = next_msg(p);
        assert!(down.starts_with("{'DOWN',"), "{down}");
        let _ = mref;
        // (CLBG revcomp: its `flush` processes hand `collector` over exactly like this.)
        assert_eq!(call(p, "erlang", "whereis", &[name]), me);
        call(p, "erlang", "unregister", &[name]);
    });
}

#[test]
fn re_global_run_replace_and_split_reject_a_bad_subject() {
    run(|p| {
        let pat = bin(p, "a");
        let g = p.list(&[a("global")]);
        let rep = bin(p, "b");
        let bad_utf8 = p.binary(&[b'a', 0xFF]);
        let u = p.list(&[a("unicode"), a("global")]);
        for subj in [Eterm::small(123), a("abc")] {
            let e = p.call_bif("re", "run", &[subj, pat, g]).unwrap_err();
            assert_eq!(e.reason, Eterm::BADARG);
            let e = p.call_bif("re", "replace", &[subj, pat, rep, g]).unwrap_err();
            assert_eq!(e.reason, Eterm::BADARG);
            let e = p.call_bif("re", "split", &[subj, pat]).unwrap_err();
            assert_eq!(e.reason, Eterm::BADARG);
        }
        let e = p.call_bif("re", "run", &[bad_utf8, pat, u]).unwrap_err();
        assert_eq!(e.reason, Eterm::BADARG);
    });
}
