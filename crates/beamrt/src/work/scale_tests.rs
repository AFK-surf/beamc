// Registration is exhaustive. The first column is either a generator of
// successful calls, or an explicit exemption with a reason below. Setup,
// including the population of hidden state, is never in the measured scope.
use crate::{account, atom::atom, bif, bif_ext, ets, gc, heap, map, process::Process, term::Eterm};
use std::collections::BTreeMap;

fn exempt(class: &str) -> Option<&'static str> {
    Some(match class {
        "fixed" => "constant work on bounded operands or a fixed unsupported result",
        "host" => "mutates the host, driver, distribution or I/O state",
        "spawn" => "creates or contacts another process, or exits the caller",
        "registry" => "requires a loaded program, registry, distribution or VM configuration",
        "trace" => "requires a tracing session",
        "process" => "requires other live processes or outstanding requests",
        "special" => "requires a format-specific, code or error-path fixture",
        _ => return None,
    })
}

fn call(p: &mut Process, entry: &bif::BifEntry, args: &[Eterm]) -> Eterm {
    assert_eq!(entry.arity as usize, args.len());
    loop {
        match bif::call_entry(p, entry, args) {
            Err(e) if e.is_trap() => continue,
            result => return result.unwrap_or_else(|e| panic!("{}:{}/{}: {e:?}", entry.module, entry.name, entry.arity)),
        }
    }
}

fn sample(entry: &bif::BifEntry, class: &str, n: usize) -> i64 {
    let cell = super::test_cell_with_heap(4 * n + 1024);
    let p = unsafe { cell.proc_mut() };
    let (m, f, a) = (entry.module, entry.name, entry.arity);
    let (nil, one, len, other) = (Eterm::NIL, Eterm::small(1), Eterm::small(n as i64), Eterm::OK);
    let list = |p: &mut Process| heap::make_list(p, &vec![one; n]);
    let mut tables = Vec::new();
    let mut owner = p.pid();
    let mut peers = Vec::new();
    let mut names = Vec::new();
    let mut persistent = Vec::new();
    let args = match class {
        "peers" => {
            for i in 0..n {
                let peer = crate::scheduler::TestProcGuard::register(500_000 + i as u64);
                if f == "registered" {
                    let name = atom(&format!("scale_{i}"));
                    assert!(crate::scheduler::register_name(name, peer.pid()));
                    names.push(name);
                }
                peers.push(peer);
            }
            vec![]
        }
        "tables" => {
            for _ in 0..n {
                tables.push(bif_ext::ets_new(p, &[atom("measure"), nil]).unwrap());
            }
            vec![]
        }
        "heir" => {
            let data = list(p);
            let heir = heap::make_tuple(p, &[atom("heir"), p.pid(), data]);
            vec![atom("measure"), heap::make_list(p, &[heir])]
        }
        "send" => {
            // Register a peer without scheduling it. The isolated child
            // owns this registry and will exit after both samples.
            let (peer, _) = crate::scheduler::make_process(
                crate::process::Entry::Rust(None), &Default::default(), None,
            );
            vec![peer.pid(), list(p), nil]
        }
        "timer" => vec![Eterm::small(86_400_000), p.pid(), list(p), nil],
        "iterator" => {
            let mut tail = atom("none");
            for _ in 0..n {
                tail = heap::make_tuple(p, &[one, one, tail]);
            }
            vec![tail]
        }
        "decimal" => {
            let mut text = vec![b'0'; n];
            text[..2].copy_from_slice(b"1.");
            vec![if f == "binary_to_float" {
                heap::make_binary(p, &text)
            } else {
                heap::make_bytelist(p, &text)
            }]
        }
        "pattern" => {
            // Distinct sources keep compile/1 and /2 out of the pattern cache.
            let src = heap::make_binary(p, &vec![b'a' + a; n]);
            if f == "import" {
                let opts = heap::make_list(p, &[atom("export")]);
                let result = crate::re::compile(p, &[src, opts]).unwrap();
                vec![result.tuple_elems()[1]]
            } else {
                vec![src, nil]
            }
        }
        "compare" => vec![list(p), list(p)],
        "cells" if f == "atomics_new" => vec![len, one],
        "cells" => vec![len, nil],
        "etf" => {
            let mut bytes = vec![131, 109];
            bytes.extend_from_slice(&(n as u32).to_be_bytes());
            bytes.resize(n + 6, 65);
            vec![heap::make_binary(p, &bytes), nil]
        }
        "heap" => {
            let root = list(p);
            p.roots.push(root);
            if m == "erlang" { vec![p.pid(), nil] } else { vec![atom("major")] }
        }
        "mailbox" => {
            for _ in 0..n {
                p.enqueue_msg(heap::OwnedTerm::immediate(one), false);
            }
            if a == 1 {
                for i in 0..n {
                    p.dict.put(Eterm::small(i as i64), one);
                }
                vec![p.pid()]
            } else {
                vec![p.pid(), atom("messages")]
            }
        }
        "dict" => {
            for i in 0..n {
                let key = Eterm::small(i as i64);
                if m == "persistent_term" {
                    ets::pterm::put(key.0, one.0);
                    persistent.push(key);
                } else {
                    p.dict.put(key, one);
                }
            }
            vec![other; a as usize]
        }
        "tuple" => {
            let tuple = heap::make_tuple(p, &vec![one; n]);
            match f {
                "make_tuple" => vec![len, one, nil],
                "tuple_to_list" => vec![tuple],
                "append_element" => vec![tuple, one],
                _ => vec![one, tuple, other],
            }
        }
        "list" => {
            let xs = list(p);
            match f {
                "copy_shared" => vec![xs, Eterm::TRUE],
                "term_to_string" => vec![xs, Eterm::UNDEFINED],
                "member" => vec![other, xs],
                "keyfind" | "keymember" | "keysearch" => vec![other, one, xs],
                "++" | "append" => vec![xs, one],
                "--" | "subtract" => vec![xs, heap::make_list(p, &[one])],
                "phash" | "phash2" => vec![xs, Eterm::small(1000)],
                _ => vec![xs, nil],
            }
        }
        "key" => {
            let key = list(p);
            if m == "persistent_term" {
                if !matches!(f, "put" | "put_new") {
                    ets::pterm::put(key.0, one.0);
                }
                persistent.push(key);
                vec![key, one]
            } else if m == "maps" || f.contains("map") {
                let mut entries: Vec<_> = (0..50).map(|i| (Eterm::small(i), one)).collect();
                entries.push((list(p), one));
                let map = map::from_pairs(p, &entries);
                if matches!(f, "put" | "update") { vec![key, one, map] } else { vec![key, map, other] }
            } else {
                for i in 0..50 {
                    p.dict.put(Eterm::small(i), one);
                }
                let old = list(p);
                p.dict.put(old, one);
                vec![key, one]
            }
        }
        "map" => {
            let pairs: Vec<_> = (0..n).map(|i| (Eterm::small(i as i64), one)).collect();
            match f {
                "from_list" => {
                    let tuples: Vec<_> = pairs.iter().map(|&(k, v)| heap::make_tuple(p, &[k, v])).collect();
                    vec![heap::make_list(p, &tuples)]
                }
                "from_keys" => vec![heap::make_list(p, &pairs.iter().map(|v| v.0).collect::<Vec<_>>()), other],
                "merge" => vec![map::from_pairs(p, &pairs[..n/2]), map::from_pairs(p, &pairs[n/2..])],
                _ => vec![map::from_pairs(p, &pairs)],
            }
        }
        "number" => {
            let value = crate::bignum::Int { neg: false, mag: vec![13; n] }.to_term(p);
            let ten = Eterm::small(10);
            // The internal parsers only consume an unbounded prefix of zeroes.
            let digit = if m == "erts_internal" { 48 } else { 49 };
            match f {
                "convert_time_unit" => vec![value, atom("second"), atom("microsecond")],
                "is_integer" => {
                    let other = crate::bignum::Int { neg: false, mag: vec![13; n] }.to_term(p);
                    vec![value, other, other]
                }
                "list_to_integer" => vec![heap::make_list(p, &vec![Eterm::small(i64::from(digit)); n]), ten],
                "binary_to_integer" => vec![heap::make_binary(p, &vec![digit; n]), ten],
                _ => vec![value, ten],
            }
        }
        "bytes" => {
            let size = n * 16;
            let bin = heap::make_binary(p, &vec![65; size]);
            let pattern = heap::make_binary(p, b"X");
            let end = Eterm::small(size as i64);
            let sha = atom("sha256");
            match (m, f) {
                (_, "internal_run") => vec![bin, pattern, nil, Eterm::TRUE],
                (_, "unaligned_bitstring") => vec![bin, one],
                (_, "decode_packet") => vec![atom("line"), bin, nil],
                (_, "copy") => vec![bin, Eterm::small(2)],
                (_, "decode_unsigned") => vec![bin, atom("big")],
                (_, "encode_unsigned") => vec![bif_ext::binary_decode_unsigned(p, &[bin]).unwrap(), atom("big")],
                (_, "bin_to_list") if a == 2 => vec![bin, heap::make_tuple(p, &[Eterm::small(0), end])],
                (_, "bin_to_list") => vec![bin, Eterm::small(0), end],
                (_, "binary_to_list") => vec![bin, one, end],
                (_, "longest_common_prefix" | "longest_common_suffix") => vec![heap::make_list(p, &[bin, bin])],
                (_, "replace") => vec![bin, pattern, pattern, nil],
                (_, "split" | "match" | "matches" | "run") => vec![bin, pattern, nil],
                (_, "crc32" | "adler32") if a == 2 => vec![one, bin],
                (_, "md5_update") => vec![crate::bif_apps::md5_init(p, &[]).unwrap(), bin],
                ("crypto", "strong_rand_bytes") => vec![end],
                ("crypto", "hash") => vec![sha, bin],
                ("crypto", "mac") => vec![atom("hmac"), sha, pattern, bin],
                ("crypto", "hash_update") => vec![crate::bif_crypto::hash_init(p, &[sha]).unwrap(), bin],
                ("crypto", _) => vec![bin, heap::make_binary(p, &vec![65; size])],
                ("unicode", _) => vec![bin, atom("utf8"), atom("latin1")],
                _ => vec![bin],
            }
        }
        "spec" => {
            let pattern = heap::make_tuple(p, &[atom("_")]);
            let body = heap::make_list(p, &[atom("$_")]);
            let clause = heap::make_tuple(p, &[pattern, nil, body]);
            let row = heap::make_tuple(p, &[one]);
            if f == "match_spec_run_r" {
                let spec = heap::make_list(p, &[clause]);
                let compiled = bif_ext::ets_match_spec_compile(p, &[spec]).unwrap();
                vec![heap::make_list(p, &vec![row; n]), compiled, nil]
            } else {
                let spec = heap::make_list(p, &vec![clause; n]);
                if m == "ets" { vec![spec] } else { vec![row, spec, atom("table")] }
            }
        }
        "ets" => {
            let tid = bif_ext::ets_new(p, &[atom("measure"), nil]).unwrap();
            let tab = ets::whereis_ref(tid.0).unwrap();
            tables.push(tid);
            if f == "give_away" {
                let peer = crate::scheduler::TestProcGuard::register(500_000);
                owner = peer.pid();
                peers.push(peer);
                vec![tid, owner, list(p)]
            } else if f == "setopts" {
                let data = list(p);
                vec![tid, heap::make_tuple(p, &[atom("heir"), p.pid(), data])]
            } else if matches!(f, "delete_object" | "update_counter" | "update_element") {
                let key = list(p);
                let row = heap::make_tuple(p, &[key, one]);
                tab.insert(p.pid().0, &[row.0]).unwrap();
                let key = list(p);
                match f {
                    "delete_object" => vec![tid, heap::make_tuple(p, &[key, one])],
                    "update_counter" => vec![tid, key, one, row],
                    _ => vec![tid, key, heap::make_tuple(p, &[Eterm::small(2), other]), row],
                }
            } else if matches!(f, "lookup" | "lookup_element" | "take" | "first" | "last" | "next" | "prev"
                | "next_lookup" | "prev_lookup" | "first_lookup" | "last_lookup" | "member")
                || m == "erts_internal" || f == "delete" && a == 2
            {
                let key = list(p);
                let row = heap::make_tuple(p, &[key, key]);
                tab.insert(p.pid().0, &[row.0]).unwrap();
                vec![tid, list(p), Eterm::small(2), nil]
            } else {
                let count = if a == 1 && f != "delete" { 2 * n } else { n };
                let rows: Vec<_> = (0..count).map(|i| heap::make_tuple(p, &[Eterm::small(i as i64)])).collect();
                if matches!(f, "insert" | "insert_new") {
                    vec![tid, heap::make_list(p, &rows)]
                } else {
                    tab.insert(p.pid().0, &rows.iter().map(|r| r.0).collect::<Vec<_>>()).unwrap();
                    // A literal key would be a single indexed lookup.
                    let pattern = heap::make_tuple(p, &[atom("_")]);
                    let result = if f == "select_replace" { atom("$_") } else { Eterm::TRUE };
                    let body = heap::make_list(p, &[result]);
                    let clause = heap::make_tuple(p, &[pattern, nil, body]);
                    let spec = heap::make_list(p, &[clause]);
                    match f {
                        "select" | "select_reverse" | "match" | "match_object" if a == 1 => {
                            let first = match f {
                                "select" => bif_ext::ets_select3(p, &[tid, spec, len]),
                                "select_reverse" => bif_ext::ets_select_reverse3(p, &[tid, spec, len]),
                                "match" => bif_ext::ets_match3(p, &[tid, pattern, len]),
                                _ => bif_ext::ets_match_object3(p, &[tid, pattern, len]),
                            };
                            let mut first = first;
                            while first.as_ref().is_err_and(|e| e.is_trap()) {
                                first = bif_ext::ets_select_cont(p, &[nil]);
                            }
                            vec![first.unwrap().tuple_elems()[1]]
                        }
                        "slot" => vec![tid, Eterm::small(0)],
                        "info" => vec![tid, atom("memory")],
                        "match" | "match_object" => vec![tid, pattern, len],
                        "internal_delete_all" => vec![tid, Eterm::UNDEFINED],
                        _ => vec![tid, spec, len],
                    }
                }
            }
        }
        _ => panic!("unknown class {class}"),
    };
    if class == "heap" {
        assert!(!p.gc_wanted());
    }
    let before = 1 << 30;
    p.ctx.reds_left.set(before);
    let result = account::preempt_at_limit(p.ctx_ptr(), || {
        let value = call(p, entry, &args[..a as usize]);
        if class == "heap" {
            // The BIF only requests GC. Complete it as at the next mapped
            // safepoint, and only if the entry actually requested one.
            assert!(p.gc_wanted());
            gc::collect(p, 0, true);
        }
        value
    });
    if class == "timer" {
        crate::scheduler::cancel_timer(result.word(0));
    }
    let used = before - p.ctx.reds_left.get();
    if class == "heir" {
        tables.push(result);
    }
    for name in names {
        assert!(crate::scheduler::unregister_name(name));
    }
    for tid in tables {
        if let Some(t) = ets::whereis_ref(tid.0) {
            ets::delete_table(&t, owner.0).unwrap();
        }
    }
    for key in persistent {
        ets::pterm::erase(key.0);
    }
    used
}

#[test]
fn reductions_scale_with_registered_work() {
    // Isolate the process registry and persistent_term from other tests.
    if std::env::var_os("BEAMRT_SCALE_CHILD").is_none() {
        let thread = std::thread::current();
        let status = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", thread.name().unwrap(), "--nocapture"])
            .env("BEAMRT_SCALE_CHILD", "1").status().unwrap();
        assert!(status.success());
        return;
    }
    let mut declared = BTreeMap::new();
    for line in include_str!("classes.txt").lines() {
        let mut words = line.split_whitespace();
        let class = words.next().unwrap();
        let module = words.next().unwrap();
        for name in words {
            let key = format!("{module}:{name}");
            assert!(declared.insert(key.clone(), class).is_none(), "duplicate {key}");
        }
    }
    let mut failures = Vec::new();
    for entry in bif::every_entry() {
        let key = format!("{}:{}/{}", entry.module, entry.name, entry.arity);
        let Some(class) = declared.remove(&key) else {
            failures.push(format!("{key} missing"));
            continue;
        };
        if exempt(class).is_some() {
            continue;
        }
        let n = match (entry.module, class) {
            ("crypto", "bytes") if entry.name == "strong_rand_bytes" => 4096,
            ("binary", "bytes") if entry.name == "split" => 4096,
            ("erts_internal", "number") => 4096,
            (_, "decimal") => 1024,
            (_, "etf") => 16384,
            (_, "bytes") => 1024,
            ("persistent_term", "dict") | (_, "tables" | "peers") => 64,
            _ => 256,
        };
        let Ok((small, large)) = std::panic::catch_unwind(|| {
            (sample(entry, class, n), sample(entry, class, n * 16))
        }) else {
            failures.push(format!("{key} {class} failed to run"));
            continue;
        };
        // Allow fixed call overhead and an incomplete final batch. A
        // constant charge, even a large one, cannot satisfy this check.
        if small <= 1 || large < 8 * small {
            failures.push(format!("{key} {class}: {small} -> {large}"));
        }
    }
    assert!(declared.is_empty(), "unregistered: {declared:?}");
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
