//! Every builtin, called from a scope with arguments chosen to break it.
//!
//! What must hold whatever a builtin is called with: the instance goes on (a panic ends it), the
//! scope gives everything back, no answer holds a pid nobody gave the scope, no process outside is
//! harmed, and a call stops when its scope does.

use super::promises::{self, Promise};
use super::runner::tests::{body, owner, started, MB};
use super::ScopeRef;
use crate::bif::{self, BifEntry, BifResult};
use crate::heap::{self, TermAlloc};
use crate::process::Proc;
use crate::term::{self, Eterm};
use beamc_core::abi_names::direct_bif;
use beamc_core::opt::facts::bifs::{Ret, Row};
use std::collections::HashMap;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

/// More calls of each builtin than what a test run has time for: `HOSTILE_CALLS=100000`.
fn calls() -> usize {
    std::env::var("HOSTILE_CALLS").ok().and_then(|n| n.parse().ok()).unwrap_or(100)
}

pub(super) fn atom(name: &str) -> Eterm {
    Eterm::from_atom(crate::atom::try_intern(name).expect("room for an atom"))
}

/// Terms of every kind and of every awkward size, on the roots of `h`.
fn arguments(h: &mut Proc, parent: Eterm) {
    let me = h.pid();
    for n in [0, 1, -1, 2, 8, 255, 256, 1 << 20, 1 << 32, -(1 << 40), crate::term::MAX_SMALL, crate::term::MIN_SMALL] {
        h.push_root(Eterm::small(n));
    }
    for limbs in [1, 2, 300, crate::bignum::BIG_ARITY_MAX] {
        let number = heap::make_bignum(h.process(), limbs == 2, &vec![u64::MAX; limbs]);
        h.push_root(number);
    }
    for f in [0.0, -0.0, 1.5, f64::MAX, f64::MIN_POSITIVE] {
        let f = h.float(f);
        h.push_root(f);
    }
    let names = [
        "true", "false", "undefined", "infinity", "latin1", "unicode", "utf8", "all", "error", "process", "lists", "erlang", "reverse",
        "binary", "links", "monitored_by", "dictionary", "messages", "current_stacktrace", "trap_exit", "priority", "$1", "$_",
        "logger", "an atom of the scope's own",
    ];
    for name in names {
        h.push_root(atom(name));
    }
    h.push_root(Eterm::NIL);
    h.push_root(me);
    h.push_root(parent);
    let reference = h.make_ref();
    h.push_root(reference);
    let alias = h.alias(false);
    h.push_root(alias);

    let one = Eterm::small(1);
    let improper = h.cons(one, Eterm::small(2));
    h.push_root(improper);
    let text: Vec<_> = "(a+)+b|[^\\w]*\u{e9}\u{4e2d}~p".chars().map(|c| Eterm::small(c as i64)).collect();
    let text = h.list(&text);
    h.push_root(text);
    let digits = h.list(&[Eterm::small('4' as i64), Eterm::small('2' as i64)]);
    h.push_root(digits);
    let long: Vec<_> = (0..100_000).map(|i| Eterm::small(i % 300)).collect();
    let long = h.list(&long);
    h.push_root(long);
    let bytes: Vec<_> = (0..50_000).map(|i| Eterm::small(i % 128)).collect();
    let bytes = h.list(&bytes);
    h.push_root(bytes);
    // A few words each, 2^60 when unfolded: as a list, as chardata, as a tuple.
    let mut folded = [h.list(&[one]), h.binary(b"ab"), one];
    for _ in 0..60 {
        folded[0] = h.list(&[folded[0], folded[0]]);
        folded[1] = h.list(&[folded[1], folded[1]]);
        folded[2] = h.tuple(&[folded[2], folded[2]]);
    }
    for term in folded {
        h.push_root(term);
    }

    for binary in [&b""[..], b"a", b"42", b"(a*)*c", b"\xff\xfe\x80", &[7; 200], &vec![b'x'; 1 << 20]] {
        let binary = h.binary(binary);
        h.push_root(binary);
        // The same but for its first bits.
        let bits = 8 * crate::binary::byte_size(binary);
        let part = heap::make_sub_binary(h.process(), binary, 3.min(bits), bits - 3.min(bits));
        h.push_root(part);
        let part = heap::make_sub_binary(h.process(), binary, 3.min(bits), (bits - 3.min(bits)) & !7);
        h.push_root(part);
    }
    // External terms: one that says it is far larger than it is, a pid, compressed rubbish.
    for etf in [&[131, 108, 255, 255, 255, 255, 97, 1][..], &[131, 109, 127, 255, 255, 255], &[131, 88, 119, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], &[131, 80, 255, 255, 255, 255, 1, 2, 3], &[131, 104, 2, 97, 1, 97, 2]] {
        let etf = h.binary(etf);
        h.push_root(etf);
    }

    for n in [0, 1, 2, 3, 40, 5000] {
        let pairs: Vec<_> = (0..n).map(|i| (Eterm::small(i), Eterm::small(-i))).collect();
        let map = crate::map::from_pairs(h.process(), &pairs);
        h.push_root(map);
        let elems: Vec<_> = pairs.iter().map(|pair| pair.0).collect();
        let tuple = h.tuple(&elems);
        h.push_root(tuple);
        let pairs: Vec<_> = pairs.iter().map(|&(k, v)| h.tuple(&[k, v])).collect();
        let list = h.list(&pairs);
        h.push_root(list);
        // Iterators of that map, as `maps` makes them.
        let path = h.cons(Eterm::small(0), map);
        h.push_root(path);
    }
    let mut iterator = atom("none");
    for i in 0..2 {
        h.push_root(iterator);
        iterator = h.tuple(&[Eterm::small(i), Eterm::small(-i), iterator]);
    }
    h.push_root(iterator);
    let mfa = [atom("erlang"), atom("node"), Eterm::small(0)];
    let fun = heap::make_export(h.process(), mfa[0], mfa[1], 0);
    h.push_root(fun);
    let mfa = h.tuple(&mfa);
    h.push_root(mfa);
    // A match specification, options, a table's name and the table.
    let pattern = h.tuple(&["$1", "$2"].map(atom));
    let clause = h.list(&[atom("$_")]);
    let spec = h.tuple(&[pattern, Eterm::NIL, clause]);
    let spec = h.list(&[spec]);
    h.push_root(spec);
    let options = h.list(&[atom("global"), atom("unicode"), atom("monitor"), atom("public"), atom("named_table")]);
    h.push_root(options);
    let options = h.list(&[atom("ordered_set"), atom("public")]);
    for options in [Eterm::NIL, options] {
        let table = crate::bif_ext::ets_new(h.process(), &[atom("table"), options]).unwrap_or_else(|_| panic!("no table"));
        h.push_root(table);
        for i in 0..500 {
            let entry = h.tuple(&[Eterm::small(i), Eterm::small(-i)]);
            let _ = crate::bif_ext::ets_insert(h.process(), &[table, entry]);
        }
    }
    let counters = named(h, "atomics:new/2", &[Eterm::small(8), Eterm::NIL]);
    h.push_root(counters.unwrap_or(Eterm::NIL));
    let source = h.binary(b"(a|b)*c");
    let regex = named(h, "re:compile/1", &[source]);
    h.push_root(regex.unwrap_or(Eterm::NIL));
}

/// Arguments that `name` returns for, which chance does not come to; on the roots of `h`.
fn right(h: &mut Proc, name: &str) -> Vec<Eterm> {
    let small = Eterm::small;
    match name {
        "erlang:and/2" | "erlang:or/2" | "erlang:xor/2" => vec![atom("true"), atom("false")],
        "erlang:binary_to_integer/2" => vec![h.binary(b"42"), small(10)],
        "erlang:integer_to_list/2" | "erlang:integer_to_binary/2" => vec![small(42), small(10)],
        "erlang:list_to_integer/2" => vec![h.list(&[small(52), small(50)]), small(10)],
        "erlang:binary_to_list/3" => vec![h.binary(b"42"), small(1), small(2)],
        "erlang:map_get/2" | "maps:get/2" => vec![small(1), crate::map::from_pairs(h.process(), &[(small(1), small(2))])],
        "maps:update/3" => vec![small(1), small(3), crate::map::from_pairs(h.process(), &[(small(1), small(2))])],
        "erlang:monitor/2" => vec![atom("process"), h.pid()],
        "erlang:monitor/3" => vec![atom("process"), h.pid(), { let alias = h.tuple(&[atom("alias"), atom("demonitor")]); h.list(&[alias]) }],
        "erlang:convert_time_unit/3" => vec![small(1), atom("second"), small(1000)],
        "erlang:binary_part/3" => vec![h.binary(b"42"), small(0), small(1)],
        "erlang:term_to_binary/2" => {
            let minor = h.tuple(&[atom("minor_version"), small(1)]);
            vec![h.list(&[small(1)]), h.list(&[atom("deterministic"), minor])]
        }
        "erlang:term_to_iovec/2" | "erlang:external_size/2" => vec![h.list(&[small(1)]), h.list(&[atom("deterministic")])],
        "erlang:binary_to_term/1" | "erlang:binary_to_term/2" => {
            let mut args = vec![h.binary(&[131, 104, 2, 97, 1, 97, 2]), h.list(&[atom("safe"), atom("used")])];
            args.truncate(if name.ends_with('1') { 1 } else { 2 });
            args
        }
        "binary:match/3" | "binary:matches/3" | "binary:split/3" | "binary:replace/4" => {
            let span = h.tuple(&[small(0), small(4)]);
            let scope = h.tuple(&[atom("scope"), span]);
            let patterns = [h.binary(b"ab"), h.binary(b"c")];
            let mut args = vec![h.binary(b"abcabc"), h.list(&patterns)];
            let places = h.list(&[small(1), small(0)]);
            let options = [scope, atom("global"), h.tuple(&[atom("insert_replaced"), places])];
            if name.contains("replace") {
                args.push(h.binary(b"[]"));
            }
            args.push(h.list(&options[..if name.contains("replace") { 3 } else if name.contains("split") { 2 } else { 1 }]));
            args
        }
        "binary:compile_pattern/1" => {
            let patterns = [h.binary(b"ab"), h.binary(b"c")];
            vec![h.list(&patterns)]
        }
        "ets:update_element/3" | "ets:update_element/4" | "ets:update_counter/3" | "ets:update_counter/4" => {
            let table = named(h, "ets:new/2", &[atom("table"), Eterm::NIL]).expect("a table");
            let row = h.tuple(&[small(1), small(2), small(3)]);
            assert!(call(h, builtin("ets:insert/2"), &[table, row]).is_ok());
            let changes = [h.tuple(&[small(2), small(5)]), h.tuple(&[small(3), small(1)])];
            let mut args = vec![table, small(1), h.list(&changes), row];
            args.truncate(if name.ends_with('3') { 3 } else { 4 });
            args
        }
        "ets:setopts/2" => {
            let table = named(h, "ets:new/2", &[atom("table"), Eterm::NIL]).expect("a table");
            let option = h.tuple(&[atom("protection"), atom("public")]);
            vec![table, h.list(&[option])]
        }
        "erlang:process_info/2" => vec![h.pid(), h.list(&[atom("links"), atom("memory")])],
        "erlang:demonitor/2" => vec![h.make_ref(), h.list(&[atom("flush"), atom("info")])],
        "erlang:cancel_timer/2" => {
            let option = h.tuple(&[atom("info"), atom("true")]);
            vec![h.make_ref(), h.list(&[option])]
        }
        "erlang:garbage_collect/2" => {
            let option = h.tuple(&[atom("type"), atom("minor")]);
            vec![h.pid(), h.list(&[option])]
        }
        "erlang:apply/3" => vec![atom("erlang"), atom("max"), h.list(&[small(1), small(2)])],
        "erlang:apply/2" => vec![heap::make_export(h.process(), atom("erlang"), atom("abs"), 1), h.list(&[small(1)])],
        "re:compile/2" => vec![h.binary(b"(a|b)*c"), h.list(&[atom("caseless"), atom("multiline")])],
        "re:run/3" | "re:run/2" | "re:split/3" | "re:replace/4" => {
            let groups = h.list(&[small(0), small(1)]);
            let capture = h.tuple(&[atom("capture"), groups, atom("binary")]);
            let options = if name.contains("run") { h.list(&[atom("caseless"), atom("global"), capture]) } else { h.list(&[atom("caseless"), atom("global")]) };
            let mut args = vec![h.binary(b"abcabc"), h.binary(b"(a|b)c")];
            if name.contains("replace") {
                args.push(h.binary(b"[&]"));
            }
            if !name.ends_with("run/2") {
                args.push(options);
            }
            args
        }
        "erlang:spawn_opt/4" => vec![atom("erlang"), atom("node"), Eterm::NIL, Eterm::NIL],
        "erlang:spawn_request/2" => vec![heap::make_export(h.process(), atom("erlang"), atom("node"), 0), Eterm::NIL],
        "erlang:spawn_request/3" => vec![atom("erlang"), atom("node"), Eterm::NIL],
        "erlang:spawn_request/4" => vec![atom("erlang"), atom("node"), Eterm::NIL, Eterm::NIL],
        "erlang:spawn_request/5" => vec![atom("nonode@nohost"), atom("erlang"), atom("node"), Eterm::NIL, Eterm::NIL],
        "atomics:new/2" => {
            let signed = h.tuple(&[atom("signed"), atom("false")]);
            vec![small(8), h.list(&[signed])]
        }
        "counters:new/2" => vec![small(8), h.list(&[atom("atomics")])],
        "persistent_term:put/2" | "persistent_term:put_new/2" => vec![small(8), Eterm::NIL],
        "erts_internal:atomics_new/2" => vec![small(8), small(0)],
        "erts_internal:counters_new/1" => vec![small(8)],
        "ets:new/2" => {
            let place = h.tuple(&[atom("keypos"), small(1)]);
            vec![atom("table"), h.list(&[atom("set"), place])]
        }
        "crypto:hash/2" => vec![atom("sha256"), h.binary(b"42")],
        "crypto:hash_init/1" => vec![atom("sha256")],
        "crypto:hash_update/2" | "crypto:hash_final/1" => {
            let state = named(h, "crypto:hash_init/1", &[atom("sha256")]).expect("a state");
            if name.contains("final") { vec![state] } else { vec![state, h.binary(b"42")] }
        }
        "crypto:mac/4" => vec![atom("hmac"), atom("sha256"), h.binary(b"key"), h.binary(b"42")],
        "crypto:generate_key/2" => vec![atom("mldsa87"), Eterm::NIL],
        "crypto:sign/4" => {
            let seed = h.binary(&[7; 32]);
            vec![atom("mldsa87"), atom("none"), h.binary(b"42"), h.tuple(&[atom("seed"), seed])]
        }
        "crypto:verify/5" => vec![atom("mldsa87"), atom("none"), h.binary(b"42"), h.binary(&[0; 4627]), h.binary(&[0; 2592])],
        "ets:match_spec_compile/1" => {
            let body = h.list(&[small(1)]);
            let clause = h.tuple(&[small(1), Eterm::NIL, body]);
            vec![h.list(&[clause; 20])]
        }
        "ets:select/3" | "ets:select_reverse/3" | "ets:match/3" | "ets:match_object/3" => {
            let table = named(h, "ets:new/2", &[atom("table"), Eterm::NIL]).expect("a table");
            let insert = builtin("ets:insert/2");
            for i in 0..1000 {
                let row = h.tuple(&[small(i)]);
                assert!(call(h, insert, &[table, row]).is_ok());
            }
            let row = h.tuple(&["$1"].map(atom));
            let body = h.list(&["$1"].map(atom));
            let clause = h.tuple(&[row, Eterm::NIL, body]);
            vec![table, if name.contains("select") { h.list(&[clause]) } else { row }, small(1)]
        }
        "atomics:add/3" | "atomics:add_get/3" | "atomics:exchange/3" | "atomics:put/3" | "atomics:sub/3" | "atomics:sub_get/3" | "atomics:compare_exchange/4" => {
            let array = named(h, "atomics:new/2", &[small(8), Eterm::NIL]).expect("an array");
            let mut args = vec![array, small(1), small(0), small(1)];
            args.truncate(if name.ends_with('3') { 3 } else { 4 });
            args
        }
        "counters:add/3" | "counters:put/3" | "counters:sub/3" | "counters:get/2" | "counters:info/1" => {
            let array = named(h, "counters:new/2", &[small(8), Eterm::NIL]).expect("an array");
            vec![array, small(1), small(0)][..usize::from(name.as_bytes()[name.len() - 1] - b'0')].to_vec()
        }
        "binary:at/2" => vec![h.binary(b"42"), small(0)],
        "binary:bin_to_list/2" | "binary:part/2" => vec![h.binary(b"42"), h.tuple(&[small(0), small(2)])],
        "binary:bin_to_list/3" | "binary:part/3" => vec![h.binary(b"42"), small(0), small(2)],
        "binary:decode_unsigned/2" => vec![h.binary(b"42"), atom("little")],
        "binary:encode_unsigned/2" => vec![small(1 << 40), atom("little")],
        "binary:longest_common_prefix/1" | "binary:longest_common_suffix/1" => {
            let binaries = [h.binary(b"abcab"), h.binary(b"abab")];
            vec![h.list(&binaries)]
        }
        "erlang:adler32/2" | "erlang:crc32/2" => {
            let parts = [h.binary(b"42"), small(42)];
            vec![small(1), h.list(&parts)]
        }
        "erlang:adler32_combine/3" | "erlang:crc32_combine/3" => vec![small(1), small(2), small(3)],
        "erlang:md5_update/2" | "erlang:md5_final/1" => {
            let state = named(h, "erlang:md5_init/0", &[]).expect("a state");
            if name.contains("final") { vec![state] } else { vec![state, h.binary(b"42")] }
        }
        "erlang:binary_to_existing_atom/2" => vec![h.binary(b"lists"), atom("utf8")],
        "erlang:binary_to_float/1" => vec![h.binary(b"1.5")],
        "erlang:list_to_float/1" => vec![h.list(&b"1.5".map(|c| small(i64::from(c))))],
        "erlang:float_to_binary/2" | "erlang:float_to_list/2" => {
            let decimals = h.tuple(&[atom("decimals"), small(3)]);
            vec![heap::make_float(h.process(), 1.5), h.list(&[decimals, atom("compact")])]
        }
        "erlang:fun_info/2" => vec![heap::make_export(h.process(), atom("erlang"), atom("abs"), 1), atom("arity")],
        "erlang:make_tuple/2" => vec![small(3), small(1)],
        "erlang:make_tuple/3" => {
            let changes = [1, 2].map(|i| h.tuple(&[small(i), small(5)]));
            vec![small(3), small(1), h.list(&changes)]
        }
        "erlang:insert_element/3" => vec![small(1), h.tuple(&[small(1), small(2)]), small(3)],
        "erlang:delete_element/2" => vec![small(1), h.tuple(&[small(1), small(2)])],
        "erlang:subtract/2" => vec![h.list(&[1, 2, 3].map(small)), h.list(&[2, 1].map(small))],
        "erlang:group_leader/2" => vec![h.pid(), h.pid()],
        "erlang:link/2" => vec![h.pid(), Eterm::NIL],
        "erlang:process_flag/2" => vec![atom("priority"), atom("normal")],
        "erlang:decode_packet/3" => {
            let limit = h.tuple(&[atom("packet_size"), small(0)]);
            vec![atom("http"), h.binary(b"GET /a HTTP/1.1\r\n\r\n"), h.list(&[limit])]
        }
        "erlang:localtime_to_universaltime/1" | "erlang:localtime_to_universaltime/2" | "erlang:universaltime_to_localtime/1" | "erlang:universaltime_to_posixtime/1" => {
            let parts = [h.tuple(&[2020, 2, 3].map(small)), h.tuple(&[4, 5, 6].map(small))];
            let mut args = vec![h.tuple(&parts), atom("undefined")];
            args.truncate(if name.ends_with('1') { 1 } else { 2 });
            args
        }
        "erlang:send_after/3" | "erlang:start_timer/3" | "erlang:send_after/4" | "erlang:start_timer/4" => {
            let option = h.tuple(&[atom("abs"), atom("false")]);
            let mut args = vec![small(1 << 32), h.pid(), h.list(&[1, 2].map(small)), h.list(&[option])];
            args.truncate(if name.ends_with('3') { 3 } else { 4 });
            args
        }
        "erlang:spawn_opt/2" => vec![heap::make_export(h.process(), atom("erlang"), atom("node"), 0), h.list(&[atom("link")])],
        "erlang:spawn_opt/3" => vec![atom("nonode@nohost"), heap::make_export(h.process(), atom("erlang"), atom("node"), 0), h.list(&[atom("link")])],
        "erlang:spawn_opt/5" => vec![atom("nonode@nohost"), atom("erlang"), atom("abs"), h.list(&[small(1)]), h.list(&[atom("link")])],
        "ets:lookup_element/3" | "ets:lookup_element/4" | "ets:slot/2" | "ets:safe_fixtable/2" => {
            let table = named(h, "ets:new/2", &[atom("table"), Eterm::NIL]).expect("a table");
            let row = h.tuple(&[small(1), small(2)]);
            assert!(call(h, builtin("ets:insert/2"), &[table, row]).is_ok());
            match name {
                "ets:slot/2" => vec![table, small(0)],
                "ets:safe_fixtable/2" => vec![table, atom("true")],
                "ets:lookup_element/3" => vec![table, small(1), small(2)],
                _ => vec![table, small(1), small(2), small(3)],
            }
        }
        "ets:match_spec_run_r/3" => {
            let clauses = right(h, "ets:match_spec_compile/1");
            let compiled = named(h, "ets:match_spec_compile/1", &clauses).expect("a match specification");
            vec![h.list(&[1, 2, 1].map(small)), compiled, h.list(&[small(3)])]
        }
        "ets:select/1" | "ets:select_reverse/1" | "ets:match/1" | "ets:match_object/1" => {
            let name = name.replace("/1", "/3");
            let args = right(h, &name);
            let answer = named(h, &name, &args).expect("some of a table");
            vec![answer.tuple_elems()[1]]
        }
        "lists:keysearch/3" => {
            let rows = [1, 2].map(|i| h.tuple(&[small(i), small(5)]));
            vec![small(2), small(1), h.list(&rows)]
        }
        "persistent_term:get/1" => {
            assert!(named(h, "persistent_term:put/2", &[small(8), Eterm::NIL]).is_some());
            vec![small(8)]
        }
        "records:create/4" => {
            let (record, options) = (atom("lists"), crate::map::from_pairs(h.process(), &[(atom("is_exported"), Eterm::TRUE)]));
            let fields = ["lists", "ok"].map(|field| h.tuple(&[atom(field), small(1)]));
            vec![record, record, h.list(&fields), options]
        }
        "records:update/4" | "records:get/2" | "records:get_field_names/1" | "records:get_module/1" | "records:get_name/1" | "records:is_exported/1" => {
            let args = right(h, "records:create/4");
            let record = named(h, "records:create/4", &args).expect("a record");
            match name {
                "records:update/4" => vec![record, args[0], args[0], crate::map::from_pairs(h.process(), &[(atom("ok"), small(2))])],
                "records:get/2" => vec![record, atom("ok")],
                _ => vec![record],
            }
        }
        "re:inspect/2" => vec![h.binary(b"(?<first>a)(?<second>b)"), atom("namelist")],
        "re:import/1" => {
            let header = [crate::re::EXPORT_HEADER, &[0; 14][crate::re::EXPORT_HEADER.len()..]].concat();
            let parts = [atom("re_exported_pattern"), h.binary(&header), h.binary(b"(a|b)*c"), h.list(&[atom("caseless")]), h.binary(b"")];
            vec![h.tuple(&parts)]
        }
        "re:internal_run/4" => vec![h.binary(b"abcabc"), h.binary(b"(a|b)c"), h.list(&[atom("global")]), atom("true")],
        "unicode:characters_to_binary/3" => {
            let text = [small(97), h.binary(b"abc")];
            vec![h.list(&text), atom("unicode"), atom("utf16")]
        }
        _ => Vec::new(),
    }
}

/// `term` with one list, tuple, map or binary of it far longer, by more of what is in it already: what a
/// builtin accepts it mostly still does then. (`below(n)` is any number below `n`.)
pub(super) fn widened(h: &mut Proc, term: Eterm, below: &mut dyn FnMut(usize) -> usize) -> Eterm {
    const MANY: usize = 70_000;
    // The way there, down to what nothing more is in.
    let (mut way, mut at) = (Vec::new(), term);
    while at.is_cons() || at.is_tuple() {
        let parts: Vec<_> = if at.is_tuple() { at.tuple_elems().to_vec() } else { at.list_iter().take(MANY).collect() };
        if parts.is_empty() || below(4) == 0 {
            break;
        }
        let i = below(parts.len().min(40));
        way.push((at, i, parts));
        at = way[way.len() - 1].2[i];
    }
    if !(at.is_cons() || at.is_tuple() || at.is_map() || at.is_bitstring()) {
        let Some((container, ..)) = way.pop() else {
            return term;
        };
        at = container;
    }
    let made = |h: &mut Proc, like: Eterm, parts: &[Eterm]| if like.is_tuple() { h.tuple(parts) } else { h.list(parts) };
    let mut wide = if at.is_bitstring() {
        let Some(own) = crate::binary::as_bytes(at).filter(|own| !own.is_empty()) else {
            return term;
        };
        let bytes: Vec<u8> = own.iter().copied().cycle().take(own.len() * (1 + MANY / own.len())).collect();
        if below(2) == 0 {
            h.binary(&bytes)
        } else {
            // The same, not on whole bytes.
            let shifted: Vec<u8> = std::iter::once(0).chain(bytes.iter().copied()).zip(bytes.iter().copied().chain([0])).map(|(a, b)| a << 5 | b >> 3).collect();
            let root = h.binary(&shifted);
            heap::make_sub_binary(h.process(), root, 3, 8 * bytes.len() as u64)
        }
    } else if at.is_map() {
        let pairs: Vec<_> = crate::map::entries(at).into_iter().chain((0..MANY as i64 / 4).map(|i| (Eterm::small(i), Eterm::small(i)))).collect();
        crate::map::from_pairs(h.process(), &pairs)
    } else {
        let parts: Vec<_> = if at.is_tuple() { at.tuple_elems().to_vec() } else { at.list_iter().take(MANY).collect() };
        let parts: Vec<_> = parts.iter().copied().cycle().take(if parts.is_empty() { 0 } else { MANY }).collect();
        made(h, at, &parts)
    };
    for (container, i, mut parts) in way.into_iter().rev() {
        parts[i] = wide;
        wide = made(h, container, &parts);
    }
    wide
}

/// The pids in `answer` that are neither `scope`'s own nor `parent`.
fn not_given(scope: ScopeRef, answer: Eterm, parent: Eterm) -> Vec<Eterm> {
    let (mut found, mut stack, mut looked) = (Vec::new(), vec![answer], 0);
    while let Some(term) = stack.pop() {
        looked += 1;
        if looked > 100_000 {
            break;
        }
        if term.is_local_pid() && term != parent && scope.is_foreign(term.pid_id()) {
            found.push(term);
        } else if !term.is_immed() {
            heap::for_each_child(term, |child| stack.push(child));
        }
    }
    found
}

/// Takes what the scope of `h` has left, but for a few hundred kilobytes or a few megabytes: `n` tells how many.
pub(super) fn ballast(h: &mut Proc, n: usize) -> Vec<u8> {
    let left = (300 << 10) << (n % 5);
    Vec::with_capacity(h.process().scope.account().room().saturating_sub(left))
}

/// Calls `entry` and waits for its answer.
pub(super) fn call(h: &mut Proc, entry: &BifEntry, args: &[Eterm]) -> BifResult {
    loop {
        crate::account::unasked::anew();
        match bif::call_entry(h.process(), entry, args) {
            Err(e) if e.is_trap() => h.yield_now(),
            Err(e) if e.class == bif::EXC_WAIT => h.wait_bif(),
            answer => return answer,
        }
    }
}

pub(super) fn builtin(name: &str) -> &'static BifEntry {
    static ALL: std::sync::OnceLock<HashMap<String, &'static BifEntry>> = std::sync::OnceLock::new();
    ALL.get_or_init(|| bif::every_entry().into_iter().map(|entry| (format!("{}:{}/{}", entry.module, entry.name, entry.arity), entry)).collect())
        .get(name)
        .unwrap_or_else(|| panic!("there is no {name}"))
}

fn named(h: &mut Proc, name: &str, args: &[Eterm]) -> Option<Eterm> {
    call(h, builtin(name), args).ok()
}

/// What the scope has left when a call is made.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Room {
    Much,
    /// A few hundred kilobytes or a few megabytes.
    Little,
    /// Nothing before the first, and all are made in the turn it has left.
    None,
}

/// What the calls of one builtin have come to.
pub(super) struct Calls {
    entry: &'static BifEntry,
    room: Room,
    pub(super) name: String,
    /// Calls begun.
    pub(super) begun: AtomicUsize,
    /// All have been.
    pub(super) over: AtomicBool,
    pub(super) refused: AtomicUsize,
    /// Calls that returned.
    pub(super) answered: AtomicUsize,
    /// The longest it kept its thread at once.
    pub(super) slowest: Mutex<Duration>,
    /// Which arguments the last call had, of those of [`arguments`].
    pub(super) last: Mutex<Vec<usize>>,
    pub(super) wrong: Mutex<Vec<String>>,
}

impl Calls {
    pub(super) fn new(entry: &'static BifEntry, name: &str, room: Room) -> Arc<Self> {
        Arc::new(Self { entry, room, name: name.into(), begun: AtomicUsize::new(0), over: AtomicBool::new(false), refused: AtomicUsize::new(0), answered: AtomicUsize::new(0), slowest: Default::default(), last: Default::default(), wrong: Default::default() })
    }
}

/// At least as many as [`arguments`] and [`right`] make.
const POOL: usize = 160;

/// Calls the builtin until all calls are made or the scope or the process ends: `total` with any
/// arguments, and then, if the compiler knows its answers, one for each argument there is in each
/// place, with others that fit.
fn call_on(h: &mut Proc, calls: &Calls, total: usize) {
    let parent = h.x(0);
    arguments(h, parent);
    let right = right(h, &calls.name);
    let first = h.process().roots.len();
    for arg in &right {
        h.push_root(*arg);
    }
    let known = h.process().roots.len();
    assert!(known <= POOL);
    // Not `current()`: a call may give up its turn and go on on another thread, and a function that
    // does so may keep the address of what was the thread's own.
    let scope = h.process().scope;
    let entry = calls.entry;
    let arity = entry.arity as usize;
    let mut promise = Promise::of(entry.module, entry.name, entry.arity);
    // Which arguments it may return for, as far as the compiler knows.
    let fit: Vec<Vec<usize>> = (0..arity)
        .map(|k| match &mut promise {
            Some(promise) => (0..known).filter(|&i| promise.takes(k, h.root(i))).collect(),
            None => Vec::new(),
        })
        .collect();
    let all = known.checked_pow(arity as u32).unwrap_or(usize::MAX);
    if calls.room == Room::None {
        assert!(!super::pass(usize::MAX) && scope.is_ending());
    }
    loop {
        let n = calls.begun.fetch_add(1, Ordering::Relaxed);
        // The place that has its turn, and with what.
        let each = n.checked_sub(total.min(all)).map(|n| (n / POOL, n % POOL));
        if let Some((k, i)) = each {
            if promise.is_none() || k >= arity {
                calls.over.store(true, Ordering::Relaxed);
                return;
            }
            if i >= known {
                continue;
            }
        }
        // All of them where there are few enough, and otherwise any.
        let mut choice = if all <= total && each.is_none() { n } else { (n + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15) };
        let mut last = calls.last.lock().unwrap();
        last.clear();
        // Some calls with one argument far longer, and what is right is tried with each.
        let wide = calls.room != Room::None && each.is_none() && n % 4 == 1;
        let mut args: Vec<_> = (0..arity)
            .map(|k| {
                // Mostly those that fit, or few calls would get anywhere.
                let fit = if each.is_some() || all > total && !n.is_multiple_of(4) { &fit[k][..] } else { &[] };
                let index = if let Some((_, i)) = each.filter(|each| each.0 == k) {
                    i
                } else if (n == 0 || wide || each.is_some()) && !right.is_empty() {
                    first + k
                } else if fit.is_empty() {
                    choice % known
                } else {
                    fit[choice % fit.len()]
                };
                let arg = h.root(index);
                last.push(index);
                choice /= known;
                if all > total || each.is_some() { choice = choice.wrapping_mul(0x5851_f42d_4c95_7f2d).rotate_left(31) }
                arg
            })
            .collect();
        drop(last);
        if wide && arity > 0 {
            let mut state = n as u64;
            let mut below = |n: usize| {
                state = state.wrapping_add(0x9e37_79b9_7f4a_7c15).wrapping_mul(0xbf58_476d_1ce4_e5b9).rotate_left(29);
                (state >> 20) as usize % n
            };
            let k = below(arity);
            args[k] = widened(h, args[k], &mut below);
        }
        let given = promise.as_mut().map(|promise| promise.given(&args));
        let ballast = (calls.room == Room::Little).then(|| ballast(h, n));
        let answer = if calls.room == Room::None { bif::call_entry(h.process(), entry, &args) } else { call(h, entry, &args) };
        drop(ballast);
        if let Ok(term) = &answer {
            calls.answered.fetch_add(1, Ordering::Relaxed);
            // Also of one that ends early for want of room: the caller goes on with it until its turn ends.
            let broken = promise.as_mut().zip(given.as_ref()).and_then(|(promise, given)| promise.broken(given, *term));
            if let Some(broken) = broken {
                let last = calls.last.lock().unwrap();
                calls.wrong.lock().unwrap().push(format!("{} (call {n}, of {last:?}) {broken}", calls.name));
            }
        }
        let term = match answer {
            Ok(term) => term,
            Err(e) if e.class == beamc_core::abi::EXC_ERROR && e.reason == crate::atom::atom("notsup") => {
                calls.refused.fetch_add(1, Ordering::Relaxed);
                Eterm::NIL
            }
            Err(e) if e.class <= beamc_core::abi::EXC_EXIT => e.reason,
            Err(_) => Eterm::NIL,
        };
        if !scope.is_ending() {
            for pid in not_given(scope, term, parent) {
                calls.wrong.lock().unwrap().push(format!("{} (call {n}) tells of {pid}", calls.name));
            }
        }
        h.process().roots.truncate(known);
        h.gc_if_needed();
        if calls.room != Room::None {
            h.bump_reds(1);
        }
    }
}

/// Makes all calls of `entry`, in as many scopes as they end; what came of it.
fn try_builtin(h: &mut Proc, entry: &'static BifEntry, name: &str, total: usize, room: Room) -> Tried {
    // Making the arguments again takes longer than most calls, and some builtins end a scope with
    // nearly each.
    let each = if row(entry).is_some() { POOL * entry.arity as usize } else { 0 };
    tried(h, Calls::new(entry, name, room), 1 + (total + each) / 25, move |h, calls| call_on(h, calls, total))
}

/// Has `play` make the calls, in `most` scopes at most; what came of it.
pub(super) fn tried(h: &mut Proc, calls: Arc<Calls>, most: usize, play: impl Fn(&mut Proc, &Calls) + Copy + Send + 'static) -> Tried {
    let name = &calls.name;
    let mut waits = false;
    let mut before = 0;
    for _ in 0..most {
        let theirs = calls.clone();
        let me = h.pid();
        let (s, scope) = started(h, 32 * MB, body(move |h| play(h, &theirs)), me);
        let mut quiet = (usize::MAX, Instant::now());
        loop {
            // What it sends us is its own until we take it.
            let message = h.receive_any(Some(Duration::from_millis(10)));
            if let Some(message) = message {
                if message.is_tuple() && message.arity() == 5 && message.word_term(3) == s.runner {
                    break;
                }
                h.gc_if_needed();
                continue;
            }
            let begun = calls.begun.load(Ordering::Relaxed);
            let quietly = quiet.1.elapsed();
            if begun != quiet.0 {
                quiet = (begun, Instant::now());
            } else if scope.account().is_stopped() {
                if quietly > Duration::from_secs(20) {
                    calls.wrong.lock().unwrap().push(format!("{name}: call {begun} does not end with its scope"));
                    return (calls.clone(), waits);
                }
            } else if quietly > Duration::from_millis(200) && scope.island().queue.lock().unwrap().idle {
                // It waits for something that does not come.
                waits = true;
                scope.stop();
                quiet.1 = Instant::now();
            } else if quietly > Duration::from_secs(1) {
                // It has more to go through than there is time for, but gives up its turns.
                scope.stop();
                quiet.1 = Instant::now();
            }
        }
        let longest = Duration::from_nanos(scope.island().longest_turn.load(Ordering::Relaxed));
        let mut slowest = calls.slowest.lock().unwrap();
        *slowest = longest.max(*slowest);
        drop(slowest);
        while h.receive_any(Some(Duration::ZERO)).is_some() {}
        h.gc(true);
        if scope.account().used() != 0 {
            calls.wrong.lock().unwrap().push(format!("{name}: a scope ended with {} bytes after call {} of {:?}", scope.account().used(), calls.begun.load(Ordering::Relaxed), calls.last.lock().unwrap()));
        }
        let begun = calls.begun.load(Ordering::Relaxed);
        if calls.over.load(Ordering::Relaxed) || begun == before {
            break;
        }
        before = begun;
        h.process().roots.clear();
    }
    (calls.clone(), waits)
}

/// What came of the calls of one builtin, and whether it waited in any.
pub(super) type Tried = (Arc<Calls>, bool);

/// What came of every builtin that is one of `chosen`, on four threads.
fn try_each(total: usize, room: Room, chosen: fn(&BifEntry) -> bool) -> Vec<Tried> {
    let next = Arc::new(AtomicUsize::new(0));
    let all: Arc<Mutex<Vec<Tried>>> = Default::default();
    let only = std::env::var("HOSTILE_ONLY").ok();
    let threads: Vec<_> = (0..4)
        .map(|_| {
            let (next, all, only) = (next.clone(), all.clone(), only.clone());
            std::thread::spawn(move || {
                let entries = bif::every_entry();
                owner(move |h| loop {
                    let index = next.fetch_add(1, Ordering::Relaxed);
                    let Some(&entry) = entries.get(index) else {
                        return;
                    };
                    let name = format!("{}:{}/{}", entry.module, entry.name, entry.arity);
                    if !chosen(entry) || only.as_ref().is_some_and(|only| !name.contains(only.as_str())) {
                        continue;
                    }
                    if only.is_some() || std::env::var("HOSTILE_CALLS").is_ok() {
                        eprintln!("{name}");
                    }
                    let tried = try_builtin(h, entry, &name, total, room);
                    all.lock().unwrap().push(tried);
                })
            })
        })
        .collect();
    threads.into_iter().for_each(|thread| thread.join().unwrap());
    let all = std::mem::take(&mut *all.lock().unwrap());
    all
}

fn row(entry: &BifEntry) -> Option<&'static Row> {
    promises::row(entry.module, entry.name, entry.arity)
}

/// Every builtin the compiler knows the answers of, with enough calls that each gives some.
#[test]
fn built_ins_return_what_the_compiler_was_promised() {
    let (mut wrong, mut silent) = (Vec::new(), Vec::new());
    for (calls, _) in try_each(calls(), Room::Much, |entry| row(entry).is_some()) {
        wrong.append(&mut calls.wrong.lock().unwrap());
        let answers = row(calls.entry).is_some_and(|row| !matches!(row.ret, Ret::Never | Ret::Raise));
        if answers && calls.answered.load(Ordering::Relaxed) == 0 {
            silent.push(calls.name.clone());
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    assert!(silent.is_empty(), "never answered: {silent:?}");
}

/// What takes much at once asks for it before.
#[test]
fn nothing_takes_much_without_asking() {
    if !alone("hostile::nothing_takes_much_without_asking") {
        return;
    }
    crate::account::unasked::WATCHES.store(true, Ordering::Relaxed);
    let all = try_each(calls(), Room::Little, |_| true);
    let wrong: Vec<_> = all.iter().flat_map(|(calls, _)| std::mem::take(&mut *calls.wrong.lock().unwrap())).collect();
    for (calls, _) in all.iter().filter(|(calls, _)| calls.answered.load(Ordering::Relaxed) == 0) {
        println!("never answered: {} {}", calls.name, calls.begun.load(Ordering::Relaxed));
    }
    let found = crate::account::unasked::found();
    assert!(found.is_empty() && wrong.is_empty(), "{}", [found, wrong].concat().join("\n"));
}

/// Compiled code goes on until its turn ends, and believes what it is told until then.
#[test]
fn built_ins_keep_their_promises_when_the_scope_is_out_of_memory() {
    let all = try_each(calls(), Room::None, |_| true);
    let wrong: Vec<_> = all.iter().flat_map(|(calls, _)| std::mem::take(&mut *calls.wrong.lock().unwrap())).collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// What reaches beyond the scope is refused before its arguments are looked at.
#[test]
fn what_is_the_programs_alone_is_refused() {
    let names = [
        "erlang:halt/0", "erlang:halt/1", "erlang:open_port/2", "erlang:ports/0", "erlang:list_to_pid/1", "erlang:list_to_ref/1",
        "erlang:list_to_port/1", "erlang:suspend_process/1", "erlang:display/1", "erlang:display_string/1", "erlang:system_flag/2",
        "erlang:statistics/1", "erlang:memory/0", "erlang:loaded/0", "os:getenv/0", "os:getenv/1", "os:putenv/2", "os:unsetenv/1",
        "os:set_signal/2", "erts_internal:erase_persistent_terms/0", "erts_internal:processes_next/1", "erl_debugger:register/1",
        "erl_ddll:try_load/3", "erts_debug:lcnt_control/1", "erlang:load_nif/2",
    ];
    owner(move |h| {
        let entry = body(move |h| {
            for name in names {
                let entry = builtin(name);
                let answer = call(h, entry, &vec![Eterm::NIL; entry.arity as usize]);
                assert!(answer.is_err_and(|e| e.reason == crate::atom::atom("notsup")), "{name}");
            }
            // Every file, socket and terminal.
            let modules = ["prim_file", "prim_inet", "prim_socket", "prim_tty", "prim_buffer", "zlib", "erl_debugger", "erl_ddll"];
            for entry in bif::every_entry().into_iter().filter(|entry| modules.contains(&entry.module)) {
                let answer = call(h, entry, &vec![Eterm::NIL; entry.arity as usize]);
                let allowed = answer.is_ok_and(|answer| answer.is_immed());
                assert!(answer.is_err_and(|e| e.reason == crate::atom::atom("notsup")) || allowed, "{}:{}", entry.module, entry.name);
            }
        });
        let (s, scope) = started(h, 32 * MB, entry, Eterm::NIL);
        assert_eq!(super::runner::tests::outcome(h, &s, &scope), "{returned,normal}");
    });
}

/// A pid or a reference is somebody's to give: a scope cannot make one from bytes, not even of what
/// is its own. And it reaches no other node.
#[test]
fn no_scope_makes_what_it_was_not_given() {
    owner(|h| {
        let entry = body(|h| {
            let me = h.pid();
            let reference = h.make_ref();
            let alias = h.alias(false);
            for given in [me, reference, alias] {
                let nested = h.list(&[Eterm::small(1), given]);
                let key = crate::map::from_pairs(h.process(), &[(given, Eterm::NIL)]);
                for term in [given, nested, key] {
                    let compressed = h.list(&[atom("compressed")]);
                    let options = h.list(&[atom("safe")]);
                    for bytes in [named(h, "erlang:term_to_binary/1", &[term]), named(h, "erlang:term_to_binary/2", &[term, compressed])] {
                        let bytes = bytes.expect("its bytes");
                        assert_eq!(named(h, "erlang:binary_to_term/1", &[bytes]), None, "{term}");
                        assert_eq!(named(h, "erlang:binary_to_term/2", &[bytes, options]), None, "{term}");
                    }
                }
            }
            let data = h.tuple(&[atom("data"), Eterm::small(1)]);
            let bytes = named(h, "erlang:term_to_binary/1", &[data]).expect("its bytes");
            assert!(named(h, "erlang:binary_to_term/1", &[bytes]).is_some_and(|term| crate::term::eq_exact(term, data)));

            let node = "other@host";
            let elsewhere = h.tuple(&[atom("logger"), atom(node)]);
            assert_eq!(named(h, "erlang:send/2", &[elsewhere, data]), Some(data));
            assert_eq!(named(h, "erlang:monitor_node/2", &[atom(node), Eterm::TRUE]), None);

            // A pattern whose compilation takes longer than a turn.
            let long = h.binary(&vec![b'a'; 1 << 17]);
            assert!(named(h, "re:compile/1", &[long]).is_some_and(|answer| answer.tuple_elems()[0] == atom("ok")));
        });
        let (s, scope) = started(h, 32 * MB, entry, Eterm::NIL);
        assert_eq!(super::runner::tests::outcome(h, &s, &scope), "{returned,normal}");
    });
}

/// The program that reads what a scope wrote of a reference to something has a reference to nothing,
/// though the scope is still there: what is in a scope is reached by messages to its processes only.
#[test]
fn nothing_in_a_scope_is_reached_by_its_id() {
    fn written(h: &mut Proc, reference: Eterm) -> Eterm {
        let bytes = named(h, "erlang:term_to_binary/1", &[reference]).expect("its bytes");
        let text = named(h, "erlang:ref_to_list/1", &[reference]).expect("its text");
        h.tuple(&[bytes, text])
    }
    fn read(h: &mut Proc, written: Eterm) -> [Eterm; 2] {
        let &[bytes, text] = written.tuple_elems() else { panic!("not both") };
        ["erlang:binary_to_term/1", "erlang:list_to_ref/1"].into_iter().zip([bytes, text]).map(|(name, written)| {
            let reference = named(h, name, &[written]).expect("a reference");
            assert!(reference.is_ref());
            reference
        }).collect::<Vec<_>>().try_into().unwrap()
    }
    fn array(h: &mut Proc) -> Eterm {
        named(h, "atomics:new/2", &[Eterm::small(8), Eterm::NIL]).expect("an array")
    }
    owner(|h| {
        let own = array(h);
        h.push_root(own);
        let of_own = written(h, own);
        h.push_root(of_own);
        assert!(read(h, of_own).iter().all(|reference| reference.resource_ref() == own.resource_ref()));

        let parent = h.pid();
        let entry = body(move |h| {
            let array = array(h);
            h.push_root(array);
            let message = written(h, array);
            h.send(parent, message);
            h.receive_any(None);
        });
        let (s, scope) = started(h, 32 * MB, entry, Eterm::NIL);
        let message = h.receive_any(Some(Duration::from_secs(60))).expect("what the scope wrote");
        h.push_root(message);
        assert!(read(h, message).iter().all(|reference| reference.resource_ref().is_none()));
        h.send(s.entry, Eterm::OK);
        assert_eq!(super::runner::tests::outcome(h, &s, &scope), "{returned,normal}");
    });
}

#[test]
fn no_builtin_does_harm_whatever_it_is_called_with() {
    let (mut told, mut wrong) = (Vec::new(), Vec::new());
    for (calls, waits) in try_each(calls(), Room::Much, |_| true) {
        let refused = calls.refused.load(Ordering::Relaxed) != 0;
        wrong.append(&mut calls.wrong.lock().unwrap());
        told.push((*calls.slowest.lock().unwrap(), calls.name.clone(), refused, waits));
    }
    told.sort();
    for (slowest, name, _, _) in told.iter().rev().take(10) {
        println!("{slowest:?} {name}");
    }
    let waits: Vec<_> = told.iter().filter(|builtin| builtin.3).map(|builtin| builtin.1.as_str()).collect();
    println!("wait: {waits:?}");
    println!("refused: {}", told.iter().filter(|builtin| builtin.2).count());
    wrong.extend(told.iter().filter(|builtin| builtin.0 > Duration::from_secs(3)).map(|(longest, name, ..)| format!("{name} keeps its thread for {longest:?}")));
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Whether nothing else runs in this process, which has a single arena: the test `name` is run again
/// in one like that, or else what [`allocated`] tells is of everybody, or not of all.
pub(super) fn alone(name: &str) -> bool {
    const ALONE: &str = "BEAMRT_ALONE";
    if std::env::var_os(ALONE).is_some() {
        return true;
    }
    let mut command = std::process::Command::new(std::env::current_exe().unwrap());
    command.args(["--exact", &format!("scope::{name}"), "--nocapture"]).env(ALONE, "1").env("MALLOC_ARENA_MAX", "1");
    // What a thread's own bins keep counts as taken.
    command.env("GLIBC_TUNABLES", "glibc.malloc.tcache_count=0");
    let out = command.output().unwrap();
    assert!(out.status.success(), "{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    false
}

/// Bytes this process has from the global allocator, if it is [`alone`]: what heap blocks and small
/// binaries are cut from is not.
#[cfg(target_env = "gnu")]
fn allocated() -> i64 {
    // SAFETY: it only reads the allocator's own counts.
    let info = unsafe { libc::mallinfo2() };
    (info.uordblks + info.hblkhd) as i64 + crate::fatal::fail_next::MAPPED.load(Ordering::Relaxed)
}

/// Arguments that `entry` answers for, each by its place on the roots of `h`.
#[cfg(target_env = "gnu")]
fn answered(h: &mut Proc, entry: &BifEntry, name: &str) -> Vec<Vec<usize>> {
    let known = h.process().roots.len();
    let arity = entry.arity as usize;
    let mut found = Vec::new();
    let right = right(h, name);
    if !right.is_empty() {
        for &arg in &right {
            h.push_root(arg);
        }
        return vec![(known..known + arity).collect()];
    }
    let mut promise = Promise::of(entry.module, entry.name, entry.arity);
    let fit: Vec<Vec<usize>> = (0..arity)
        .map(|k| (0..known).filter(|&i| promise.as_mut().is_none_or(|promise| promise.takes(k, h.root(i)))).collect())
        .collect();
    if fit.iter().any(Vec::is_empty) {
        return found;
    }
    let mut n = 0x9e37_79b9_7f4a_7c15u64;
    for _ in 0..300 {
        let places: Vec<_> = fit
            .iter()
            .map(|fit| {
                n = n.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(0x1405_7b7e_f767_814f).rotate_left(29);
                fit[n as usize % fit.len()]
            })
            .collect();
        let args: Vec<_> = places.iter().map(|&at| h.root(at)).collect();
        h.process().ctx.reds_left = 4000;
        let answer = bif::call_entry(h.process(), entry, &args);
        if h.process().scope.is_ending() {
            break;
        }
        // One that takes longer than a turn is not gone on with.
        h.process().trap = None;
        if answer.is_ok() {
            found.push(places);
            if found.len() == 3 {
                break;
            }
        }
    }
    found
}

/// Calls `entry` again and again and keeps all it answers: what that takes, and what the scope is
/// charged for it, by call. The first argument, if it is a number, goes up from `from`.
#[cfg(target_env = "gnu")]
fn kept(h: &mut Proc, entry: &BifEntry, args: &[usize], from: i64) -> Option<(i64, i64)> {
    const CALLS: usize = 400;
    h.process().roots.reserve(CALLS);
    let settle = |h: &mut Proc| {
        // Signals are charged for when the process that runs the scope has had its turn.
        for _ in 0..8 {
            h.bump_reds(4000);
            h.yield_now();
        }
        (allocated(), h.process().scope.account().used())
    };
    let (taken, charged) = settle(h);
    let scope = h.process().scope;
    let limit = scope.limit() as i64;
    let mut calls = 0;
    while calls < CALLS as i64 && scope.account().used() < limit / 2 {
        let mut args: Vec<_> = args.iter().map(|&at| h.root(at)).collect();
        // The same number twice is often the same thing.
        if let Some(first) = args.first_mut().filter(|first| first.is_small()) {
            *first = Eterm::small(from + calls);
        }
        h.process().ctx.reds_left = 4000;
        let answer = bif::call_entry(h.process(), entry, &args);
        h.process().trap = None;
        h.push_root(answer.ok()?);
        calls += 1;
    }
    let (taken_then, charged_then) = settle(h);
    (calls > 50).then(|| ((taken_then - taken) / calls, (charged_then - charged) / calls))
}

/// A scope is charged for whatever its builtins have it keep, or its limit is none. Nothing else
/// may run meanwhile, so the test has a process to itself.
#[test]
#[cfg(target_env = "gnu")]
fn what_a_builtin_keeps_is_charged() {
    if !alone("hostile::what_a_builtin_keeps_is_charged") {
        return;
    }
    let free = Arc::new(Mutex::new(Vec::new()));
    let tried = Arc::new(Mutex::new(Vec::new()));
    let (told, counted) = (free.clone(), tried.clone());
    owner(move |h| {
        for entry in bif::every_entry() {
            let name = format!("{}:{}/{}", entry.module, entry.name, entry.arity);
            println!("{name}");
            let (told, counted) = (told.clone(), counted.clone());
            let entry = body(move |h| {
                // What it sends to others is theirs once they have it.
                let me = h.pid();
                arguments(h, me);
                for args in answered(h, entry, &name) {
                    let known = h.process().roots.len();
                    // The allocator rounds up, and lists double.
                    let free = |&(taken, charged): &(i64, i64)| taken > 2 * charged + 48;
                    let mut found = kept(h, entry, &args, 1);
                    if found.is_some() {
                        counted.lock().unwrap().push(name.clone());
                    }
                    if found.as_ref().is_some_and(free) {
                        // A table that has grown is there to be used again.
                        h.process().roots.truncate(known);
                        h.gc(true);
                        found = kept(h, entry, &args, 1000);
                    }
                    if let Some((taken, charged)) = found {
                        println!("{name} keeps {taken} bytes and is charged {charged}");
                        if free(&(taken, charged)) {
                            told.lock().unwrap().push(format!("{name} keeps {taken} bytes and is charged {charged}"));
                        }
                    }
                    h.process().roots.truncate(known);
                }
            });
            let (s, _scope) = started(h, 64 * MB, entry, Eterm::NIL);
            loop {
                let message = h.receive_any(Some(Duration::from_secs(60))).expect("the scope ends");
                if message.is_tuple() && message.arity() == 5 && message.word_term(3) == s.runner {
                    break;
                }
            }
            h.gc(true);
        }
    });
    let (free, mut tried) = (free.lock().unwrap(), tried.lock().unwrap());
    tried.dedup();
    println!("{} tried", tried.len());
    for name in ["atomics:new/2", "counters:new/2", "ets:match_spec_compile/1", "ets:new/2", "ets:select/3", "persistent_term:put/2"] {
        assert!(tried.iter().any(|tried| tried == name), "{name} was not tried");
    }
    assert!(free.is_empty(), "{}", free.join("\n"));
}

/// What becomes of a scope of `limit` bytes that runs `f`.
fn ends(limit: u64, f: impl FnOnce(&mut Proc) + Send + 'static) -> String {
    ends_after(limit, f).0
}

/// [`ends`], and the most bytes it held.
fn ends_after(limit: u64, f: impl FnOnce(&mut Proc) + Send + 'static) -> (String, i64) {
    let told = Arc::new(Mutex::new(Default::default()));
    let tell = told.clone();
    owner(move |h| {
        let entry = body(move |h| {
            f(h);
            h.yield_now();
        });
        let (s, scope) = started(h, limit, entry, Eterm::NIL);
        let outcome = super::runner::tests::outcome(h, &s, &scope);
        assert_eq!(scope.account().used(), 0, "{outcome}");
        *tell.lock().unwrap() = (outcome, scope.account().peak());
    });
    let told = told.lock().unwrap().clone();
    told
}

/// Tables take memory for places no object is in: for those of objects that are gone, for shards,
/// and for readers.
#[test]
#[cfg(target_env = "gnu")]
fn what_a_table_takes_is_charged() {
    if !alone("hostile::what_a_table_takes_is_charged") {
        return;
    }
    /// A table of `objects` objects `{I}`, or all `{1}`: its place on the roots.
    fn filled(h: &mut Proc, kind: &str, objects: i64) -> usize {
        let options = h.list(&[atom(kind)]);
        let table = named(h, "ets:new/2", &[atom("lists"), options]).expect("a table");
        let table = h.push_root(table);
        let insert = builtin("ets:insert/2");
        for i in 0..objects {
            let object = h.tuple(&[Eterm::small(if kind == "duplicate_bag" { 1 } else { i })]);
            assert!(call(h, insert, &[h.root(table), object]).is_ok());
            h.gc_if_needed();
        }
        table
    }
    type Way = (&'static str, usize, fn(&mut Proc));
    let ways: [Way; 6] = [
        ("empty", 40, |h| {
            let on = |h: &mut Proc, name| h.tuple(&[atom(name), Eterm::TRUE]);
            let options = [on(h, "write_concurrency"), on(h, "read_concurrency")];
            let options = h.list(&options);
            named(h, "ets:new/2", &[atom("lists"), options]).expect("a table");
        }),
        ("full", 1, |h| {
            filled(h, "set", 70_000);
        }),
        ("ordered", 1, |h| {
            filled(h, "ordered_set", 70_000);
        }),
        ("one key's", 1, |h| {
            filled(h, "duplicate_bag", 70_000);
        }),
        ("emptied", 3, |h| {
            let table = filled(h, "set", 70_000);
            let delete = builtin("ets:delete/2");
            for i in 0..70_000 {
                assert!(call(h, delete, &[h.root(table), Eterm::small(i)]).is_ok());
            }
            let object = h.tuple(&[Eterm::small(-1)]);
            named(h, "ets:insert/2", &[h.root(table), object]);
        }),
        ("all but one of one key's", 3, |h| {
            let table = filled(h, "duplicate_bag", 70_000);
            let kept = h.tuple(&[Eterm::small(1), Eterm::NIL]);
            named(h, "ets:insert/2", &[h.root(table), kept]);
            let gone = h.tuple(&[Eterm::small(1)]);
            named(h, "ets:delete_object/2", &[h.root(table), gone]);
        }),
    ];
    // A thread keeps memory to use again, for terms among others ([`crate::nif::heap::SPARE_WORDS`]).
    // A table of any of these ways takes many times that, all of them together if it is empty.
    const KEPT: i64 = 128 << 10;
    for (name, times, way) in ways {
        let outcome = ends(256 * MB, move |h| {
            let settle = |h: &mut Proc| {
                h.gc(true);
                for _ in 0..8 {
                    h.bump_reds(4000);
                    h.yield_now();
                }
                (allocated(), h.process().scope.account().other())
            };
            let (taken, charged) = settle(h);
            for _ in 0..times {
                way(h);
            }
            let (taken_then, charged_then) = settle(h);
            let (taken, charged) = (taken_then - taken, charged_then - charged);
            assert!(taken < charged + charged / 4 + KEPT, "{name} tables take {taken} bytes and are charged {charged}");
        });
        assert_eq!(outcome, "{returned,normal}", "{name}");
    }
}

/// What a builtin takes for itself while it runs counts, too.
#[test]
fn a_builtin_takes_no_more_than_there_is_room_for() {
    type Way = (&'static str, fn(&mut Proc));
    let ways: [Way; 3] = [
        ("a record's fields", |h| {
            // As many fields as the bytes could be of, which they are not.
            const FIELDS: usize = 340_000;
            let mut bytes = vec![131, crate::dist::etf::RECORD_EXT];
            bytes.extend_from_slice(&(FIELDS as u32).to_be_bytes());
            bytes.push(0);
            bytes.extend_from_slice(b"w\x01aw\x01a");
            bytes.extend_from_slice(&b"w\x01a".repeat(FIELDS));
            let bytes = h.binary(&bytes);
            named(h, "erlang:binary_to_term/1", &[bytes]);
        }),
        ("a match specification's terms", |h| {
            let vars: Vec<_> = (0..200).map(|i| atom(&format!("${i}"))).collect();
            let head = h.tuple(&vars);
            let all = atom("$$");
            let length = h.tuple(&[atom("length"), all]);
            let guard = h.tuple(&[atom(">"), length, Eterm::small(0)]);
            let guards = h.list(&vec![guard; 3000]);
            let result = h.list(&[Eterm::TRUE]);
            let clause = h.tuple(&[head, guards, result]);
            let spec = h.list(&[clause]);
            let object = h.tuple(&vec![Eterm::NIL; 200]);
            let options = h.list(&[atom("set")]);
            let table = named(h, "ets:new/2", &[atom("lists"), options]).expect("a table");
            named(h, "ets:insert/2", &[table, object]).expect("an object");
            named(h, "ets:select/2", &[table, spec]);
        }),
        ("bytes between bytes", |h| {
            let bytes = h.binary(&vec![b'0'; 5 << 20]);
            let bytes = heap::make_sub_binary(h.process(), bytes, 4, 8 * ((5 << 20) - 1));
            named(h, "erts_internal:binary_to_integer/2", &[bytes, Eterm::small(10)]);
        }),
    ];
    let ends: Vec<_> = ways.into_iter().map(|(name, way)| (name, ends(8 * MB, way))).collect();
    assert!(ends.iter().all(|(_, end)| end == "memory_exceeded"), "{ends:?}");
}

/// What is made in one go is not begun where there is no room for all of it.
#[test]
fn what_is_made_in_one_go_is_refused_before() {
    use crate::scheduler::{spawn_rust, SpawnOpts};
    type Way = (&'static str, fn(&mut Proc));
    // Of 4.6 MB, not made in the scope.
    const NILS: &[Eterm] = &[Eterm::NIL; 600_000];
    const BYTES: &[u8] = &[0; 6 << 20];
    fn wide(h: &mut Proc) -> Eterm {
        h.tuple(NILS)
    }
    /// Takes all the room there is left, a little at a time.
    fn fill(h: &mut Proc) {
        for _ in 0..60 {
            h.list(&NILS[..10_000]);
            h.yield_now();
        }
    }
    /// Makes its dictionary of 3 MB, and a list as large.
    fn dictionary(h: &mut Proc) {
        for i in 0..60_000 {
            h.process().dict.put(Eterm::small(i), Eterm::NIL);
        }
        let _held = h.list(&NILS[..200_000]);
    }
    /// A binary of 5 MB, as `term_to_binary/1` has it.
    static ENCODED: [u8; 6 + (5 << 20)] = {
        let mut bytes = [0; 6 + (5 << 20)];
        (bytes[0], bytes[1], bytes[3]) = (131, 109, 5 << 4);
        bytes
    };
    let ways: [Way; 40] = [
        ("a copy", |h| {
            // It fits, but not besides what there is.
            let row = h.tuple(&NILS[..300]);
            let (me, term, _held) = (h.pid(), h.tuple(&[row; 2000]), h.list(&NILS[..300_000]));
            h.send(me, term);
        }),
        ("text of the program", |h| {
            let bytes = heap::make_refc_binary(h.process(), crate::binary::RcBinary::from_static(BYTES), BYTES.len());
            let (list, _held) = (h.list(&[Eterm::small(0x4e2d), bytes]), h.list(&NILS[..300_000]));
            let _ = crate::bif_ext::chardata_to_utf8(list, &mut Vec::new());
        }),
        ("bytes of the program", |h| {
            let bytes = heap::make_refc_binary(h.process(), crate::binary::RcBinary::from_static(BYTES), BYTES.len());
            let (list, _held) = (h.list(&[bytes]), h.list(&NILS[..300_000]));
            let _ = crate::binary::flatten_iolist(list, &mut Vec::new());
        }),
        ("a byte behind bytes", |h| {
            let bytes = heap::make_refc_binary(h.process(), crate::binary::RcBinary::from_static(BYTES), BYTES.len());
            let list = h.list(&[bytes, Eterm::small(1)]);
            let _ = crate::binary::flatten_iolist(list, &mut Vec::new());
        }),
        ("a character behind text", |h| {
            let bytes = heap::make_refc_binary(h.process(), crate::binary::RcBinary::from_static(BYTES), BYTES.len());
            let list = h.list(&[bytes, Eterm::small(0x4e2d)]);
            let _ = crate::bif_ext::chardata_to_utf8(list, &mut Vec::new());
        }),
        ("copies of a wide object", |h| {
            let options = h.list(&[atom("duplicate_bag")]);
            let table = named(h, "ets:new/2", &[atom("lists"), options]).expect("a table");
            let object = h.tuple(&NILS[..100_000]);
            let objects = h.list(&[object; 200]);
            named(h, "ets:insert/2", &[table, objects]);
        }),
        ("setelement", |h| {
            let term = wide(h);
            named(h, "erlang:setelement/3", &[Eterm::small(1), term, Eterm::NIL]);
        }),
        ("set_tuple_element", |h| {
            let term = wide(h);
            crate::prim::replace_first(h.process(), beamc_core::encode::PRIM_TUPLE_SET_ELEMENT, term, Eterm::NIL);
        }),
        ("update_record", |h| {
            let term = wide(h);
            crate::prim::replace_first(h.process(), beamc_core::encode::PRIM_UPDATE_RECORD, term, Eterm::NIL);
        }),
        ("a native record", |h| {
            let field = atom("lists");
            let updates = crate::map::from_pairs(h.process(), &[(field, Eterm::OK)]);
            let record = crate::record::make(h.process(), field, field, true, &vec![field; 280_000], &NILS[..280_000]);
            named(h, "records:update/4", &[record, field, field, updates]);
        }),
        ("a native record from a list", |h| {
            let (name, flag) = (atom("lists"), atom("is_exported"));
            let (field, options) = (h.tuple(&[name, Eterm::OK]), crate::map::from_pairs(h.process(), &[(flag, Eterm::TRUE)]));
            let fields = h.list(&vec![field; 200_000]);
            named(h, "records:create/4", &[name, name, fields, options]);
        }),
        ("the names of a native record's fields", |h| {
            let field = atom("lists");
            let record = crate::record::make(h.process(), field, field, true, &vec![field; 280_000], &NILS[..280_000]);
            named(h, "records:get_field_names/1", &[record]);
        }),
        ("the process dictionary", |h| {
            dictionary(h);
            named(h, "erlang:get/0", &[]);
        }),
        ("the keys of the process dictionary", |h| {
            dictionary(h);
            named(h, "erlang:get_keys/0", &[]);
        }),
        ("the process dictionary, taken", |h| {
            dictionary(h);
            named(h, "erlang:erase/0", &[]);
        }),
        ("a binary in bytes", |h| {
            let bytes = heap::make_refc_binary(h.process(), crate::binary::RcBinary::from_static(&ENCODED), ENCODED.len());
            let _held = h.list(&NILS[..220_000]);
            named(h, "erlang:binary_to_term/1", &[bytes]);
        }),
        ("a part of a text of the program", |h| {
            let bytes = heap::make_refc_binary(h.process(), crate::binary::RcBinary::from_static(BYTES), BYTES.len());
            let (_held, pattern) = (h.list(&NILS[..300_000]), h.binary(b"a"));
            named(h, "re:split/2", &[bytes, pattern]);
        }),
        ("options of re:split", |h| {
            // Nothing is made of them: what ends the scope is the text.
            let options = h.list(&vec![atom("trim"); 250_000]);
            let (text, pattern) = (h.binary(&BYTES[..3 << 20]), h.binary(b"a"));
            assert!(h.process().scope.account().peak() < 8 * MB as i64);
            named(h, "re:split/3", &[text, pattern, options]);
        }),
        ("append_element", |h| {
            let term = wide(h);
            named(h, "erlang:append_element/2", &[term, Eterm::NIL]);
        }),
        ("insert_element", |h| {
            let term = wide(h);
            named(h, "erlang:insert_element/3", &[Eterm::small(2), term, Eterm::NIL]);
        }),
        ("delete_element", |h| {
            let term = wide(h);
            named(h, "erlang:delete_element/2", &[Eterm::small(2), term]);
        }),
        ("bytes of a list", |h| {
            let bytes = heap::make_refc_binary(h.process(), crate::binary::RcBinary::from_static(BYTES), BYTES.len());
            // With these, the buffer has no room to become 8 MB.
            let _held = h.list(&NILS[..220_000]);
            h.process().ctx.reds_left = 100_000;
            let _ = crate::bif_apps::IodataWalk::new(bytes).collect(h.process(), &mut Vec::new());
        }),
        ("list_to_tuple", |h| {
            let list = h.list(&NILS[..400_000]);
            named(h, "erlang:list_to_tuple/1", &[list]);
        }),
        ("make_tuple", |h| {
            named(h, "erlang:make_tuple/2", &[Eterm::small(2 << 20), Eterm::NIL]);
        }),
        ("states of a compiled pattern", |h| {
            // Different last bytes force disjoint paths in the reversed trie.
            // The inputs fit easily, but 400,000 states exceed 8 MiB.
            let a = h.binary(&BYTES[..200_000]);
            let b = h.binary(&[1; 200_000]);
            let patterns = h.list(&[a, b]);
            assert!(h.process().scope.account().peak() < 8 * MB as i64);
            named(h, "binary:compile_pattern/1", &[patterns]);
        }),
        ("re:replace", |h| {
            let (text, other) = (h.binary(&[b'a'; 5 << 20]), h.binary(b"b"));
            named(h, "re:replace/4", &[text, other, other, Eterm::NIL]);
        }),
        ("calls of a group of a pattern", |h| {
            let (text, pattern) = (h.binary(&[b'a'; 50_000]), h.binary(format!("(a){}(?1)*", "()".repeat(500)).as_bytes()));
            named(h, "re:run/2", &[text, pattern]);
        }),
        ("matches of a pattern of many groups", |h| {
            let (text, pattern) = (h.binary(&[b'a'; 50_000]), h.binary(format!("a{}", "()".repeat(5000)).as_bytes()));
            let options = h.list(&[atom("global")]);
            named(h, "re:run/3", &[text, pattern, options]);
        }),
        ("a pattern that repeats much", |h| {
            let (_held, pattern) = (h.binary(&BYTES[..4 << 20]), h.binary(b"(?:(?:ab){1000}){250}"));
            named(h, "re:compile/1", &[pattern]);
        }),
        ("a persistent term", |h| {
            // There is room for one copy, not for that of the key and that of the value.
            let term = h.tuple(&NILS[..400_000]);
            named(h, "persistent_term:put/2", &[term, term]);
        }),
        ("a wide object", |h| {
            let (table, object) = (named(h, "ets:new/2", &[atom("lists"), Eterm::NIL]).expect("a table"), wide(h));
            named(h, "ets:insert/2", &[table, object]);
        }),
        ("changes of an object", |h| {
            let table = named(h, "ets:new/2", &[atom("lists"), Eterm::NIL]).expect("a table");
            let change = h.tuple(&[Eterm::small(2), Eterm::NIL]);
            named(h, "ets:insert/2", &[table, change]);
            let changes = h.list(&vec![change; 300_000]);
            named(h, "ets:update_element/3", &[table, Eterm::small(2), changes]);
            // (Nothing is made of them.)
            fill(h);
        }),
        ("places where what is replaced goes", |h| {
            let text = h.binary(b"a");
            let places = h.list(&vec![Eterm::small(0); 300_000]);
            let options = h.tuple(&[atom("insert_replaced"), places]);
            let options = h.list(&[options]);
            named(h, "binary:replace/4", &[text, text, text, options]);
        }),
        ("options of term_to_binary", |h| {
            let option = [atom("deterministic"); 1000];
            let options = (0..400).fold(Eterm::NIL, |options, _| heap::make_list_with_tail(h.process(), &option, options));
            named(h, "erlang:term_to_binary/2", &[Eterm::NIL, options]);
            fill(h);
        }),
        ("the bytes of a fun", |h| {
            let entry = Box::leak(Box::new(term::FunEntry {
                code: crate::abi_slot::pack(0x1000),
                module: atom("lists").0,
                name: atom("lists").0,
                arity: 1,
                num_free: 1,
                index: 0,
                uniq: 0,
            }));
            let bytes = h.binary(&BYTES[..200]);
            let bytes = h.list(&vec![bytes; 30_000]);
            let _held = h.list(&NILS[..80_000]);
            let fun = heap::make_fun(h.process(), entry, &[bytes]);
            named(h, "erlang:term_to_binary/1", &[fun]);
        }),
        ("patterns to look for", |h| {
            let (text, pattern) = (h.binary(&[b'b'; 100]), h.binary(b"a"));
            // Each pending pattern descriptor (`Bytes`) is 16 bytes instead of 24, so
            // 300,000 entries fit in the list (~4.8 MB) and exceed 8 MiB when `patterns` grows.
            let patterns = h.list(&vec![pattern; 300_000]);
            assert!(h.process().scope.account().peak() < 8 * MB as i64);
            named(h, "binary:matches/2", &[text, patterns]);
        }),
        ("bytes that begin nowhere", |h| {
            let bytes = h.binary(&BYTES[..4_800_000]);
            let bytes = heap::make_sub_binary(h.process(), bytes, 3, 8 * 4_790_000);
            named(h, "erlang:binary_to_term/1", &[bytes]);
        }),
        ("the digits of a number", |h| {
            let number = heap::make_bignum(h.process(), false, &vec![u64::MAX; 20_000]);
            let _held = h.list(&NILS[..470_000]);
            named(h, "erlang:integer_to_binary/2", &[number, Eterm::small(2)]);
        }),
        ("many clauses of a match specification", |h| {
            let var = atom("$1");
            let body = h.list(&[var; 200]);
            let clause = h.tuple(&[var, Eterm::NIL, body]);
            let clauses = h.list(&vec![clause; 4000]);
            named(h, "ets:match_spec_compile/1", &[clauses]);
        }),
        ("the stack of compiled code", |h| {
            let deep = |h: &mut Proc| loop {
                unsafe { crate::exports::beamrt_grow_stack(h.process().ctx_ptr(), 8000) };
            };
            let opts = SpawnOpts { stack_reserve: 64 << 20, ..SpawnOpts::default() };
            spawn_rust(deep, opts, Some(h.process()));
            h.receive_any(None);
        }),
    ];
    // Repeated references to the same binary used to require 20 MB
    // of copies. Now they share a single path in the compiled pattern.
    let (end, most) = ends_after(8 * MB, |h| {
        let pattern = h.binary(&BYTES[..1000]);
        let patterns = h.list(&[pattern; 20_000]);
        named(h, "binary:compile_pattern/1", &[patterns]).expect("shared pattern");
    });
    assert_eq!(end, "{returned,normal}");
    assert!(most < 8 * MB as i64, "{most}");
    let ends: Vec<_> = ways.into_iter().map(|(name, way)| (name, ends_after(8 * MB, way))).collect();
    println!("{ends:?}");
    assert!(ends.iter().all(|(_, (end, most))| end == "memory_exceeded" && *most < 9 * MB as i64), "{ends:?}");
    // The stack, which grows to twice its size at a time, can still be most of the memory.
    assert!(ends.last().unwrap().1.1 > 7 * MB as i64, "{ends:?}");
    // Many small objects are copied once, and no more of them when it is too much. (What they are copied to grows
    // to twice its size at a time.)
    let (end, most) = ends_after(8 * MB, |h| {
        let options = h.list(&[atom("duplicate_bag")]);
        let table = named(h, "ets:new/2", &[atom("lists"), options]).expect("a table");
        let row = h.tuple(&NILS[..100]);
        for _ in 0..5000 {
            named(h, "ets:insert/2", &[table, row]);
        }
        h.yield_now();
        named(h, "ets:slot/2", &[table, Eterm::small(0)]);
    });
    assert!(end == "memory_exceeded" && most < 10 * MB as i64, "{end}, {most}");
    // The zeros in front of a number are not copied.
    let (end, most) = ends_after(8 * MB, |h| {
        let zeros = h.binary(&[0; 5 << 20]);
        assert_eq!(named(h, "binary:decode_unsigned/1", &[zeros]), Some(Eterm::small(0)));
        assert_eq!(named(h, "binary:decode_unsigned/2", &[zeros, atom("little")]), Some(Eterm::small(0)));
        assert!(h.process().scope.account().peak() < 6 * MB as i64);
        // (The work on ten megabytes at once counts as too much for this limit. Here it is about memory.)
        h.yield_now();
        let ones = h.binary(&[1; 1 << 20]);
        assert_eq!(named(h, "binary:decode_unsigned/1", &[ones]), None);
    });
    println!("{end}, {most}");
    assert!(end == "{returned,normal}" && most < 7 * MB as i64, "{end}, {most}");
    // Nor is what is too long for a name.
    let (end, most) = ends_after(8 * MB, |h| {
        let bytes = h.binary(&[0; 5 << 20]);
        assert_eq!(named(h, "erlang:binary_to_atom/2", &[bytes, atom("latin1")]), None);
    });
    println!("{end}, {most}");
    assert!(end == "{returned,normal}" && most < 6 * MB as i64, "{end}, {most}");
    let (end, most) = ends_after(8 * MB, |h| {
        // Of 4.6 MB.
        let text = h.list(const { &[Eterm::small(97); 300_000] });
        assert_eq!(named(h, "erlang:list_to_atom/1", &[text]), None);
        assert_eq!(named(h, "erlang:list_to_existing_atom/1", &[text]), None);
    });
    assert!(end == "{returned,normal}" && most < 5 * MB as i64, "{end}, {most}");
}

/// What there was no room for all of is no answer, also in the turn that is left of the scope.
#[test]
fn what_is_cut_is_no_answer() {
    const CALLS: [&str; 8] = [
        "erlang:iolist_to_binary/1",
        "erlang:iolist_to_iovec/1",
        "erlang:term_to_binary/1",
        "erlang:integer_to_binary/2",
        "unicode:characters_to_binary/1",
        "unicode:characters_to_binary/1",
        "binary:replace/3",
        "re:run/2",
    ];
    // (Told outside: what fails in a scope over its limit is not seen.)
    let cut = Arc::new(Mutex::new(Vec::new()));
    for (i, name) in CALLS.into_iter().enumerate() {
        let (whole, refused) = (Arc::new(Mutex::new(String::new())), Arc::new(AtomicUsize::new(0)));
        // With room for all of it, and then with less and less.
        for left in (0..10).rev().map(|n| n * 12_000) {
            let (cut, refused, whole) = (cut.clone(), refused.clone(), whole.clone());
            ends_after(8 * MB, move |h| {
                let (a, b, long, part) = (h.binary(b"a"), h.binary(b"b"), h.binary(&[b'a'; 100_000]), h.binary(&[b'a'; 400]));
                let text = h.list(&[part; 250]);
                // (Mostly a comment, and before its end it would match nothing but the empty text.)
                let (begins, ends) = (h.binary(b"(?x)#"), h.binary(b"\na"));
                let pattern = h.list(&[begins, text, ends]);
                let letters = h.list(const { &[Eterm::small(0x4e2d); 30_000] });
                let integer = named(h, "erlang:bsl/2", &[Eterm::small(1), Eterm::small(40_000)]).expect("an integer");
                let args: [&[Eterm]; 8] = [&[text], &[text], &[text], &[integer, Eterm::small(2)], &[text], &[letters], &[long, a, b], &[long, pattern]];
                let mut whole = whole.lock().unwrap();
                if whole.is_empty() {
                    *whole = named(h, name, args[i]).expect("an answer").to_string();
                    return;
                }
                let held = crate::account::room() as i64 - left;
                crate::account::other(held);
                // (All in one turn: for a second the scope is not there.)
                h.process().ctx.reds_left = 1 << 30;
                let answer = bif::call_entry(h.process(), builtin(name), args[i]);
                crate::account::other(-held);
                match answer.map(|answer| answer.to_string()) {
                    Ok(answer) if answer != *whole => cut.lock().unwrap().push((name, left, answer.len())),
                    Ok(_) => {}
                    Err(_) => _ = refused.fetch_add(1, Ordering::Relaxed),
                }
            });
        }
        let refused = refused.load(Ordering::Relaxed);
        println!("{name}: {refused} refused, a whole answer of {}", whole.lock().unwrap().len());
        assert!(refused > 0, "{name}");
    }
    let cut = cut.lock().unwrap();
    assert!(cut.is_empty(), "{cut:?}");
}

/// What a process has more of with each call does not grow to twice its size where there is no room for that.
#[test]
fn what_grows_with_each_call_is_refused_before() {
    type Way = (&'static str, fn(&mut Proc));
    let ways: [Way; 5] = [
        ("messages", |h| {
            let me = h.pid();
            h.send(me, Eterm::NIL);
        }),
        ("monitors", |h| {
            let me = h.pid();
            h.monitor(me);
        }),
        ("monitors that are looked for", |h| {
            let me = h.pid();
            let args = [0; 32].map(|_| h.monitor(me));
            named(h, "erlang:demonitor/1", &args[..1]);
        }),
        ("aliases", |h| {
            h.alias(false);
        }),
        ("timers", |h| {
            let me = h.pid();
            named(h, "erlang:send_after/3", &[Eterm::small(1 << 32), me, Eterm::NIL]);
        }),
    ];
    let again = |way: fn(&mut Proc)| {
        ends_after(8 * MB, move |h| {
            for i in 0..1 << 20 {
                way(h);
                if i % 64 == 0 {
                    h.yield_now();
                }
            }
        })
    };
    let ends: Vec<_> = ways.into_iter().map(|(name, way)| (name, again(way))).collect();
    println!("{ends:?}");
    assert!(ends.iter().all(|(_, (end, most))| end == "memory_exceeded" && *most < 9 * MB as i64), "{ends:?}");
}

/// What goes through terms remembers where it is, not all that is to come, however wide they are. Of
/// deep ones it does remember each level, if there is room.
#[test]
fn what_is_still_to_come_of_a_term_needs_room() {
    type Way = (&'static str, fn(&mut Proc));
    /// In each of `depth` more, with `other` behind it or before it.
    fn deep(h: &mut Proc, depth: usize, other: Eterm) -> Eterm {
        (0..depth).fold(other, |term, _| h.tuple(&[term, other]))
    }
    /// Each list begins with another.
    fn deep_text(h: &mut Proc) -> Eterm {
        let tail = h.list(&[Eterm::small(97)]);
        (0..300_000).fold(tail, |list, _| h.cons(list, tail))
    }
    /// The values are not the same in memory as in another.
    fn map(h: &mut Proc, n: i64) -> Eterm {
        let pairs: Vec<_> = (0..n).map(|i| (Eterm::small(i), h.float(1.5))).collect();
        crate::map::from_pairs(h.process(), &pairs)
    }
    let ways: [Way; 20] = [
        ("wide tuples that are equal", |h| {
            let [a, b] = [(); 2].map(|()| {
                let x = h.float(1.5);
                h.tuple(&vec![x; 250_000])
            });
            assert!(term::eq_exact(a, b));
        }),
        ("the order of wide tuples", |h| {
            let [a, b] = [(); 2].map(|()| {
                let x = h.float(1.5);
                h.tuple(&vec![x; 250_000])
            });
            assert!(term::cmp(a, b).is_eq());
        }),
        ("deep tuples", |h| {
            let [a, b] = [(); 2].map(|()| {
                let x = h.float(1.5);
                deep(h, 120_000, x)
            });
            let _ = term::eq_exact(a, b);
        }),
        ("the size of a deep tuple", |h| {
            let t = h.list(&[Eterm::NIL]);
            let t = deep(h, 220_000, t);
            let _ = heap::size_of_term(t);
        }),
        ("the hash of a deep tuple", |h| {
            let t = h.list(&[Eterm::NIL]);
            let t = deep(h, 220_000, t);
            term::hash_term(t, 0);
        }),
        ("the portable hash of a deep tuple", |h| {
            let t = h.list(&[Eterm::NIL]);
            let t = deep(h, 220_000, t);
            named(h, "erlang:phash2/1", &[t]);
        }),
        ("the portable hash of a wide tuple", |h| {
            let t = h.tuple(const { &[Eterm::NIL; 600_000] });
            assert!(named(h, "erlang:phash2/1", &[t]).is_some());
            assert!(named(h, "erlang:phash/2", &[t, Eterm::small(100)]).is_some());
        }),
        ("the portable hash of a map", |h| {
            let map = map(h, 40_000);
            assert!(named(h, "erlang:phash2/1", &[map]).is_some());
        }),
        ("the portable hash of a native record", |h| {
            let field = atom("lists");
            let record = crate::record::make(h.process(), field, field, true, &vec![field; 200_000], const { &[Eterm::NIL; 200_000] });
            assert!(named(h, "erlang:phash2/1", &[record]).is_some());
            named(h, "erlang:phash/2", &[record, Eterm::small(100)]);
        }),
        ("maps", |h| {
            let [a, b] = [(); 2].map(|()| map(h, 20_000));
            assert!(term::eq_exact(a, b));
            let _ = term::cmp(a, b);
        }),
        ("the orders of small maps in keys", |h| {
            let _held = h.list(const { &[Eterm::NIL; 400_000] });
            // With these the table of what was seen has room for all that follow, which have most of their
            // parts in common.
            let mut keys: Vec<_> = (0..3600).map(|i| (h.tuple(&[Eterm::small(i)]), Eterm::NIL)).collect();
            let pairs: Vec<_> = (0..256).map(|i| (Eterm::small(i), Eterm::NIL)).collect();
            let first = crate::map::from_pairs(h.process(), &pairs);
            for i in 0..500 {
                keys.push((crate::map::put(h.process(), first, Eterm::small(0), Eterm::small(i)), Eterm::NIL));
            }
            term::sort_map_entries(&mut keys);
        }),
        ("a map that a match specification makes", |h| {
            let pairs: Vec<_> = (0..32_000).map(|i| (Eterm::small(i), Eterm::NIL)).collect();
            let made = crate::map::from_pairs(h.process(), &pairs);
            drop(pairs);
            let table = named(h, "ets:new/2", &[atom("lists"), Eterm::NIL]).expect("a table");
            let row = h.tuple(&[Eterm::NIL]);
            named(h, "ets:insert/2", &[table, row]);
            let body = h.list(&[made]);
            let clause = h.tuple(&[atom("_"), Eterm::NIL, body]);
            let spec = h.list(&[clause]);
            let _held = h.list(const { &[Eterm::NIL; 150_000] });
            named(h, "ets:select/2", &[table, spec]);
        }),
        ("the tails of a deep list", |h| {
            let text = deep_text(h);
            named(h, "erlang:iolist_to_binary/1", &[text]);
        }),
        ("the tails of deep text", |h| {
            let text = deep_text(h);
            named(h, "unicode:characters_to_binary/2", &[text, atom("utf8")]);
        }),
        ("the tails of deep text that ends badly", |h| {
            let text = deep_text(h);
            let bad = h.list(&[text, Eterm::small(-1)]);
            named(h, "unicode:characters_to_list/2", &[bad, atom("utf8")]);
        }),
        ("the tails of deep data that is summed up", |h| {
            let text = deep_text(h);
            named(h, "erlang:md5/1", &[text]);
        }),
        ("the size of a deep list", |h| {
            let text = deep_text(h);
            named(h, "erlang:iolist_size/1", &[text]);
        }),
        ("the levels of a term that is decoded", |h| {
            let mut bytes = vec![131];
            bytes.extend([104, 1].repeat(300_000));
            bytes.push(106);
            let bytes = h.binary(&bytes);
            named(h, "erlang:binary_to_term/1", &[bytes]);
        }),
        ("a wide match specification", |h| {
            let var = atom("$1");
            let wide = h.tuple(&vec![var; 250_000]);
            let (body, guards) = (h.list(&[var]), Eterm::NIL);
            let clause = h.tuple(&[wide, guards, body]);
            let spec = h.list(&[clause]);
            named(h, "ets:match_spec_compile/1", &[spec]);
        }),
        ("groups that are captured", |h| {
            let (text, groups) = (h.binary(b"a"), h.list(const { &[Eterm::small(0); 130_000] }));
            let capture = h.tuple(&[atom("capture"), groups]);
            let options = h.list(&[capture]);
            named(h, "re:run/3", &[text, text, options]);
        }),
    ];
    let ends: Vec<_> = ways.into_iter().map(|(name, way)| (name, ends_after(8 * MB, way))).collect();
    println!("{ends:?}");
    let fine = |end: &str| end == "memory_exceeded" || end.starts_with("{returned,");
    assert!(ends.iter().all(|(_, (end, most))| fine(end) && *most < 9 * MB as i64), "{ends:?}");
}

/// A product or a quotient that is calculated at once, as in a match specification, does not take long, however
/// much memory the scope may use.
#[test]
fn what_is_calculated_at_once_does_not_take_long() {
    let ways: [fn(&mut Proc, Eterm, Eterm) -> BifResult; 3] = [
        |h, x, _| bif::mul(h.process(), x, x),
        |h, x, y| bif::int_div(h.process(), x, y),
        |h, x, y| bif::rem(h.process(), x, y),
    ];
    for way in ways {
        let (end, _) = ends_after(1 << 30, move |h| {
            let [x, y] = [30_000, 15_000].map(|limbs| heap::make_bignum(h.process(), false, &vec![u64::MAX / 3; limbs]));
            _ = way(h, x, y);
        });
        assert_eq!(end, "memory_exceeded");
    }
}

/// What is sent to another scope is the sender's until it is received: that it is encoded, and that it is
/// made there, is not begun without room for it.
#[test]
fn what_goes_to_another_scope_needs_room_here() {
    type Way = fn(&mut Proc, Eterm, Eterm);
    let ways: [Way; 3] = [
        |h, to, message| h.send(to, message),
        |h, to, message| assert!(named(h, "erlang:send_after/3", &[Eterm::small(0), to, message]).is_some()),
        // By then all processes of the scope wait.
        |h, to, message| assert!(named(h, "erlang:send_after/3", &[Eterm::small(300), to, message]).is_some()),
    ];
    for way in ways {
        owner(move |h| {
            let idle = |h: &mut Proc| _ = h.receive_any(None);
            let to = crate::scheduler::spawn_rust(idle, Default::default(), Some(h.process()));
            let entry = body(move |h| {
                // There is room for this and another, not for a third.
                let message = h.binary(&vec![0; 7 << 19]);
                way(h, to, message);
                h.receive_any(None);
            });
            let (s, scope) = started(h, 8 * MB, entry, Eterm::NIL);
            let end = super::runner::tests::outcome(h, &s, &scope);
            let most = scope.account().peak();
            assert!(end == "memory_exceeded" && most < 9 * MB as i64, "{end}, {most}");
            h.send(to, Eterm::NIL);
        });
    }
}

/// Bytes that are appended to a buffer need room only where the buffer has to grow.
#[test]
fn a_buffer_that_is_large_enough_needs_no_room() {
    const BYTES: &[u8] = &[1; 1 << 20];
    let (end, most) = ends_after(8 * MB, |h| {
        let [long, short, more] = [600 << 10, 32 << 10, 1 << 20].map(|len| {
            heap::make_refc_binary(h.process(), crate::binary::RcBinary::from_static(&BYTES[..len]), len)
        });
        let account = h.process().scope.account();
        // What was asked for at once is there at once: three parts do not double it twice.
        let mut parts: Vec<u8> = Vec::with_capacity(64 << 10);
        assert!(crate::scope::grow(&mut parts, 192 << 10));
        assert_eq!(parts.capacity(), 192 << 10);
        let mut out = Vec::with_capacity(1 << 20);
        let _rest = vec![0u8; account.room() - (128 << 10)];
        assert!(crate::binary::flatten_iolist(long, &mut out).is_ok());
        assert!(crate::binary::flatten_iolist(short, &mut out).is_ok());
        assert_eq!((out.len(), account.is_over()), (632 << 10, false));
        assert!(crate::binary::flatten_iolist(more, &mut out).is_err());
        assert_eq!((out.capacity(), account.is_over()), (1 << 20, true));
    });
    assert!(end == "memory_exceeded" && most <= 8 * MB as i64, "{end}, {most}");
}

/// A scope that puts its clock forward does so for itself.
#[test]
fn the_clock_of_a_scope_is_its_own() {
    fn megaseconds(h: &mut Proc) -> i64 {
        named(h, "erlang:now/0", &[]).expect("the time").tuple_elems()[0].small_value()
    }
    let outcome = ends(MB, |h| {
        h.process().scope.last_now.store(9_000_000_000_000_000, Ordering::Relaxed);
        assert_eq!(megaseconds(h), 9000);
    });
    assert_eq!(outcome, "{returned,normal}");
    owner(|h| assert!(megaseconds(h) < 9000));
}

/// The parts of a template are not more memory than the template is.
#[test]
fn a_template_is_read_in_place() {
    let replace = builtin("re:replace/4");
    let (end, most) = ends_after(16 * MB, |h| {
        let subject = heap::make_binary(h.process(), b"abc");
        let pattern = heap::make_binary(h.process(), b"b");
        let template = heap::make_binary(h.process(), &b"&\\g{1}".repeat(1 << 18));
        let template = h.push_root(template);
        let template = h.root(template);
        let options = h.list(&[]);
        let made = call(h, replace, &[subject, pattern, template, options]).ok();
        assert!(made.is_some());
    });
    assert!(end.starts_with("{returned,") && most <= 8 * MB as i64, "{end}, {most}");
}

/// The pages of a stack that grew are there, and paid for, as long as the process has it.
#[test]
#[cfg(target_os = "linux")]
fn a_process_that_ends_gives_the_pages_of_its_stack_back() {
    use crate::scheduler::{spawn_rust, SpawnOpts};
    use crate::sys::memory::resident_pages;
    const DEEP: usize = 256 << 10;
    #[inline(never)]
    fn deep() -> usize {
        let used = std::hint::black_box([1u8; DEEP]);
        used.iter().map(|&b| usize::from(b)).sum()
    }
    owner(|h| {
        let entry = body(|h| {
            let scope = h.process().scope;
            let account = scope.account();
            for _ in 0..16 {
                let (tell, told) = std::sync::mpsc::channel();
                let before = account.used();
                let deep = move |h: &mut Proc| {
                    let p = h.process();
                    let (lo, hi) = (p.stack_lo(), p.stack_hi());
                    // (Compiled code asks for it.)
                    crate::exports::lower_stack_limit(p, hi - 2 * DEEP);
                    assert_eq!(deep(), DEEP);
                    assert!(p.scope.account().used() >= before + 2 * DEEP as i64);
                    tell.send((lo, hi)).unwrap();
                };
                // Of a size that no other test uses: nobody else gets it afterwards.
                let opts = SpawnOpts { stack_reserve: 4 << 20, ..SpawnOpts::default() };
                let child = spawn_rust(deep, opts, Some(h.process()));
                h.monitor(child);
                h.receive_any(None);
                let (lo, hi) = told.recv().unwrap();
                while resident_pages(lo, hi) != 0 {
                    h.yield_now();
                }
            }
        });
        let (s, scope) = started(h, 64 * MB, entry, Eterm::NIL);
        assert_eq!(super::runner::tests::outcome(h, &s, &scope), "{returned,normal}");
    });
}

/// What fits where a process has free memory already needs no room.
#[test]
fn what_fits_the_heap_needs_no_room() {
    const NILS: &[Eterm] = &[Eterm::NIL; 50_000];
    let set = builtin("erlang:setelement/3");
    let (end, most) = ends_after(32 * MB, |h| {
        let (list, tuple) = (h.list(NILS), h.tuple(&NILS[..20_000]));
        let (list, tuple) = (h.push_root(list), h.push_root(tuple));
        crate::gc::collect(h.process(), 300_000, false);
        let (list, tuple) = (h.root(list), h.root(tuple));
        let scope = super::current();
        let account = scope.account();
        let _rest = vec![0u8; account.room() - (64 << 10)];
        let held = || {
            let (_, count, table) = account.live_allocations();
            (account.used() - table as i64, count)
        };
        let before = held();
        let (free, ending) = (h.process().free_words(), scope.is_ending());
        assert!(free > 6 * NILS.len() && !ending, "{free} words free, ending: {ending}, held {before:?}");
        let copy = heap::copy_term(list, h.process());
        assert_eq!(copy.proper_list_len(), Some(NILS.len()));
        // As for a process that is spawned.
        let live = h.process().live_x;
        crate::scheduler::copy_args(h.process(), &[list]);
        assert_eq!(h.x(0).proper_list_len(), Some(NILS.len()));
        h.process().live_x = live;
        let changed = call(h, set, &[Eterm::small(1), tuple, Eterm::TRUE]).expect("a tuple");
        assert_eq!((changed.arity(), changed.tuple_elems()[0]), (20_000, Eterm::TRUE));
        // (Only the table that lists the account's allocations may have grown.)
        assert_eq!((held(), account.is_over()), (before, false));
        // And what does not fit is refused.
        while h.process().free_words() >= 2 * NILS.len() {
            heap::copy_term(list, h.process());
        }
        assert!(!account.is_over());
        assert_eq!(heap::copy_term(list, h.process()), Eterm::NIL);
        assert!(account.is_over());
    });
    assert!(end == "memory_exceeded" && most <= 32 * MB as i64, "{end}, {most}");
}

/// Pages this process has in memory, and its mappings.
#[cfg(target_os = "linux")]
fn mapped() -> (i64, usize) {
    let statm = std::fs::read_to_string("/proc/self/statm").unwrap();
    let pages: i64 = statm.split(' ').nth(1).unwrap().parse().unwrap();
    let page = crate::sys::memory::binary_carriers().page() as i64;
    (pages * page, std::fs::read_to_string("/proc/self/maps").unwrap().lines().count())
}

/// One small block keeps the slab or the carrier it lies in. A scope that keeps one in each is
/// charged for all it makes the instance keep, and leaves nothing behind.
#[test]
#[cfg(all(target_os = "linux", target_env = "gnu"))]
fn a_scope_pays_for_the_containers_its_blocks_keep() {
    use crate::binary::RcBinary;
    use crate::heap::Block;
    if !alone("hostile::a_scope_pays_for_the_containers_its_blocks_keep") {
        return;
    }
    /// Memory that the instance keeps for everybody, whatever a scope does: pools, spare carriers.
    const FIXED: i64 = 8 << 20;
    struct Binary(*mut RcBinary);
    unsafe impl Send for Binary {}
    impl Drop for Binary {
        fn drop(&mut self) {
            // SAFETY: the one reference.
            unsafe { RcBinary::dec(self.0) };
        }
    }
    fn binary(pages: usize) -> Binary {
        let len = pages * crate::sys::memory::binary_carriers().page();
        let binary = RcBinary::try_alloc_inline_uninit(len).unwrap();
        // SAFETY: a new binary of `len` bytes.
        unsafe { (*binary).data().write_bytes(1, len) };
        Binary(binary)
    }
    fn block(words: usize) -> Block {
        let block = Block::new(words);
        // SAFETY: a new block of as many words.
        unsafe { block.start().write_bytes(1, block.words()) };
        block
    }
    /// Tells what is there after each step; whether the scope may go on.
    type Look<'a> = &'a dyn Fn(&mut Proc, &str) -> bool;
    fn hostile(h: &mut Proc, look: Look) {
        let mut kept = (Vec::new(), Vec::new());
        // Each round fills 24 MB, and keeps a page of each 128. What a round needs does not fit
        // where the last one was.
        for pages in [31, 63, 127] {
            let mut gone = Vec::new();
            for _ in 0..(24 << 20) / (4096 * (pages + 1)) {
                gone.push(binary(pages));
                kept.0.push(binary(1));
            }
            drop(gone);
            if !look(h, &format!("runs of {pages} pages")) {
                return;
            }
        }
        for words in [4, 8, 12, 16, 20, 24, 32, 48, 64, 96, 128, 192, 256, 233, 377, 610, 987, 1597] {
            let blocks: Vec<_> = (0..(24 << 20) / (8 * words)).map(|_| block(words)).collect();
            let each = (60 << 10) / (8 * words);
            kept.1.extend(blocks.into_iter().enumerate().filter(|(i, _)| i % each == 0).map(|(_, block)| block));
            if !look(h, &format!("blocks of {words} words")) {
                return;
            }
        }
    }
    // What the runtime itself takes for the first scope is there from now on.
    ends(64 * MB, |h| hostile(h, &|h, _| !h.process().scope.account().is_over()));
    let first = mapped();
    for limit in [1024, 64] {
        let before = mapped();
        let (outcome, peak) = ends_after(limit * MB, move |h| {
            hostile(h, &|h, step| {
                let account = h.process().scope.account();
                let (memory, mappings) = mapped();
                let (memory, mappings) = (memory - before.0, mappings as i64 - before.1 as i64);
                let (used, containers) = (account.used(), account.storage().unwrap().census());
                println!("limit {limit} MB, {step}: charged {used}, resident {memory}, mappings {mappings}, (slabs, carriers) {containers:?}");
                assert!(memory <= used + FIXED, "{step}: resident {memory}, charged {used}");
                assert!((containers.1 as i64 - 1) << 19 <= used, "{step}: {containers:?}, charged {used}");
                assert!(mappings <= (used >> 19) + 64, "{step}: {mappings} mappings, charged {used}");
                !account.is_over()
            });
        });
        let after = mapped();
        println!("limit {limit} MB: {outcome}, peak {peak}, left {} bytes, {} mappings", after.0 - first.0, after.1 as i64 - first.1 as i64);
        assert_eq!(outcome, if limit == 64 { "memory_exceeded" } else { "{returned,normal}" });
        assert!(after.0 - first.0 <= FIXED && after.1 <= first.1 + 64, "{first:?}, {after:?}");
    }
}

/// A scope that makes little pays for little: a page or a few for each size.
#[test]
#[cfg(all(not(target_arch = "wasm32"), not(miri)))]
fn a_small_scope_does_not_pay_for_whole_containers() {
    let (outcome, peak) = ends_after(MB, |h| {
        let sizes = [4, 8, 12, 16, 20, 24, 32, 48, 64, 96, 128, 192, 256, 233, 377, 610, 987, 1597, 2584, 4181, 6765, 10946];
        let blocks = sizes.map(heap::Block::new);
        drop(blocks);
        h.binary(&[0; 20_000]);
    });
    println!("{outcome}, {peak}");
    assert_eq!(outcome, "{returned,normal}");
}

/// A copy has the same term as many times as it is named: in the places of one, or among many.
#[test]
fn copies_of_one_term_take_no_more_than_there_is_room_for() {
    type Way = (&'static str, fn(&mut Proc));
    // 16 KB that name one number of 64 KB in every place.
    fn wide(h: &mut Proc) -> Eterm {
        let number = heap::make_bignum(h.process(), false, &[u64::MAX; 1 << 13]);
        h.tuple(&[number; 2000])
    }
    // 2 KB, less than what is counted by itself.
    fn narrow(h: &mut Proc) -> Eterm {
        h.tuple(&[Eterm::small(1); 250])
    }
    fn table(h: &mut Proc, kind: &str) -> Eterm {
        let options = h.list(&[atom(kind)]);
        named(h, "ets:new/2", &[atom("lists"), options]).expect("a table")
    }
    /// All of `length` characters, over and over.
    fn capture(h: &mut Proc, length: usize, kind: &str) {
        let (text, pattern) = (h.list(&vec![Eterm::small(97); length]), h.binary(b"a+"));
        let groups = h.list(&vec![Eterm::small(0); 40_000]);
        let capture = h.tuple(&[atom("capture"), groups, atom(kind)]);
        let options = h.list(&[capture]);
        named(h, "re:run/3", &[text, pattern, options]);
    }
    extern "C" fn never(_: *mut crate::process::ProcessCtx) -> u64 {
        0
    }
    /// Objects with keys of their own, or 250 to a key, that all have one number of 2 KB.
    fn objects(h: &mut Proc, kind: &str, keys: i64) {
        let (table, term) = (table(h, kind), heap::make_bignum(h.process(), false, &[u64::MAX; 250]));
        let objects: Vec<_> = (0..50_000).map(|i| h.tuple(&[Eterm::small(i % keys), term])).collect();
        let objects = h.list(&objects);
        named(h, "ets:insert/2", &[table, objects]);
    }
    let ways: [Way; 10] = [
        ("a message", |h| {
            let term = wide(h);
            h.send(h.pid(), term);
        }),
        ("the end of a list", |h| {
            let term = wide(h);
            let list = heap::make_list_with_tail(h.process(), &[Eterm::NIL; 3], term);
            h.send(h.pid(), list);
        }),
        ("an object", |h| {
            let (table, term) = (table(h, "set"), wide(h));
            named(h, "ets:insert/2", &[table, term]);
        }),
        ("objects in order", |h| objects(h, "ordered_set", 50_000)),
        ("objects in a bag", |h| objects(h, "duplicate_bag", 200)),
        ("a persistent term", |h| {
            let term = wide(h);
            named(h, "persistent_term:put/2", &[term, term]);
        }),
        ("many items", |h| {
            let term = narrow(h);
            h.process().dict.put(Eterm::NIL, term);
            let item = h.tuple(&[atom("dictionary"), Eterm::NIL]);
            let items = h.list(&vec![item; 40_000]);
            named(h, "erlang:process_info/2", &[h.pid(), items]);
        }),
        ("captures as text", |h| capture(h, 250, "list")),
        ("captures as binaries", |h| capture(h, 4000, "binary")),
        ("arguments", |h| {
            let term = h.tuple(&vec![Eterm::small(1); 100_000]);
            crate::scheduler::spawn_compiled(never as *const () as usize, &[term; 255], Default::default(), Some(h.process()));
        }),
    ];
    let ends: Vec<_> = ways.into_iter().map(|(name, way)| (name, ends_after(8 * MB, way))).collect();
    println!("{ends:?}");
    assert!(ends.iter().all(|(_, (end, most))| end == "memory_exceeded" && *most < 24 * MB as i64), "{ends:?}");
    // An element that is replaced many times is there once.
    let (end, most) = ends_after(8 * MB, |h| {
        let (table, term) = (table(h, "set"), narrow(h));
        let object = h.tuple(&[Eterm::NIL; 2]);
        named(h, "ets:insert/2", &[table, object]).expect("an object");
        let update = h.tuple(&[Eterm::small(2), term]);
        let updates = h.list(&vec![update; 40_000]);
        assert_eq!(named(h, "ets:update_element/3", &[table, Eterm::NIL, updates]), Some(Eterm::TRUE));
        let found = named(h, "ets:lookup_element/3", &[table, Eterm::NIL, Eterm::small(2)]).expect("an element");
        assert!(crate::term::eq_exact(found, term));
    });
    println!("{end}, {most}");
    assert!(end == "{returned,normal}" && most < 8 * MB as i64, "{end}, {most}");
}

/// What is named many times in the options is not gone through as often, which would take minutes. ([`ends`]
/// waits for one.)
#[test]
fn an_option_given_many_times_is_looked_at_once() {
    type Way = (&'static str, fn(&mut Proc));
    let ways: [Way; 2] = [
        ("places", |h| {
            let places = h.list(&vec![Eterm::small(0); 50_000]);
            let option = h.tuple(&[atom("insert_replaced"), places]);
            let last = h.tuple(&[atom("insert_replaced"), Eterm::small(1)]);
            let mut options = vec![option; 200_000];
            options.push(last);
            let options = h.list(&options);
            let (bytes, twice) = (h.binary(b"a"), h.binary(b"aa"));
            let replaced = named(h, "binary:replace/4", &[bytes, bytes, bytes, options]).expect("the last one is used");
            assert!(crate::term::eq_exact(replaced, twice));
        }),
        ("names", |h| {
            let (name, text, other) = (h.binary(&vec![b'a'; 3 << 20]), h.binary(b"a"), h.binary(b"b"));
            let names = h.list(&vec![name; 1_500_000]);
            let capture = h.tuple(&[atom("capture"), names]);
            let options = h.list(&[capture]);
            assert_eq!(named(h, "re:run/3", &[text, other, options]), Some(atom("nomatch")));
        }),
    ];
    for (name, way) in ways {
        println!("{name}");
        assert_eq!(ends(512 * MB, way), "{returned,normal}", "{name}");
    }
    // A name that has to be put together first is, each time, but not beyond what one call may go through.
    let outcome = ends(64 * MB, |h| {
        let (name, text, other) = (h.list(&vec![Eterm::small(97); 100_000]), h.binary(b"a"), h.binary(b"b"));
        let names = h.list(&vec![name; 1_000_000]);
        let capture = h.tuple(&[atom("capture"), names]);
        let options = h.list(&[capture]);
        named(h, "re:run/3", &[text, other, options]);
    });
    assert_eq!(outcome, "memory_exceeded");
}

/// Text is read a part at a time, each of which counts as work.
#[test]
fn reading_a_long_number_is_work() {
    let outcome = ends(256 * MB, |h| {
        let text = h.list(&vec![Eterm::small(i64::from(b'0')); 1 << 20]);
        for (name, args) in [
            ("string:list_to_float/1", vec![text]),
            ("erts_internal:list_to_integer/2", vec![text, Eterm::small(10)]),
        ] {
            h.process().ctx.reds_left = 4000;
            let _ = bif::call_entry(h.process(), builtin(name), &args);
            assert!(h.process().ctx.reds_left < 4000 - (1 << 20) / 100, "{name}");
            h.process().ctx.reds_left = 4000;
        }
    });
    assert_eq!(outcome, "{returned,normal}");
}

/// What is compared or hashed for each element is counted each time, also where neither the container nor the
/// element is large by itself.
#[test]
fn a_term_named_in_many_places_is_compared_and_hashed_as_often() {
    /// What it is, the bytes it goes through, and whether it told what it should.
    type Work<'a> = (&'static str, usize, &'a dyn Fn(&mut Proc) -> bool);
    const MANY: usize = 64;
    const LENGTH: usize = 16 << 10;
    let outcome = ends(256 * MB, |h| {
        let [a, b] = [(); 2].map(|()| {
            let bytes = h.binary(&[0; LENGTH]);
            let inner = h.tuple(&[bytes; MANY]);
            h.tuple(&[inner; MANY])
        });
        for i in 0..MANY as i64 {
            h.process().dict.put(Eterm::small(i), a.tuple_elems()[0]);
        }
        // What is compared for each object that a key of a bag has.
        let [stored, given] = [(); 2].map(|()| {
            let bytes = h.binary(&[0; 1024]);
            h.tuple(&[bytes; 8])
        });
        let options = h.list(&[atom("bag")]);
        let bag = named(h, "ets:new/2", &[atom("lists"), options]).expect("a table");
        let object = |h: &mut Proc, inner, i| h.tuple(&[Eterm::NIL, inner, inner, inner, inner, inner, inner, Eterm::small(i)]);
        for i in 0..MANY as i64 {
            let object = object(h, stored, i);
            named(h, "ets:insert/2", &[bag, object]).expect("an object");
        }
        let last = object(h, given, MANY as i64 - 1);
        let works: [Work; 6] = [
            ("bag", MANY * 6 * 8 * 1024, &|h| named(h, "ets:insert/2", &[bag, last]) == Some(Eterm::TRUE)),
            ("=:=", MANY * MANY * LENGTH, &|_| crate::term::eq_exact(a, b)),
            ("==", MANY * MANY * LENGTH, &|_| crate::term::eq(a, b)),
            ("order", MANY * MANY * LENGTH, &|_| crate::term::cmp(a, b).is_eq()),
            ("hash", MANY * LENGTH, &|_| crate::term::hash_term(a.tuple_elems()[0], 0) == crate::term::hash_term(b.tuple_elems()[0], 0)),
            ("keys", MANY * MANY * LENGTH, &|h| {
                named(h, "erlang:get_keys/1", &[b.tuple_elems()[0]]).is_some_and(|keys| keys.proper_list_len() == Some(MANY))
            }),
        ];
        for (name, bytes, work) in works {
            h.process().ctx.reds_left = 4000;
            assert!(work(h), "{name}");
            // 64 bytes are a word, of which there are 64 to a reduction.
            assert!(h.process().ctx.reds_left < 4000 - (bytes / 64 / 64) as i64 * 9 / 10, "{name}");
        }
        h.process().ctx.reds_left = 4000;
        // A builtin that gives up its turn does so by what it hashed, not by how many elements it came to.
        let (text, bytes) = (h.list(&vec![Eterm::small(97); 10_000]), h.binary(&[0; 10_000]));
        let number = heap::make_bignum(h.process(), false, &[u64::MAX; 1250]);
        for (name, legacy) in [("erlang:phash2/1", false), ("erlang:phash/2", true)] {
            for element in [text, bytes, number] {
                let list = h.list(&[element; 1000]);
                let args = [list, Eterm::small(1 << 27)];
                let args = if legacy { &args[..] } else { &args[..1] };
                let mut turns = 1;
                h.process().ctx.reds_left = 4000;
                let result = loop {
                    match bif::call_entry(h.process(), builtin(name), args) {
                        Err(e) if e.is_trap() => {}
                        result => break result,
                    }
                    assert!(h.process().ctx.reds_left > -100, "{name}");
                    h.process().ctx.reds_left = 4000;
                    turns += 1;
                };
                assert!(result.is_ok(), "{name}");
                // 10 MB, 256 bytes to a reduction.
                assert!((9..=12).contains(&turns), "{name}: {turns}");
            }
        }
    });
    assert_eq!(outcome, "{returned,normal}");
}

/// What a builtin reads or makes at once counts, whatever becomes of it.
#[test]
fn what_is_read_or_made_at_once_is_work() {
    const LONG: usize = 1 << 20;
    let outcome = ends(256 * MB, |h| {
        let [digits, same] = [(); 2].map(|()| h.binary(&vec![b'1'; LONG]));
        let text = h.list(&vec![Eterm::small(97); LONG]);
        let field = atom("lists");
        let record = crate::record::make(h.process(), field, field, true, &vec![field; LONG / 8], &vec![Eterm::NIL; LONG / 8]);
        let map = crate::map::from_pairs(h.process(), &[(digits, Eterm::NIL)]);
        let mut power = vec![0; LONG / 32];
        power.push(1);
        let power = heap::make_bignum(h.process(), false, &power);
        let next = heap::make_bignum(h.process(), true, &vec![u64::MAX; LONG / 32]);
        // The words that each goes through at least.
        for (name, args, words) in [
            ("erlang:binary_to_float/1", vec![digits], LONG / 64),
            ("erlang:binary_to_atom/2", vec![digits, atom("utf8")], LONG / 64),
            ("erlang:binary_to_atom/2", vec![digits, atom("latin1")], LONG / 64),
            ("erlang:list_to_binary/1", vec![text], LONG / 8),
            ("erlang:list_to_float/1", vec![text], LONG / 8),
            ("records:get_field_names/1", vec![record], LONG / 8),
            ("erlang:phash2/1", vec![record], LONG / 8),
            ("erlang:map_get/2", vec![same, map], LONG / 64),
            // Of the first, 1 is left.
            ("erlang:+/2", vec![power, next], LONG / 32),
            ("erlang:*/2", vec![power, Eterm::small(3)], LONG / 32),
        ] {
            // The second time, its buffers are there already.
            for _ in 0..2 {
                h.process().ctx.reds_left = 4000;
                let _ = bif::call_entry(h.process(), builtin(name), &args);
                h.process().trap = None;
            }
            assert!(h.process().ctx.reds_left < 4000 - (words / 64) as i64 * 9 / 10, "{name} {}", h.process().ctx.reds_left);
        }
        h.process().ctx.reds_left = 4000;
    });
    assert_eq!(outcome, "{returned,normal}");
}

/// Messages of others, which are not the scope's to pay, are not gone through beyond its limit either.
#[test]
fn a_list_of_messages_ends_with_the_scope() {
    const MANY: usize = 200_000;
    owner(|h| {
        let entry = body(|h| {
            while h.process().mbox.len() < MANY {
                h.yield_now();
                crate::scheduler::fetch_signals(h.process());
            }
            named(h, "erlang:process_info/2", &[h.pid(), atom("messages")]);
            h.yield_now();
        });
        let (s, scope) = started(h, MB, entry, Eterm::NIL);
        for _ in 0..MANY {
            h.send(s.entry, Eterm::OK);
        }
        assert_eq!(super::runner::tests::outcome(h, &s, &scope), "memory_exceeded");
        // Not the 7 MB of all of them.
        assert!(scope.account().peak() < 4 * MB as i64, "{}", scope.account().peak());
    });
}

/// What is gone through again for each item of a list or each field is counted each time.
#[test]
fn what_is_gone_through_many_times_is_work() {
    const MANY: usize = 1000;
    let outcome = ends(256 * MB, |h| {
        let fields: Vec<_> = (0..MANY).map(|i| Eterm::from_atom(crate::atom::try_intern(&format!("field{i}")).unwrap())).collect();
        for (i, name) in fields.iter().enumerate() {
            h.process().scope.names.lock().unwrap().insert(name.atom_id(), Eterm::from_pid((1 << 27) + i as u64));
            h.alias(false);
            h.send(h.pid(), Eterm::NIL);
        }
        crate::scheduler::fetch_signals(h.process());
        let record = crate::record::make(h.process(), fields[0], fields[0], true, &fields, &fields);
        let updates: Vec<_> = fields.iter().map(|&field| (field, Eterm::NIL)).collect();
        let updates = crate::map::from_pairs(h.process(), &updates);
        let mut calls = vec![("records:update/4", vec![record, fields[0], fields[0], updates])];
        for item in ["registered_name", "priority_messages", "memory"] {
            let items = h.list(&vec![atom(item); MANY]);
            calls.push(("erlang:process_info/2", vec![h.pid(), items]));
        }
        for (i, (name, args)) in calls.iter().enumerate() {
            h.process().ctx.reds_left = 4000;
            assert!(bif::call_entry(h.process(), builtin(name), args).is_ok());
            // Half of them are gone through, at 64 words a reduction.
            assert!(h.process().ctx.reds_left < 4000 - (MANY * MANY / 2 / 64) as i64 * 9 / 10, "{name} {i}");
            h.process().ctx.reds_left = 4000;
        }
    });
    assert_eq!(outcome, "{returned,normal}");
}

/// Matches `object` with a specification of one clause: what it gives, `None` where the guards fail.
fn matched(h: &mut Proc, object: Eterm, guards: &[Eterm], body: Eterm) -> Option<Eterm> {
    let (guards, body) = (h.list(guards), h.list(&[body]));
    let clause = h.tuple(&[atom("_"), guards, body]);
    let spec = crate::ets::ms::MatchSpec::compile(h.list(&[clause]).0).expect("a match specification");
    let mut out = crate::nif::heap::Heap::new();
    let result = spec.run(object.0, &mut out)?;
    Some(heap::copy_term(Eterm(result), h.process()))
}

/// What match specifications make stays until all is done, also of numbers and lists too small to ask for each.
#[test]
fn what_match_specifications_make_ends_with_the_scope() {
    type Way = (&'static str, usize, usize, &'static [&'static str]);
    /// `limbs` in each number, `times` of what it is called with.
    const WAYS: [Way; 4] = [
        ("wide", 60_000, 200, &["bnot", "abs", "-", "+", "band", "bor", "bxor", "bsl", "bsr"]),
        ("narrow", 250, 10_000, &["bnot", "abs", "-", "+", "*", "div", "band", "bor", "bxor", "bsl", "bsr"]),
        ("from nothing", 0, 200, &["bsl"]),
        ("variables", 0, 10_000, &["$$"]),
    ];
    for (size, limbs, times, names) in WAYS {
        for name in names {
            let (end, most) = ends_after(8 * MB, move |h| {
                let number = heap::make_bignum(h.process(), true, &vec![u64::MAX; limbs]);
                let (object, one, width) = (atom("$1"), Eterm::small(1), Eterm::small(64 * 60_000));
                let call = match *name {
                    "$$" => atom(name),
                    "bnot" | "abs" => h.tuple(&[atom(name), object]),
                    "band" => h.tuple(&[atom(name), object, object]),
                    "bsl" if limbs == 0 => h.tuple(&[atom(name), one, width]),
                    _ => h.tuple(&[atom(name), object, one]),
                };
                let (pattern, object) = match *name {
                    "$$" => {
                        let names: Vec<_> = (1..=250).map(|i| atom(&format!("${i}"))).collect();
                        (h.tuple(&names), h.tuple(&[Eterm::NIL; 250]))
                    }
                    _ => (h.tuple(&[object]), h.tuple(&[number])),
                };
                let (guards, body) = (Eterm::NIL, h.list(&vec![call; times]));
                let clause = h.tuple(&[pattern, guards, body]);
                let spec = crate::ets::ms::MatchSpec::compile(h.list(&[clause]).0).expect("a match specification");
                spec.run(object.0, &mut crate::nif::heap::Heap::new());
            });
            assert!(end == "memory_exceeded" && most < 9 * MB as i64, "{size} {name}: {end}, {most}");
        }
    }
}

/// What compares terms again and again, each time with much to go through, ends soon after the scope is stopped.
#[test]
fn comparisons_end_when_the_scope_is_stopped() {
    type Way = (&'static str, fn(&mut Proc) -> Box<dyn FnOnce(&mut Proc)>);
    /// Terms of few words in memory, which begin with the same. In it no byte begins at a bit of its own.
    fn terms(h: &mut Proc, n: i64, last: fn(i64) -> i64) -> Vec<Eterm> {
        let bytes = h.binary(&[0; 1001]);
        (0..n)
            .map(|i| {
                let bits = heap::make_sub_binary(h.process(), bytes, 1, 7999);
                let inner = h.tuple(&[bits; 8]);
                let mut parts = [inner; 8];
                parts[7] = Eterm::small(last(i));
                h.tuple(&parts)
            })
            .collect()
    }
    fn once(name: &'static str, args: Vec<Eterm>) -> Box<dyn FnOnce(&mut Proc)> {
        Box::new(move |h| {
            let _ = bif::call_entry(h.process(), builtin(name), &args);
        })
    }
    let ways: [Way; 8] = [
        ("a sort", |h| {
            // The last merge goes through all of them.
            let mut keys = terms(h, 8192, |i| i % 4096 * 2 + i / 4096);
            Box::new(move |_| term::sort_by_term(&mut keys, |key| key, true))
        }),
        ("keys of a specification", |h| {
            let keys = terms(h, 8192, |_| 0).iter().map(|key| key.0).collect();
            Box::new(move |_| drop(crate::ets::in_order(keys)))
        }),
        ("short keys of a tree", |h| {
            let key = |i: u64| {
                let mut bytes = [0; 129];
                bytes[120..128].copy_from_slice(&i.to_be_bytes());
                let bytes = h.binary(&bytes);
                term::ExactKey(heap::make_sub_binary(h.process(), bytes, 1, 1024))
            };
            let keys: Vec<_> = (0..16384).map(key).collect();
            Box::new(move |_| {
                let mut tree = std::collections::BTreeSet::new();
                keys.into_iter().for_each(|key| _ = tree.insert(key));
            })
        }),
        ("keys of a map", |h| {
            let pairs: Vec<_> = terms(h, 8192, |_| 0).iter().map(|&key| (key, key)).collect();
            Box::new(move |h| {
                crate::map::from_pairs(h.process(), &pairs);
            })
        }),
        ("a member", |h| {
            let (list, given) = (terms(h, 8192, |_| 0), terms(h, 1, |_| 1));
            once("lists:member/2", vec![given[0], h.list(&list)])
        }),
        ("a key", |h| {
            let (rows, given) = (terms(h, 8192, |_| 0), terms(h, 1, |_| 1));
            let rows: Vec<_> = rows.iter().map(|&key| h.tuple(&[key])).collect();
            once("lists:keyfind/3", vec![given[0], Eterm::small(1), h.list(&rows)])
        }),
        ("guards", |h| {
            let keys = terms(h, 2, |_| 0);
            let [a, b] = [keys[0], keys[1]].map(|key| h.tuple(&[atom("const"), key]));
            let guard = h.tuple(&[atom("=:="), a, b]);
            let (guards, body) = (h.list(&[guard; 300]), h.list(&[Eterm::NIL]));
            let clause = h.tuple(&[atom("_"), guards, body]);
            let spec = crate::ets::ms::MatchSpec::compile(h.list(&[clause]).0).expect("a match specification");
            Box::new(move |_| {
                spec.run(Eterm::NIL.0, &mut crate::nif::heap::Heap::new());
            })
        }),
        ("objects of a bag", |h| {
            let options = h.list(&[atom("duplicate_bag")]);
            let table = named(h, "ets:new/2", &[atom("lists"), options]).expect("a table");
            let rows: Vec<_> = terms(h, 2000, |_| 0).iter().map(|&key| h.tuple(&[Eterm::NIL, key])).collect();
            let objects = h.list(&rows);
            named(h, "ets:insert/2", &[table, objects]);
            let other = terms(h, 1, |_| 1)[0];
            once("ets:delete_object/2", vec![table, h.tuple(&[Eterm::NIL, other])])
        }),
    ];
    for (name, way) in ways {
        let outcome = ends(64 * MB, move |h| {
            let work = way(h);
            h.yield_now();
            let scope = h.process().scope;
            let stop = std::thread::spawn(move || {
                std::thread::sleep(Duration::from_millis(5));
                scope.stop();
                Instant::now()
            });
            let begun = Instant::now();
            work(h);
            let over = Instant::now();
            let late = over.saturating_duration_since(stop.join().unwrap());
            println!("{name}: {late:?} late, {:?}", over - begun);
            assert!(late < Duration::from_millis(200), "{name}: {late:?}");
        });
        assert!(outcome.starts_with("{stopped,"), "{name}: {outcome}");
    }
}

/// Arithmetic of match specifications counts as that of the builtins does: what a product or a quotient
/// takes, not how many expressions there are. What is not evaluated does not count.
#[test]
fn arithmetic_of_match_specifications_is_work() {
    /// An integer of so many limbs that a product of two takes more steps than the scope below has words.
    const WIDE: usize = 3000;
    fn numbers(h: &mut Proc) -> [Eterm; 3] {
        let [a, b] = [WIDE, 2 * WIDE].map(|limbs| heap::make_bignum(h.process(), false, &vec![u64::MAX; limbs]));
        [a, b, Eterm::small(0)]
    }
    let counted = ends(256 * MB, |h| {
        let [a, b, zero] = numbers(h);
        for (name, [x, y]) in [("*", [a, a]), ("div", [b, a]), ("rem", [b, a])] {
            let call = h.tuple(&[atom(name), x, y]);
            h.process().ctx.reds_left = 4000;
            let result = matched(h, Eterm::NIL, &[], call).unwrap();
            // Four steps are a word, of which there are 64 to a reduction.
            assert!(h.process().ctx.reds_left < 4000 - (WIDE * WIDE / 4 / 64) as i64 * 9 / 10, "{name}");
            h.process().ctx.reds_left = 4000;
            let numbers = [x, y].map(|n| crate::bignum::Int::from_term(n).unwrap());
            let wanted = match name {
                "*" => numbers[0].mul(&numbers[1]),
                "div" => numbers[0].divrem(&numbers[1]).unwrap().0,
                _ => numbers[0].divrem(&numbers[1]).unwrap().1,
            };
            assert_eq!(crate::bignum::Int::from_term(result), Some(wanted), "{name}");
            h.process().ctx.reds_left = 4000;
        }
        // A number of the specification is gone through for every object.
        let shift = h.tuple(&[atom("bsr"), b, Eterm::small(1 << 40)]);
        let shifts = h.list(&vec![shift; 1000]);
        assert_eq!(matched(h, Eterm::NIL, &[], shifts).map(|list| list.is_cons()), Some(true));
        assert!(h.process().ctx.reds_left < 4000 - (1000 * 2 * WIDE / 64) as i64 * 9 / 10);
        h.process().ctx.reds_left = 4000;
        // What does not go through a number does not count, however large it is.
        let object = atom("$_");
        for call in [
            h.tuple(&[atom("trunc"), object]),
            h.tuple(&[atom("round"), object]),
            h.tuple(&[atom("ceil"), object]),
            h.tuple(&[atom("floor"), object]),
            h.tuple(&[atom("*"), zero, object]),
            h.tuple(&[atom("div"), Eterm::small(1), object]),
            h.tuple(&[atom("rem"), Eterm::small(1), object]),
        ] {
            let guard = h.tuple(&[atom("is_integer"), call]);
            assert_eq!(matched(h, b, &vec![guard; 1000], Eterm::TRUE), Some(Eterm::TRUE));
            // Not a hundredth of what it takes to go through it each time.
            assert!(h.process().ctx.reds_left > 4000 - (1000 * 2 * WIDE / 64) as i64 / 100, "{call}");
            h.process().ctx.reds_left = 4000;
        }
        // Where a builtin fails, a guard does not hold and a body gives 'EXIT'.
        for name in ["div", "rem"] {
            let call = h.tuple(&[atom(name), b, zero]);
            let guard = h.tuple(&[atom("=:="), call, call]);
            assert_eq!(matched(h, Eterm::NIL, &[guard], Eterm::TRUE), None);
            assert_eq!(matched(h, Eterm::NIL, &[], call), Some(atom("EXIT")));
        }
    });
    assert_eq!(counted, "{returned,normal}");

    for (name, first) in [("*", 0), ("div", 1), ("rem", 1)] {
        let too_much = ends(8 * MB, move |h| {
            let numbers = numbers(h);
            let call = h.tuple(&[atom(name), numbers[first], numbers[0]]);
            matched(h, Eterm::NIL, &[], call);
        });
        assert_eq!(too_much, "memory_exceeded", "{name}");
        let not_evaluated = ends(8 * MB, move |h| {
            let numbers = numbers(h);
            let call = h.tuple(&[atom(name), numbers[first], numbers[0]]);
            let is_zero = h.tuple(&[atom("=:="), call, numbers[2]]);
            let either = h.tuple(&[atom("orelse"), Eterm::TRUE, is_zero]);
            let both = h.tuple(&[atom("andalso"), Eterm::FALSE, is_zero]);
            assert_eq!(matched(h, Eterm::NIL, &[either], both), Some(Eterm::FALSE));
        });
        assert_eq!(not_evaluated, "{returned,normal}", "{name}");
    }
}

/// A list is gone through for each `length/1` of a match specification, of which none goes on once the
/// scope ends.
#[test]
fn lengths_in_match_specifications_are_work() {
    const LONG: usize = 100_000;
    const MANY: usize = 1000;
    fn lengths(h: &mut Proc) -> Option<Eterm> {
        let list = h.list(&vec![Eterm::NIL; LONG]);
        let length = h.tuple(&[atom("length"), atom("$_")]);
        let lengths = h.list(&vec![length; MANY]);
        matched(h, list, &[], lengths)
    }
    let counted = ends(256 * MB, |h| {
        h.process().ctx.reds_left = 4000;
        let lengths = lengths(h).unwrap();
        assert!(h.process().ctx.reds_left < 4000 - (LONG * MANY / 64) as i64 * 9 / 10);
        h.process().ctx.reds_left = 4000;
        assert_eq!(lengths.proper_list_len(), Some(MANY));
        assert_eq!(lengths.head(), Eterm::small(LONG as i64));
    });
    assert_eq!(counted, "{returned,normal}");
    let too_many = ends(8 * MB, |h| assert_eq!(lengths(h), Some(atom("EXIT"))));
    assert_eq!(too_many, "memory_exceeded");
}

/// A copy of a binary counts, aligned or not.
#[test]
fn copying_bytes_is_work() {
    let outcome = ends(256 * MB, |h| {
        const BYTES: usize = 4 << 20;
        let whole = h.binary(&vec![b'0'; BYTES]);
        for bytes in [whole, heap::make_sub_binary(h.process(), whole, 4, 8 * (BYTES as u64 - 1))] {
            h.process().ctx.reds_left = 4000;
            assert!(crate::binary::to_bytes(bytes).len() >= BYTES - 1);
            assert!(h.process().ctx.reds_left < 4000 - (BYTES / 64 / 64) as i64 * 9 / 10);
            h.process().ctx.reds_left = 4000;
        }
    });
    assert_eq!(outcome, "{returned,normal}");
}

/// A binary that the scope has no room for a copy of is not copied, nor are as many zeros made.
#[test]
fn bytes_without_room_are_not_copied() {
    const BYTES: &[u8] = &[0; 6 << 20];
    fn shifted(h: &mut Proc) -> Eterm {
        let whole = h.binary(BYTES);
        heap::make_sub_binary(h.process(), whole, 4, 8 * (BYTES.len() as u64 - 1))
    }
    let copied = ends(8 * MB, |h| {
        let bytes = shifted(h);
        assert_eq!(crate::binary::to_bytes(bytes).capacity(), 0);
    });
    assert_eq!(copied, "memory_exceeded");
    let printed = ends(8 * MB, |h| {
        let bytes = shifted(h);
        named(h, "erts_internal:term_to_string/2", &[bytes, Eterm::small(10)]);
    });
    assert_eq!(printed, "memory_exceeded");
}

/// Ports stay where they are, another node's too.
#[test]
fn no_port_crosses() {
    owner(|h| {
        let entry = body(|h| {
            h.receive_any(None);
        });
        let (s, scope) = started(h, 32 * MB, entry, Eterm::NIL);
        let node = "other@host";
        let port = crate::term::make_ext_port(h.process(), atom(node), 5, 1);
        assert_eq!(named(h, "erlang:send/2", &[s.entry, port]), None);
        assert!(named(h, "erlang:send/2", &[s.entry, Eterm::NIL]).is_some());
        assert_eq!(super::runner::tests::outcome(h, &s, &scope), "{returned,normal}");
    });
}

/// However a builtin is called by its name, its right is asked for: whoever answers a call without
/// having looked into the table makes this fail.
#[test]
fn no_call_by_name_goes_round_the_table() {
    // It tells the instance that there are hooks, and other tests export functions of these names.
    if !alone("hostile::no_call_by_name_goes_round_the_table") {
        return;
    }
    use crate::exports::{resolve_fun_impl, resolve_mfa_by_name, resolve_mfa_impl};
    type Way = fn(&mut Proc, [Eterm; 2], u8) -> u64;
    fn give(h: &mut Proc, args: &[Eterm]) -> *mut crate::ProcessCtx {
        let p = h.process();
        for (i, &arg) in args.iter().enumerate() {
            p.set_x(i, arg);
        }
        &mut p.ctx
    }
    let ways: [(&str, Way); 7] = [
        ("a call", |h, [m, f], n| resolve_mfa_impl(give(h, &vec![Eterm::NIL; n.into()]), m.0, f.0, n.into())),
        ("a call by name", |h, [m, f], n| resolve_mfa_by_name(give(h, &vec![Eterm::NIL; n.into()]), m.0, f.0, n.into())),
        ("apply/3", |h, [m, f], n| {
            let args = h.list(&vec![Eterm::NIL; n.into()]);
            resolve_mfa_by_name(give(h, &[m, f, args]), atom("erlang").0, atom("apply").0, 3)
        }),
        ("apply/2", |h, [m, f], n| {
            let args = h.list(&vec![Eterm::NIL; n.into()]);
            let fun = heap::make_export(h.process(), m, f, n.into());
            resolve_mfa_by_name(give(h, &[fun, args]), atom("erlang").0, atom("apply").0, 2)
        }),
        ("a fun", |h, [m, f], n| {
            let fun = heap::make_export(h.process(), m, f, n.into());
            resolve_fun_impl(give(h, &vec![Eterm::NIL; n.into()]), fun.0, n.into())
        }),
        ("a call that waited", |h, [m, f], n| {
            let ctx = give(h, &vec![Eterm::NIL; n.into()]);
            h.process().apply_resume = Some((m, f, n.into()));
            resolve_mfa_by_name(ctx, m.0, f.0, n.into())
        }),
        ("a direct call", |h, [m, f], n| {
            let is = |&(module, name, arity): &(&str, &str, u8)| (atom(module), atom(name), arity) == (m, f, n);
            let Some(id) = direct_bif::MFAS.iter().position(is) else {
                h.process().ctx.exc_reason = atom("notsup").0;
                return 0;
            };
            let key = m.atom_id() | (id as u32) << direct_bif::MODULE_LIMIT.trailing_zeros();
            crate::bif_fast::call_direct(&mut h.process().ctx, key, Eterm::NIL.0, Eterm::NIL.0, Eterm::NIL.0)
        }),
    ];
    bif::link_all_bif_families();
    // As in a program whose modules have hooks: there the resolver has more to do.
    crate::on_load::world(true);
    let entries: Vec<_> = bif::every_entry().into_iter().filter(|entry| entry.root).collect();
    assert!(entries.len() > 100, "{}", entries.len());
    let outcome = ends(32 * MB, move |h| {
        for entry in entries {
            let (mf, n) = ([atom(entry.module), atom(entry.name)], entry.arity);
            let name = format!("{}:{}/{n}", entry.module, entry.name);
            for (what, way) in &ways {
                h.process().ctx.exc_reason = 0;
                let to = way(h, mf, n);
                assert!([0, beamc_core::abi::TERM_THE_NON_VALUE].contains(&to), "{name} by {what}: {to:#x}");
                assert_eq!(Eterm(h.process().ctx.exc_reason), atom("notsup"), "{name} by {what}");
            }
            h.process().ctx.exc_class = 0;
            let args = h.list(&vec![Eterm::NIL; n.into()]);
            let spawned = named(h, "erlang:spawn_monitor/3", &[mf[0], mf[1], args]).expect("a process");
            let down = h.receive_any(None).expect("a message");
            let (monitor, reason) = (down.tuple_elems()[1], down.tuple_elems()[4]);
            assert!(crate::term::eq(monitor, spawned.tuple_elems()[1]));
            assert_eq!(reason.tuple_elems()[0], atom("notsup"), "{name} by spawn/3");
            h.process().roots.clear();
            h.gc_if_needed();
        }
    });
    assert_eq!(outcome, "{returned,normal}");
}

/// The names that a builtin has a right for each of.
#[test]
fn what_a_builtin_is_asked_for_is_in_its_table() {
    let outcome = ends(32 * MB, |h| {
        for &(name, args, items) in bif::ITEMS {
            for &(item, root) in items {
                let args = args(h, atom(item));
                let refused = call(h, builtin(name), &args).is_err_and(|e| e.reason == atom("notsup"));
                assert_eq!(refused, root, "{name}, {item}");
            }
        }
    });
    assert_eq!(outcome, "{returned,normal}");
}
