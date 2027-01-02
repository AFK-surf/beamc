//! Runtime-side tests for the native inet port lifecycle and fd readiness.

mod common;

use beamrt::atom::atom;
use beamrt::{scheduler, Eterm, Proc, SpawnOpts};
use common::checked;
use std::io::Write as _;
use std::net::TcpStream;
use std::time::Duration;

// Starting distribution changes the local node identity used by ETF: a test that does
// (`setnode`) holds this for writing, and a test that encodes a reference and has the
// runtime decode it as local (the reference in a `prim_inet` send header) holds it for
// reading, so the identity cannot change in between (that decodes as a remote reference:
// `badarg` from `port_command`, the abort of CI run 49016607868).
static NODE_IDENTITY: std::sync::RwLock<()> = std::sync::RwLock::new(());

const MAGIC: i64 = 0x03f1_a300;

/// CI diagnostics for an intermittent abort of this test process (run 48959000773): a panic in
/// a runtime process body ends the program (`scheduler::rust_entry`) unless `common` runs it,
/// and the test harness captures the panic's text with the test's output, so it never reaches
/// the log. This hook writes the panic, its thread and a backtrace straight to file descriptor
/// 2 first.
fn report_panics_to_stderr() {
    static ONCE: std::sync::Once = std::sync::Once::new();
    ONCE.call_once(|| {
        let previous = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            let thread = std::thread::current();
            let text = format!(
                "net_tests: panic on thread {}: {info}\n{}\n",
                thread.name().unwrap_or("<unnamed>"),
                std::backtrace::Backtrace::force_capture()
            );
            let mut rest = text.as_bytes();
            while !rest.is_empty() {
                // SAFETY: writes the bytes of a live buffer to fd 2.
                let n = unsafe { libc::write(2, rest.as_ptr().cast(), rest.len()) };
                if n <= 0 {
                    break;
                }
                rest = &rest[n as usize..];
            }
            previous(info);
        }));
    });
}

fn control(p: &mut Proc, port: Eterm, op: i64, data: &[u8]) -> Vec<u8> {
    let input = p.binary(data);
    p.call_bif(
        "erlang",
        "port_control",
        &[port, Eterm::small(MAGIC + op), input],
    )
    .unwrap()
    .list_iter()
    .map(|t| t.small_value() as u8)
    .collect()
}

fn expect_inet(p: &mut Proc, port: Eterm, reference: u16) -> Eterm {
    let message = p
        .receive(
            |m| {
                m.is_tuple()
                    && m.tuple_elems().get(..3)
                        == Some(&[atom("inet_async"), port, Eterm::small(i64::from(reference))])
            },
            Some(Duration::from_secs(3)),
        )
        .expect("inet_async");
    message.tuple_elems()[3]
}

#[test]
fn inet_accept_timeout_and_fd_cleanup_on_owner_exit() {
    report_panics_to_stderr();
    let (tx, rx) = std::sync::mpsc::channel();
    let worker = std::thread::spawn(move || {
        let port = rx.recv().expect("TCP listener");
        let mut stream = TcpStream::connect((std::net::Ipv4Addr::LOCALHOST, port)).unwrap();
        stream.write_all(b"io").unwrap();
        stream
            .set_read_timeout(Some(Duration::from_secs(3)))
            .unwrap();
        let mut buf = [0];
        use std::io::Read as _;
        assert_eq!(stream.read(&mut buf).unwrap(), 0);
    });
    let result = common::spawn_and_wait(
        move |p| {
            let protocol = p.binary(b"tcp_inet");
            let name = p.tuple(&[atom("spawn_driver"), protocol]);
            let port = p
                .call_bif("erlang", "open_port", &[name, Eterm::NIL])
                .unwrap();
            assert_eq!(control(p, port, 1, &[1, 1, 1]), [1]);
            let addr = control(p, port, 6, &[4, 0, 0]);
            assert_eq!(addr[0], 1);
            let num = u16::from_be_bytes([addr[1], addr[2]]);
            assert_eq!(control(p, port, 27, &16u16.to_be_bytes()), [1]);
            let accept = control(p, port, 26, &1u32.to_be_bytes());
            assert_eq!(accept[0], 1);
            let result = expect_inet(p, port, u16::from_be_bytes([accept[1], accept[2]]));
            assert_eq!(result.tuple_elems(), &[Eterm::ERROR, atom("timeout")]);

            tx.send(num).unwrap();
            let accept = control(p, port, 26, &1000u32.to_be_bytes());
            assert_eq!(accept[0], 1);
            let result = expect_inet(p, port, u16::from_be_bytes([accept[1], accept[2]]));
            assert_eq!(result.tuple_elems()[0], Eterm::OK);
            let session = result.tuple_elems()[1];
            assert_eq!(control(p, session, 7, &[24, 0, 0, 0, 1]), [1]);
            let read = control(p, session, 42, &[0, 0, 3, 232, 0, 0, 0, 2]);
            assert_eq!(read[0], 1);
            let data = expect_inet(p, session, u16::from_be_bytes([read[1], read[2]]));
            assert_eq!(data.tuple_elems()[0], Eterm::OK);
            assert_eq!(
                beamrt::binary::as_bytes(data.tuple_elems()[1]),
                Some(&b"io"[..])
            );
            // Deliberately leave both descriptors open here.
        },
        SpawnOpts::default(),
    );
    assert_eq!(result.term, Eterm::NORMAL, "{}", result.term);
    worker.join().unwrap();
}

#[test]
fn port_monitor_reference_survives_driver_etf() {
    report_panics_to_stderr();
    let _node_identity = NODE_IDENTITY.read().unwrap_or_else(|e| e.into_inner());
    let result = common::spawn_and_wait(
        |p| {
            let driver = p.binary(b"tcp_inet");
            let name = p.tuple(&[atom("spawn_driver"), driver]);
            let port = p
                .call_bif("erlang", "open_port", &[name, Eterm::NIL])
                .unwrap();
            let reference = p
                .call_bif("erlang", "monitor", &[atom("port"), port])
                .unwrap();
            let driver_reply = beamrt::heap::make_ref(p.process(), reference.word(0), 0);
            assert!(beamrt::term::eq_exact(reference, driver_reply));
            assert_eq!(
                beamrt::term::hash_term(reference, 0),
                beamrt::term::hash_term(driver_reply, 0)
            );
            let local = p.list(&[atom("local")]);
            let encoded = p
                .call_bif("erlang", "term_to_binary", &[reference, local])
                .unwrap();
            let decoded = p.call_bif("erlang", "binary_to_term", &[encoded]).unwrap();
            assert_eq!(
                beamrt::term::cmp_exact(reference, decoded),
                std::cmp::Ordering::Equal
            );
            assert_eq!(
                beamrt::term::hash_term(reference, 0),
                beamrt::term::hash_term(decoded, 0)
            );
            assert_eq!(
                p.call_bif("erlang", "demonitor", &[decoded]).unwrap(),
                Eterm::TRUE
            );
            p.call_bif("erlang", "port_close", &[port]).unwrap();
        },
        SpawnOpts::default(),
    );
    assert_eq!(result.term, Eterm::NORMAL, "{}", result.term);
}

#[test]
#[ignore = "requires the stock OTP 29.1.2 native libraries (BEAMC_OTP29)"]
fn otp29_native_library_abi() {
    report_panics_to_stderr();
    use beamrt::nif::heap::{self, Heap};
    use beamrt::nif::{self, Caller, NifOutcome};
    use std::path::{Path, PathBuf};

    fn installed(root: &Path, app: &str, name: &str) -> PathBuf {
        std::fs::read_dir(root.join("lib"))
            .unwrap()
            .filter_map(Result::ok)
            .filter(|entry| entry.file_name().to_string_lossy().starts_with(app))
            .map(|entry| entry.path().join("priv").join("lib").join(name))
            .find(|path| path.is_file())
            .unwrap_or_else(|| panic!("missing {name} under {}", root.display()))
    }

    let otp = PathBuf::from(std::env::var_os("BEAMC_OTP29").expect("set BEAMC_OTP29"));
    let crypto = installed(&otp, "crypto-", "crypto.so");
    let asn1 = installed(&otp, "asn1-", "asn1rt_nif.so");
    let mut heap = Heap::new();
    let path = crypto.with_extension("");
    let path = heap.binary(path.as_os_str().as_encoded_bytes());
    let crypto_info = heap.tuple(&[heap::small(302), path, heap::mk_atom("false")]);
    let module = nif::load_nif_dynamic("crypto", &crypto, crypto_info).unwrap();
    assert!(module.is_dynamic());
    let module = nif::load_nif_dynamic("asn1rt_nif", &asn1, heap::small(1)).unwrap();
    assert!(module.is_dynamic());

    let caller = Caller {
        pid: None,
        ctx: std::ptr::null_mut(),
    };
    let input = heap.binary(b"abc");
    let hash = nif::lookup_by_name("crypto", "hash_nif", 2).unwrap();
    let hashed = nif::call_nif(&hash, &[heap::mk_atom("sha256"), input], caller);
    let NifOutcome::Return(digest) = hashed.outcome else {
        panic!("crypto:hash_nif/2 raised");
    };
    assert_eq!(
        heap::binary_bytes(digest).unwrap(),
        &[
            0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae,
            0x22, 0x23, 0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61,
            0xf2, 0x00, 0x15, 0xad,
        ]
    );

    let input = heap.binary(&[2, 1, 42, 0, 0]);
    let decode = nif::lookup_by_name("asn1rt_nif", "decode_ber_tlv_raw", 1).unwrap();
    let decoded = nif::call_nif(&decode, &[input], caller);
    let NifOutcome::Return(result) = decoded.outcome else {
        panic!("asn1rt_nif:decode_ber_tlv_raw/1 raised");
    };
    let value = heap.binary(&[42]);
    let value = heap.tuple(&[heap::small(2), value]);
    let rest = heap.binary(&[0, 0]);
    let expected = heap.tuple(&[value, rest]);
    assert!(heap::eq_exact(expected, result));
}

#[test]
fn external_port_roundtrips_full_v4_nc_identifier() {
    report_panics_to_stderr();
    use beamrt::dist::etf;
    use beamrt::heap::{self, HeapFrag};
    use beamrt::nif::heap::{self as nh, Heap};
    use beamrt::nif_bridge::{from_nif, to_nif};

    let mut heap = Heap::new();
    let node = nh::mk_atom("fixture@localhost");
    let wire_port = heap.ext_port(node, u64::MAX, 1234);
    let data = etf::encode(wire_port).unwrap();
    assert_eq!(&data[..2], &[131, 120]); // ETF_V4_PORT_EXT
    let decoded = etf::decode(&data, &mut heap).unwrap();
    let mut fragment = HeapFrag::new();
    let port = from_nif(decoded, &mut fragment);
    let lower = heap.ext_port(node, u64::MAX - 1, 1234);
    assert_eq!(
        beamrt::term::cmp_exact(port, from_nif(lower, &mut fragment)),
        std::cmp::Ordering::Greater
    );
    let mut copy = HeapFrag::new();
    let copied = heap::copy_term(port, &mut copy);
    assert_eq!(
        format!("{port}"),
        "#Port<fixture@localhost.18446744073709551615>"
    );
    assert_eq!(etf::encode(to_nif(port, &mut heap)).unwrap(), data);
    assert!(beamrt::term::eq_exact(copied, port));
    assert_eq!(
        beamrt::term::hash_term(copied, 0),
        beamrt::term::hash_term(port, 0)
    );
}

#[test]
fn distribution_process_controller_io_and_generation() {
    report_panics_to_stderr();
    beamrt::bif::link_all_bif_families();
    use beamrt::dist::{etf, Control, BEAMRT_DFLAGS};
    use beamrt::nif::heap::{self as nh, Heap};
    use beamrt::term::eq_exact;

    let _node_identity = NODE_IDENTITY.write().unwrap_or_else(|e| e.into_inner());
    let outcome = common::spawn_and_wait(
        |p| {
            let who = p.pid();
            let local = atom("local_fixture@localhost");
            let remote = atom("remote_fixture@localhost");
            assert!(scheduler::register_name(atom("net_kernel"), who));
            assert_eq!(
                p.call_bif("erlang", "setnode", &[local, Eterm::small(12)])
                    .unwrap(),
                Eterm::TRUE
            );
            assert_eq!(p.call_bif("erlang", "node", &[]).unwrap(), local);
            assert_eq!(
                p.call_bif("erts_internal", "get_creation", &[]).unwrap(),
                Eterm::small(12)
            );

            let pending = p
                .call_bif("erts_internal", "new_connection", &[remote])
                .unwrap();
            assert_eq!(
                p.call_bif(
                    "erts_internal",
                    "abort_pending_connection",
                    &[remote, pending]
                )
                .unwrap(),
                Eterm::TRUE
            );
            let current = p
                .call_bif("erts_internal", "new_connection", &[remote])
                .unwrap();
            assert!(!eq_exact(current, pending));
            assert!(eq_exact(current.tuple_elems()[1], pending.tuple_elems()[1]));
            assert_eq!(
                p.call_bif(
                    "erts_internal",
                    "abort_pending_connection",
                    &[remote, pending]
                )
                .unwrap(),
                Eterm::TRUE
            );

            let capabilities = p.call_bif("erts_internal", "get_dflags", &[]).unwrap();
            assert_eq!(capabilities.tuple_elems()[0], atom("erts_dflags"));
            let flags = Eterm::small(BEAMRT_DFLAGS as i64);
            let opts = p.tuple(&[flags, Eterm::small(13)]);
            let connected = p
                .call_bif("erts_internal", "create_dist_channel", &[remote, who, opts])
                .unwrap();
            assert_eq!(connected.tuple_elems()[0], Eterm::OK);
            let handle = connected.tuple_elems()[1];
            assert!(eq_exact(handle, current));
            assert_eq!(
                p.call_bif(
                    "erts_internal",
                    "abort_pending_connection",
                    &[remote, handle]
                )
                .unwrap(),
                Eterm::FALSE
            );
            assert_eq!(
                p.call_bif("erlang", "dist_ctrl_input_handler", &[handle, who])
                    .unwrap(),
                Eterm::OK
            );
            let type_key = atom("node_type");
            let id_key = atom("connection_id");
            let opts = beamrt::map::empty(p.process());
            let opts = beamrt::map::put(p.process(), opts, type_key, Eterm::TRUE);
            let opts = beamrt::map::put(p.process(), opts, id_key, Eterm::TRUE);
            let entries = p
                .call_bif("erlang", "nodes", &[atom("connected"), opts])
                .unwrap();
            let info = entries.head().tuple_elems();
            assert_eq!(info[0], remote);
            assert_eq!(beamrt::map::get(info[1], type_key), Some(atom("visible")));
            assert_eq!(
                beamrt::map::get(info[1], id_key),
                Some(handle.tuple_elems()[0])
            );
            let size = atom("get_size");
            assert_eq!(
                p.call_bif("erlang", "dist_ctrl_get_opt", &[handle, size])
                    .unwrap(),
                Eterm::FALSE
            );
            assert_eq!(
                p.call_bif("erlang", "dist_ctrl_set_opt", &[handle, size, Eterm::TRUE])
                    .unwrap(),
                Eterm::FALSE
            );
            assert_eq!(
                p.call_bif("erlang", "dist_ctrl_get_data", &[handle])
                    .unwrap(),
                atom("none")
            );
            assert_eq!(
                p.call_bif("erlang", "dist_ctrl_get_data_notification", &[handle])
                    .unwrap(),
                Eterm::OK
            );
            let dest = p.tuple(&[atom("receiver"), remote]);
            p.call_bif("erlang", "send", &[dest, atom("outbound")])
                .unwrap();
            p.receive(|m| m == atom("dist_data"), Some(Duration::from_secs(1)))
                .expect("dist_data");
            let out = p
                .call_bif("erlang", "dist_ctrl_get_data", &[handle])
                .unwrap();
            let body = beamrt::binary::as_bytes(out.tuple_elems()[1].head()).unwrap();
            assert_eq!(out.tuple_elems()[0].small_value() as usize, body.len());
            let mut arena = Heap::new();
            assert_eq!(body[0], 112);
            let (ctrl, used) = etf::decode_prefix(&body[1..], &mut arena, false).unwrap();
            assert!(matches!(
                Control::from_term(ctrl).unwrap(),
                Control::RegSend { to_name, .. } if to_name == nh::mk_atom("receiver")
            ));
            assert_eq!(
                etf::decode(&body[1 + used..], &mut arena).unwrap(),
                nh::mk_atom("outbound")
            );

            let control = Control::Send { to: who.0 }.to_term(&mut arena);
            let mut message = vec![112];
            message.extend(etf::encode(control).unwrap());
            message.extend(etf::encode(nh::mk_atom("inbound")).unwrap());
            let input = p.binary(&message);
            assert_eq!(
                p.call_bif("erlang", "dist_ctrl_put_data", &[handle, input])
                    .unwrap(),
                Eterm::OK
            );
            assert!(p
                .receive(|m| m == atom("inbound"), Some(Duration::from_secs(1)))
                .is_some());
            let stat = p.call_bif("erlang", "dist_get_stat", &[handle]).unwrap();
            assert_eq!(
                stat.tuple_elems(),
                &[Eterm::OK, Eterm::small(1), Eterm::small(1), Eterm::small(0)]
            );

            let args = p.list(&[atom("fixture")]);
            let mfa = p.tuple(&[atom("erlang"), atom("is_atom"), args]);
            let requested = p
                .call_bif(
                    "erts_internal",
                    "dist_spawn_request",
                    &[remote, mfa, Eterm::NIL, atom("spawn_request")],
                )
                .unwrap();
            assert!(requested.is_ref());
            let out = p
                .call_bif("erlang", "dist_ctrl_get_data", &[handle])
                .unwrap();
            let body = beamrt::binary::as_bytes(out.tuple_elems()[1].head()).unwrap();
            let (wire, used) = etf::decode_prefix(&body[1..], &mut arena, false).unwrap();
            let Some(Control::SpawnRequest {
                req_id, from, mfa, ..
            }) = Control::from_term(wire)
            else {
                panic!("expected a spawn request");
            };
            assert_eq!(mfa, (atom("erlang").0, atom("is_atom").0, 1));
            assert_eq!(from, who.0);
            let args = etf::decode(&body[1 + used..], &mut arena).unwrap();
            assert_eq!(nh::list_elems(args).unwrap().collect::<Vec<_>>(), [atom("fixture").0]);
            let peer = arena.ext_pid(remote.0, 3, 4, 13);
            let reply = Control::SpawnReply {
                req_id,
                to: who.0,
                flags: 0,
                result: peer,
            };
            let reply = reply.to_term(&mut arena);
            let mut body = vec![112];
            body.extend(etf::encode(reply).unwrap());
            let body = p.binary(&body);
            p.call_bif("erlang", "dist_ctrl_put_data", &[handle, body])
                .unwrap();
            let reply = p
                .receive(
                    |m| m.is_tuple() && m.tuple_elems()[0] == atom("spawn_reply"),
                    Some(Duration::from_secs(1)),
                )
                .expect("spawn reply");
            let fields = reply.tuple_elems();
            assert!(eq_exact(fields[1], requested));
            assert_eq!(fields[2], Eterm::OK);
            assert_eq!(beamrt::term::ext_pid_parts(fields[3]), (remote, 3, 4, 13));
        },
        SpawnOpts::default(),
    );
    assert_eq!(outcome.term, Eterm::NORMAL, "{}", outcome.term);
    assert_eq!(beamrt::term::local_node(), atom("nonode@nohost"));
}

/// A spawn request over a connection: the link and the monitor are between the new
/// process and the requester, on both sides (`erl_create_process`, `handle_dist_spawn_reply`),
/// never with the process that reads the connection, which builds nothing on its own heap.
#[test]
fn distribution_spawn_request_links_and_monitors_the_requester() {
    report_panics_to_stderr();
    beamrt::bif::link_all_bif_families();
    use beamrt::dist::{etf, Control, BEAMRT_DFLAGS};
    use beamrt::nif::heap::{self as nh, Heap};
    use beamrt::term::{eq_exact, ext_pid_parts};

    let _node_identity = NODE_IDENTITY.write().unwrap_or_else(|e| e.into_inner());
    let outcome = common::spawn_and_wait(
        |p| {
            let who = p.pid();
            let local = atom("spawn_local@localhost");
            let remote = atom("spawn_remote@localhost");
            assert!(scheduler::register_name(atom("net_kernel"), who));
            p.call_bif("erlang", "setnode", &[local, Eterm::small(31)])
                .unwrap();
            p.call_bif("erts_internal", "new_connection", &[remote])
                .unwrap();
            let opts = p.tuple(&[Eterm::small(BEAMRT_DFLAGS as i64), Eterm::small(32)]);
            let connected = p
                .call_bif("erts_internal", "create_dist_channel", &[remote, who, opts])
                .unwrap();
            let handle = connected.tuple_elems()[1];
            p.call_bif("erlang", "dist_ctrl_input_handler", &[handle, who])
                .unwrap();
            p.call_bif(
                "erlang",
                "dist_ctrl_set_opt",
                &[handle, atom("get_size"), Eterm::TRUE],
            )
            .unwrap();
            let mut arena = Heap::new();
            // The control messages the node sent since the last call, in order.
            let sent = |p: &mut Proc, arena: &mut Heap| {
                let mut out = Vec::new();
                loop {
                    let data = p
                        .call_bif("erlang", "dist_ctrl_get_data", &[handle])
                        .unwrap();
                    if data == atom("none") {
                        return out;
                    }
                    let body = beamrt::binary::as_bytes(data.tuple_elems()[1].head()).unwrap();
                    let (ctrl, used) = etf::decode_prefix(&body[1..], arena, false).unwrap();
                    let payload = (1 + used < body.len())
                        .then(|| etf::decode(&body[1 + used..], arena).unwrap());
                    out.push((Control::from_term(ctrl).unwrap(), payload));
                }
            };
            let put = |p: &mut Proc, arena: &mut Heap, control: Control, payload: Option<nh::Term>| {
                let mut body = vec![112];
                body.extend(etf::encode(control.to_term(arena)).unwrap());
                if let Some(payload) = payload {
                    body.extend(etf::encode(payload).unwrap());
                }
                let body = p.binary(&body);
                assert_eq!(
                    p.call_bif("erlang", "dist_ctrl_put_data", &[handle, body])
                        .unwrap(),
                    Eterm::OK
                );
            };
            // Lets the other processes run (this one's scheduler would not, sleeping).
            let settle = |p: &mut Proc| {
                p.receive(|_| false, Some(Duration::from_millis(100)));
            };

            // 1. Served here: a process of the other node spawns `erlang:exit(boom)` with
            // `link` and `monitor`. The reply comes first, with both flags; the new
            // process's exit then reaches the requester as a link exit and a 'DOWN', and
            // the reading process (this one, not trapping exits) is not linked to it.
            let requester = arena.ext_pid(remote.0, 7, 0, 32);
            let req_id = arena.ext_ref(remote.0, 32, &[1, 2, 3]);
            let mfa = (atom("erlang").0, atom("exit").0, 1);
            let options = arena.list(&[atom("link").0, atom("monitor").0]);
            let args = arena.list(&[atom("boom").0]);
            let request = Control::SpawnRequest {
                req_id,
                from: requester,
                group_leader: who.0,
                mfa,
                opts: options,
            };
            let mut body = vec![112];
            body.extend(etf::encode(request.to_term(&mut arena)).unwrap());
            body.extend(etf::encode(args).unwrap());
            let body = p.binary(&body);
            let free = p.process().heap_free();
            p.call_bif("erlang", "dist_ctrl_put_data", &[handle, body])
                .unwrap();
            assert_eq!(p.process().heap_free(), free, "built on the reader's heap");
            settle(p);
            let frames = sent(p, &mut arena);
            let [(Control::SpawnReply { req_id: r, to, flags, result }, None), rest @ ..] =
                frames.as_slice()
            else {
                panic!("the reply comes first: {}", frames.len());
            };
            let same = |a: nh::Term, b: nh::Term| eq_exact(Eterm(a), Eterm(b));
            assert!(same(*r, req_id) && same(*to, requester) && *flags == 3);
            let child = Eterm(*result);
            assert!(child.is_local_pid());
            let mut exit = false;
            let mut down = false;
            let mut frames: Vec<_> = rest.iter().map(|(frame, _)| frame.clone()).collect();
            let deadline = std::time::Instant::now() + Duration::from_secs(5);
            while frames.len() < 2 && std::time::Instant::now() < deadline {
                settle(p);
                frames.extend(sent(p, &mut arena).into_iter().map(|(frame, _)| frame));
            }
            for frame in frames {
                match frame {
                    Control::Exit { from, to, reason } => {
                        assert!(from == child.0 && same(to, requester) && reason == atom("boom").0);
                        exit = true;
                    }
                    Control::MonitorPExit { from_proc, to, reference, reason } => {
                        assert!(from_proc == child.0 && same(to, requester));
                        assert!(reason == atom("boom").0 && same(reference, req_id));
                        down = true;
                    }
                    _ => panic!("unexpected frame"),
                }
            }
            assert!(exit && down, "link exit {exit}, down {down}");

            // 2. Sent from here: distinct tags for the monitor and the reply. The other node gets
            // plain `link` and `monitor`; its reply brings the link, the monitor and the
            // tagged message.
            let peer = arena.ext_pid(remote.0, 3, 4, 32);
            let target = p.list(&[atom("x")]);
            let target = p.tuple(&[atom("erlang"), atom("is_atom"), target]);
            let tag = p.tuple(&[atom("reply_tag"), atom("spawned")]);
            let down_tag = p.tuple(&[atom("gone"), Eterm::small(42)]);
            let custom = p.tuple(&[atom("tag"), down_tag]);
            let custom = p.list(&[custom]);
            let monitor = p.tuple(&[atom("monitor"), custom]);
            let options = p.list(&[atom("link"), monitor, tag]);
            let reference = p
                .call_bif(
                    "erts_internal",
                    "dist_spawn_request",
                    &[remote, target, options, atom("spawn_request")],
                )
                .unwrap();
            let frames = sent(p, &mut arena);
            let [(Control::SpawnRequest { req_id, opts, .. }, Some(_))] = frames.as_slice() else {
                panic!("expected one spawn request");
            };
            assert_eq!(
                nh::list_elems(*opts).unwrap().collect::<Vec<_>>(),
                [atom("link").0, atom("monitor").0]
            );
            let req_id = *req_id;
            let reply = Control::SpawnReply { req_id, to: who.0, flags: 3, result: peer };
            put(p, &mut arena, reply, None);
            let message = p
                .receive(
                    |m| m.is_tuple() && m.tuple_elems()[0] == atom("spawned"),
                    Some(Duration::from_secs(1)),
                )
                .expect("the reply message");
            let fields = message.tuple_elems();
            assert!(eq_exact(fields[1], reference));
            assert_eq!(fields[2], Eterm::OK);
            assert_eq!(ext_pid_parts(fields[3]), (remote, 3, 4, 32));
            let spawned = fields[3];
            let links = p
                .call_bif("erlang", "process_info", &[who, atom("links")])
                .unwrap()
                .tuple_elems()[1];
            assert!(links.list_iter().any(|l| eq_exact(l, spawned)), "linked");
            let down = Control::MonitorPExit {
                from_proc: peer,
                to: who.0,
                reference: req_id,
                reason: atom("gone").0,
            };
            put(p, &mut arena, down, None);
            let down = p
                .receive(
                    |m| m.is_tuple() && eq_exact(m.tuple_elems()[0], down_tag),
                    Some(Duration::from_secs(1)),
                )
                .expect("the monitor's 'DOWN'");
            assert!(eq_exact(down.tuple_elems()[1], reference));
            assert_eq!(down.tuple_elems()[4], atom("gone"));
            let unlink = p.call_bif("erlang", "unlink", &[spawned]).unwrap();
            assert_eq!(unlink, Eterm::TRUE);
            sent(p, &mut arena);

            // 3. Abandoned before the reply: `true`, no message; the reply ends the link the
            // new process holds with `abandoned`, and its monitor.
            let options = p.list(&[atom("link"), atom("monitor")]);
            let reference = p
                .call_bif(
                    "erts_internal",
                    "dist_spawn_request",
                    &[remote, target, options, atom("spawn_request")],
                )
                .unwrap();
            let frames = sent(p, &mut arena);
            let [(Control::SpawnRequest { req_id, .. }, _)] = frames.as_slice() else {
                panic!("expected one spawn request");
            };
            let req_id = *req_id;
            assert_eq!(
                p.call_bif("erlang", "spawn_request_abandon", &[reference])
                    .unwrap(),
                Eterm::TRUE
            );
            let reply = Control::SpawnReply { req_id, to: who.0, flags: 3, result: peer };
            put(p, &mut arena, reply, None);
            let frames = sent(p, &mut arena);
            let ended: Vec<_> = frames
                .iter()
                .map(|(frame, _)| match *frame {
                    Control::Exit { from, to, reason } => {
                        assert!(from == who.0 && same(to, peer));
                        reason
                    }
                    Control::DemonitorP { from, to_proc, reference } => {
                        assert!(from == who.0 && same(to_proc, peer));
                        assert!(same(reference, req_id));
                        atom("demonitor").0
                    }
                    _ => panic!("unexpected frame"),
                })
                .collect();
            assert_eq!(ended, [atom("abandoned").0, atom("demonitor").0]);
            let about = |m: Eterm| {
                m.is_tuple() && m.tuple_elems().iter().any(|&e| eq_exact(e, reference))
            };
            let left = p.receive(about, Some(Duration::from_millis(100)));
            assert!(left.is_none(), "{}", left.unwrap());
            assert_eq!(
                p.call_bif("erlang", "spawn_request_abandon", &[reference])
                    .unwrap(),
                Eterm::FALSE
            );

            // 4. A monitor asked for with an alias, and the other node answers with an error:
            // no monitor comes, so its alias goes with it (`{alias, demonitor}`), and a
            // message to the request's reference reaches no one.
            let alias = p.tuple(&[atom("alias"), atom("demonitor")]);
            let alias = p.list(&[alias]);
            let monitor = p.tuple(&[atom("monitor"), alias]);
            let options = p.list(&[monitor]);
            let reference = p
                .call_bif(
                    "erts_internal",
                    "dist_spawn_request",
                    &[remote, target, options, atom("spawn_request")],
                )
                .unwrap();
            let frames = sent(p, &mut arena);
            let [(Control::SpawnRequest { req_id, .. }, _)] = frames.as_slice() else {
                panic!("expected one spawn request");
            };
            let reply = Control::SpawnReply {
                req_id: *req_id,
                to: who.0,
                flags: 0,
                result: atom("badarg").0,
            };
            put(p, &mut arena, reply, None);
            let message = p
                .receive(
                    |m| m.is_tuple() && eq_exact(m.tuple_elems()[1], reference),
                    Some(Duration::from_secs(1)),
                )
                .expect("the error reply");
            assert_eq!(message.tuple_elems()[2], Eterm::ERROR);
            assert_eq!(message.tuple_elems()[3], atom("badarg"));
            p.call_bif("erlang", "send", &[reference, atom("to_the_alias")])
                .unwrap();
            let left = p.receive(|m| m == atom("to_the_alias"), Some(Duration::from_millis(100)));
            assert!(left.is_none(), "the alias outlived the monitor that never came");

            // 5. Served here: a peer that sends `{monitor, Opts}` gets a plain monitor, as in
            // OTP (`erts_parse_spawn_opts` accepts it; the tag acts on the requester's node).
            let req_id = arena.ext_ref(remote.0, 32, &[4, 5, 6]);
            let tag = arena.tuple(&[atom("tag").0, atom("t").0]);
            let monitor_opts = arena.list(&[tag]);
            let monitor = arena.tuple(&[atom("monitor").0, monitor_opts]);
            let request = Control::SpawnRequest {
                req_id,
                from: requester,
                group_leader: who.0,
                mfa,
                opts: arena.list(&[monitor]),
            };
            let mut body = vec![112];
            body.extend(etf::encode(request.to_term(&mut arena)).unwrap());
            body.extend(etf::encode(arena.list(&[atom("bye").0])).unwrap());
            let body = p.binary(&body);
            p.call_bif("erlang", "dist_ctrl_put_data", &[handle, body])
                .unwrap();
            let mut frames = Vec::new();
            let deadline = std::time::Instant::now() + Duration::from_secs(5);
            while frames.len() < 2 && std::time::Instant::now() < deadline {
                settle(p);
                frames.extend(sent(p, &mut arena).into_iter().map(|(frame, _)| frame));
            }
            let [Control::SpawnReply { req_id: r, flags, result, .. }, Control::MonitorPExit { from_proc, reason, .. }] =
                frames.as_slice()
            else {
                panic!("expected the reply and the 'DOWN': {}", frames.len());
            };
            assert!(same(*r, req_id) && *flags == 2, "monitor only: {flags}");
            assert!(*from_proc == *result && *reason == atom("bye").0);

            // 6. `group_leader/2` both ways (`DOP_GROUP_LEADER`, the leader first): sent for a
            // process of the other node, and taken by a process here when it handles its signals.
            let group_leader = p
                .call_bif("erlang", "group_leader", &[who, spawned])
                .unwrap();
            assert_eq!(group_leader, Eterm::TRUE);
            let frames = sent(p, &mut arena);
            let [(Control::GroupLeader { from, to }, None)] = frames.as_slice() else {
                panic!("expected one group leader frame: {}", frames.len());
            };
            assert!(*from == who.0 && same(*to, peer));
            let child = p.spawn(|c| {
                c.receive(|_| true, Some(Duration::from_secs(30)));
            });
            put(p, &mut arena, Control::GroupLeader { from: requester, to: child.0 }, None);
            let leader = p
                .call_bif("erlang", "process_info", &[child, atom("group_leader")])
                .unwrap()
                .tuple_elems()[1];
            assert_eq!(ext_pid_parts(leader), (remote, 7, 0, 32));
        },
        SpawnOpts::default(),
    );
    assert_eq!(outcome.term, Eterm::NORMAL, "{}", outcome.term);
}

#[test]
fn distribution_tcp_port_uses_inet_packet_four() {
    report_panics_to_stderr();
    beamrt::bif::link_all_bif_families();
    use beamrt::dist::{etf, Control, BEAMRT_DFLAGS};
    use beamrt::nif::heap::{self as nh, Heap};
    use std::io::Read as _;

    let _node_identity = NODE_IDENTITY.write().unwrap_or_else(|e| e.into_inner());
    let (tx, rx) = std::sync::mpsc::channel();
    // The peer sends and closes once a bystander is linked to the port.
    let (go_tx, go_rx) = std::sync::mpsc::channel();
    let peer = std::thread::spawn(move || {
        let (port, receiver) = rx.recv_timeout(Duration::from_secs(3)).unwrap();
        let mut stream = TcpStream::connect((std::net::Ipv4Addr::LOCALHOST, port)).unwrap();
        stream
            .set_read_timeout(Some(Duration::from_secs(3)))
            .unwrap();
        let mut header = [0u8; 4];
        stream.read_exact(&mut header).unwrap();
        let mut packet = vec![0; u32::from_be_bytes(header) as usize];
        stream.read_exact(&mut packet).unwrap();
        let mut arena = Heap::new();
        assert_eq!(packet[0], 112);
        let (control, used) = etf::decode_prefix(&packet[1..], &mut arena, false).unwrap();
        assert!(matches!(
            Control::from_term(control),
            Some(Control::RegSend { .. })
        ));
        assert_eq!(
            etf::decode(&packet[1 + used..], &mut arena).unwrap(),
            nh::mk_atom("from_runtime")
        );
        let control = Control::Send { to: receiver }.to_term(&mut arena);
        let mut body = vec![112];
        body.extend(etf::encode(control).unwrap());
        body.extend(etf::encode(nh::mk_atom("from_peer")).unwrap());
        go_rx.recv_timeout(Duration::from_secs(3)).unwrap();
        stream
            .write_all(&(body.len() as u32).to_be_bytes())
            .unwrap();
        stream.write_all(&body).unwrap();
        stream.shutdown(std::net::Shutdown::Write).unwrap();
        assert_eq!(stream.read(&mut header).unwrap(), 0);
    });

    let result = common::spawn_and_wait(
        move |p| {
            p.call_bif("erlang", "process_flag", &[atom("trap_exit"), Eterm::TRUE])
                .unwrap();
            let who = p.pid();
            assert!(scheduler::register_name(atom("net_kernel"), who));
            p.call_bif(
                "erlang",
                "setnode",
                &[atom("runtime_port@localhost"), Eterm::small(21)],
            )
            .unwrap();
            let name_bin = p.binary(b"tcp_inet");
            let name = p.tuple(&[atom("spawn_driver"), name_bin]);
            let listener = p
                .call_bif("erlang", "open_port", &[name, Eterm::NIL])
                .unwrap();
            assert_eq!(control(p, listener, 1, &[1, 1, 1]), [1]);
            assert_eq!(control(p, listener, 7, &[23, 0, 0, 0, 3]), [1]);
            let addr = control(p, listener, 6, &[4, 0, 0]);
            let port = u16::from_be_bytes([addr[1], addr[2]]);
            assert_eq!(control(p, listener, 27, &16u16.to_be_bytes()), [1]);
            tx.send((port, who.0)).unwrap();

            let accepting = control(p, listener, 26, &3000u32.to_be_bytes());
            let result = expect_inet(
                p,
                listener,
                u16::from_be_bytes([accepting[1], accepting[2]]),
            );
            assert_eq!(result.tuple_elems()[0], Eterm::OK);
            let connection = result.tuple_elems()[1];
            let remote = atom("remote_port@localhost");
            let opts = p.tuple(&[Eterm::small(BEAMRT_DFLAGS as i64), Eterm::small(22)]);
            let connected = p
                .call_bif(
                    "erts_internal",
                    "create_dist_channel",
                    &[remote, connection, opts],
                )
                .unwrap();
            assert_eq!(connected.tuple_elems()[0], Eterm::OK);
            assert_eq!(control(p, connection, 7, &[22, 0, 0, 0, 1]), [1]);
            let address = p.tuple(&[atom("receiver"), remote]);
            p.call_bif("erlang", "send", &[address, atom("from_runtime")])
                .unwrap();
            let bystander = link_bystander(p, connection);
            go_tx.send(()).unwrap();
            p.receive(|m| m == atom("from_peer"), Some(Duration::from_secs(3)))
                .expect("distribution packet over TCP");
            // As OTP 29.1.2 (`probe/eof/eofp.erl`): the peer's EOF ends the port `normal`, and
            // its owner, which traps exits, gets `{tcp_closed, Port}` and no exit signal.
            p.receive(
                |m| m.is_tuple() && m.tuple_elems() == [atom("tcp_closed"), connection],
                Some(Duration::from_secs(3)),
            )
            .expect("tcp_closed on EOF");
            let deadline = std::time::Instant::now() + Duration::from_secs(3);
            while p.call_bif("erlang", "port_info", &[connection]).unwrap() != Eterm::UNDEFINED {
                assert!(std::time::Instant::now() < deadline, "the port ends on EOF");
                p.receive(|_| false, Some(Duration::from_millis(10)));
            }
            let exit = p.receive(
                |m| m.is_tuple() && m.tuple_elems().first() == Some(&atom("EXIT")),
                Some(Duration::from_millis(200)),
            );
            if let Some(m) = exit {
                panic!("the owner gets no exit signal: {m}");
            }
            // Another linked process that traps exits gets `{'EXIT', Port, normal}`.
            assert_eq!(bystander_exit(p, bystander), Eterm::NORMAL);
        },
        SpawnOpts::default(),
    );
    assert_eq!(result.term, Eterm::NORMAL, "{}", result.term);
    peer.join().unwrap();
}

/// Starts a process that traps exits, links to `port` and reports the port's exit reason to
/// `p` as `{bystander, Pid, Reason}`; returns once it is linked.
fn link_bystander(p: &mut Proc, port: Eterm) -> Eterm {
    let parent = p.pid();
    let opts = SpawnOpts {
        trap_exit: true,
        ..SpawnOpts::default()
    };
    let pid = scheduler::spawn_rust(
        checked(parent, move |q| {
            q.call_bif("erlang", "link", &[port]).unwrap();
            let me = q.pid();
            let linked = q.tuple(&[atom("linked"), me]);
            q.call_bif("erlang", "send", &[parent, linked]).unwrap();
            let exit = q
                .receive(
                    |m| m.is_tuple() && m.tuple_elems()[..2] == [atom("EXIT"), port],
                    Some(Duration::from_secs(5)),
                )
                .expect("the port's exit");
            let report = q.tuple(&[atom("bystander"), me, exit.tuple_elems()[2]]);
            q.call_bif("erlang", "send", &[parent, report]).unwrap();
        }),
        opts,
        None,
    );
    p.receive(
        |m| m.is_tuple() && m.tuple_elems() == [atom("linked"), pid],
        Some(Duration::from_secs(3)),
    )
    .expect("the bystander links to the port");
    pid
}

fn bystander_exit(p: &mut Proc, bystander: Eterm) -> Eterm {
    p.receive(
        |m| m.is_tuple() && m.tuple_elems()[..2] == [atom("bystander"), bystander],
        Some(Duration::from_secs(5)),
    )
    .expect("the bystander's report")
    .tuple_elems()[2]
}

/// A read error on an active TCP port (`econnreset` with `show_econnreset`) ends the port with
/// the error, as OTP 29.1.2's `tcp_recv_error` (`driver_exit(port, err)`): the owner, which
/// traps exits, gets `{tcp_error, Port, econnreset}` and `{tcp_closed, Port}` and no exit
/// signal; another linked process that traps exits gets `{'EXIT', Port, econnreset}`.
#[test]
fn tcp_read_error_ends_the_port_with_the_error() {
    report_panics_to_stderr();
    let (tx, rx) = std::sync::mpsc::channel();
    let (go_tx, go_rx) = std::sync::mpsc::channel::<()>();
    let peer = std::thread::spawn(move || {
        let port = rx.recv_timeout(Duration::from_secs(3)).unwrap();
        let stream = TcpStream::connect((std::net::Ipv4Addr::LOCALHOST, port)).unwrap();
        go_rx.recv_timeout(Duration::from_secs(3)).unwrap();
        // Closing with a zero linger time resets the connection.
        use std::os::fd::AsRawFd as _;
        let linger = libc::linger { l_onoff: 1, l_linger: 0 };
        let set = unsafe {
            libc::setsockopt(
                stream.as_raw_fd(),
                libc::SOL_SOCKET,
                libc::SO_LINGER,
                (&raw const linger).cast(),
                std::mem::size_of::<libc::linger>() as libc::socklen_t,
            )
        };
        assert_eq!(set, 0);
        drop(stream);
    });
    let result = common::spawn_and_wait(
        move |p| {
            p.call_bif("erlang", "process_flag", &[atom("trap_exit"), Eterm::TRUE])
                .unwrap();
            let protocol = p.binary(b"tcp_inet");
            let name = p.tuple(&[atom("spawn_driver"), protocol]);
            let listener = p
                .call_bif("erlang", "open_port", &[name, Eterm::NIL])
                .unwrap();
            assert_eq!(control(p, listener, 1, &[1, 1, 1]), [1]);
            let addr = control(p, listener, 6, &[4, 0, 0]);
            let port = u16::from_be_bytes([addr[1], addr[2]]);
            assert_eq!(control(p, listener, 27, &16u16.to_be_bytes()), [1]);
            tx.send(port).unwrap();
            let accept = control(p, listener, 26, &3000u32.to_be_bytes());
            let result = expect_inet(p, listener, u16::from_be_bytes([accept[1], accept[2]]));
            assert_eq!(result.tuple_elems()[0], Eterm::OK);
            let session = result.tuple_elems()[1];
            // `show_econnreset`, then `{active, true}`.
            assert_eq!(control(p, session, 7, &[39, 0, 0, 0, 1]), [1]);
            assert_eq!(control(p, session, 7, &[22, 0, 0, 0, 1]), [1]);
            let bystander = link_bystander(p, session);
            go_tx.send(()).unwrap();
            let error = p.receive(
                |m| m.is_tuple() && m.tuple_elems().first() == Some(&atom("tcp_error")),
                Some(Duration::from_secs(3)),
            );
            assert_eq!(
                error.map(|m| m.tuple_elems().to_vec()),
                Some(vec![atom("tcp_error"), session, atom("econnreset")])
            );
            p.receive(
                |m| m.is_tuple() && m.tuple_elems() == [atom("tcp_closed"), session],
                Some(Duration::from_secs(3)),
            )
            .expect("tcp_closed after the error");
            assert_eq!(bystander_exit(p, bystander), atom("econnreset"));
            let exit = p.receive(
                |m| m.is_tuple() && m.tuple_elems().first() == Some(&atom("EXIT")),
                Some(Duration::from_millis(200)),
            );
            if let Some(m) = exit {
                panic!("the owner gets no exit signal: {m}");
            }
        },
        SpawnOpts::default(),
    );
    assert_eq!(result.term, Eterm::NORMAL, "{}", result.term);
    peer.join().unwrap();
}

/// A frame the node cannot act on takes the connection down by killing its controller, as
/// OTP's `erts_kill_dist_connection`: the port's links see `killed` (OTP 29.1.2 gives the
/// owner `{'EXIT', Port, killed}` for a `{9999, bad}` control message on a `setnode/3` port),
/// not the reason the end of the socket gives (`distribution_tcp_port_uses_inet_packet_four`).
#[test]
fn distribution_tcp_port_bad_frame_kills_the_controller() {
    report_panics_to_stderr();
    beamrt::bif::link_all_bif_families();
    use beamrt::dist::{etf, BEAMRT_DFLAGS};
    use beamrt::nif::heap::{self as nh, Heap};
    use std::io::Read as _;

    let _node_identity = NODE_IDENTITY.write().unwrap_or_else(|e| e.into_inner());
    let (tx, rx) = std::sync::mpsc::channel::<u16>();
    let peer = std::thread::spawn(move || {
        let port = rx.recv_timeout(Duration::from_secs(3)).unwrap();
        let mut stream = TcpStream::connect((std::net::Ipv4Addr::LOCALHOST, port)).unwrap();
        stream
            .set_read_timeout(Some(Duration::from_secs(3)))
            .unwrap();
        let mut arena = Heap::new();
        let code = arena.int(9999);
        let control = arena.tuple(&[code, nh::mk_atom("bad")]);
        let mut body = vec![112];
        body.extend(etf::encode(control).unwrap());
        stream
            .write_all(&(body.len() as u32).to_be_bytes())
            .unwrap();
        stream.write_all(&body).unwrap();
        // The node closes the connection: EOF here, not a read timeout.
        let mut rest = Vec::new();
        stream.read_to_end(&mut rest).unwrap();
    });

    let result = common::spawn_and_wait(
        move |p| {
            p.call_bif("erlang", "process_flag", &[atom("trap_exit"), Eterm::TRUE])
                .unwrap();
            let who = p.pid();
            assert!(scheduler::register_name(atom("net_kernel"), who));
            p.call_bif(
                "erlang",
                "setnode",
                &[atom("runtime_bad@localhost"), Eterm::small(23)],
            )
            .unwrap();
            let name_bin = p.binary(b"tcp_inet");
            let name = p.tuple(&[atom("spawn_driver"), name_bin]);
            let listener = p
                .call_bif("erlang", "open_port", &[name, Eterm::NIL])
                .unwrap();
            assert_eq!(control(p, listener, 1, &[1, 1, 1]), [1]);
            assert_eq!(control(p, listener, 7, &[23, 0, 0, 0, 3]), [1]);
            let addr = control(p, listener, 6, &[4, 0, 0]);
            let port = u16::from_be_bytes([addr[1], addr[2]]);
            assert_eq!(control(p, listener, 27, &16u16.to_be_bytes()), [1]);
            tx.send(port).unwrap();

            let accepting = control(p, listener, 26, &3000u32.to_be_bytes());
            let result = expect_inet(
                p,
                listener,
                u16::from_be_bytes([accepting[1], accepting[2]]),
            );
            assert_eq!(result.tuple_elems()[0], Eterm::OK);
            let connection = result.tuple_elems()[1];
            let remote = atom("remote_bad@localhost");
            let opts = p.tuple(&[Eterm::small(BEAMRT_DFLAGS as i64), Eterm::small(24)]);
            let connected = p
                .call_bif(
                    "erts_internal",
                    "create_dist_channel",
                    &[remote, connection, opts],
                )
                .unwrap();
            assert_eq!(connected.tuple_elems()[0], Eterm::OK);
            assert_eq!(control(p, connection, 7, &[22, 0, 0, 0, 1]), [1]);
            let exit = p
                .receive(
                    |m| {
                        m.is_tuple()
                            && m.tuple_elems().len() == 3
                            && m.tuple_elems()[..2] == [atom("EXIT"), connection]
                    },
                    Some(Duration::from_secs(3)),
                )
                .map(|m| m.tuple_elems()[2]);
            assert_eq!(exit, Some(atom("killed")), "the controller's exit");
        },
        SpawnOpts::default(),
    );
    assert_eq!(result.term, Eterm::NORMAL, "{}", result.term);
    peer.join().unwrap();
}

#[test]
#[ignore = "requires an installed OTP 29.1.2 (BEAMC_OTP29)"]
fn otp29_beamfile_metadata_parity() {
    report_panics_to_stderr();
    use std::path::PathBuf;
    use std::process::Command;

    let otp = PathBuf::from(std::env::var_os("BEAMC_OTP29").expect("set BEAMC_OTP29"));
    let beam = std::fs::read_dir(otp.join("lib"))
        .unwrap()
        .filter_map(Result::ok)
        .map(|entry| entry.path().join("ebin").join("crypto.beam"))
        .find(|entry| entry.is_file())
        .expect("installed crypto.beam");
    let reference = Command::new(otp.join("bin/erl"))
        .args(["+S", "2", "-noshell", "-eval"])
        .arg(
            "{ok,B}=file:read_file(os:getenv(\"TEST_BEAM\")), \
             D=erts_internal:beamfile_module_md5(B), \
             C=erts_internal:beamfile_chunk(B,\"Code\"), \
             io:format(standard_io,\"~s ~p\",[binary:encode_hex(D),byte_size(C)]), halt().",
        )
        .env("TEST_BEAM", &beam)
        .env("ERL_CRASH_DUMP", "/dev/null")
        .output()
        .unwrap();
    assert!(reference.status.success());
    let output = String::from_utf8(reference.stdout).unwrap();
    let expected = output.lines().last().unwrap().to_owned();
    let contents = std::fs::read(beam).unwrap();
    let result = common::spawn_and_wait(
        move |p| {
            let beam = p.binary(&contents);
            let digest = p
                .call_bif("erts_internal", "beamfile_module_md5", &[beam])
                .unwrap();
            let digest: String = beamrt::binary::as_bytes(digest)
                .unwrap()
                .iter()
                .map(|byte| format!("{byte:02X}"))
                .collect();
            let tag = p.list(&[
                Eterm::small(67),
                Eterm::small(111),
                Eterm::small(100),
                Eterm::small(101),
            ]);
            let chunk = p
                .call_bif("erts_internal", "beamfile_chunk", &[beam, tag])
                .unwrap();
            let chunk = beamrt::binary::as_bytes(chunk).unwrap();
            assert_eq!(format!("{digest} {}", chunk.len()), expected);
            let non_beam = p.binary(b"FOR1");
            assert_eq!(
                p.call_bif("erts_internal", "beamfile_module_md5", &[non_beam])
                    .unwrap(),
                Eterm::UNDEFINED
            );
        },
        SpawnOpts::default(),
    );
    assert_eq!(result.term, Eterm::NORMAL, "{}", result.term);
}

#[test]
fn process_info_for_an_unnamed_process_matches_otp() {
    report_panics_to_stderr();
    let result = common::spawn_and_wait(
        |p| {
            let pid = p.pid();
            let name = atom("registered_name");
            assert_eq!(
                p.call_bif("erlang", "process_info", &[pid, name]).unwrap(),
                Eterm::NIL
            );
            let keys = p.list(&[name, atom("dictionary")]);
            let info = p.call_bif("erlang", "process_info", &[pid, keys]).unwrap();
            assert_eq!(info.head().tuple_elems(), &[name, Eterm::NIL]);
            assert_eq!(
                info.tail().head().tuple_elems(),
                &[atom("dictionary"), Eterm::NIL]
            );
        },
        SpawnOpts::default(),
    );
    assert_eq!(result.term, Eterm::NORMAL, "{}", result.term);
}

/// How the owner of a TCP port with queued output ends it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum OwnerEnd {
    /// The owner returns (exits `normal`).
    Normal,
    /// Another process exits the owner with `shutdown`.
    Shutdown,
    /// The owner sends the port `exit(Port, kill)`.
    KillPort,
}

/// The scenario of [`queued_output_after_owner_end`].
#[derive(Clone, Copy, Debug)]
struct Flush {
    end: OwnerEnd,
    /// `{active, true}` on the server socket.
    active: bool,
    /// The peer sends data the server never reads itself: some before the server sends,
    /// more after the owner is gone (while the port flushes).
    peer_sends: bool,
    /// Send through `port_command` with the default watermarks (the port goes busy) and
    /// `{send_timeout, 200}`, `{send_timeout_close, true}`, instead of `prim_inet:send`
    /// below a 64 MiB high watermark.
    busy_send_timeout_close: bool,
    /// The peer shuts down its sending side once the owner is gone, before it reads.
    peer_shutdown_write: bool,
    /// How long the peer waits after the owner ended before it reads.
    read_after: Duration,
}

impl Flush {
    fn new(end: OwnerEnd) -> Self {
        Flush {
            end,
            active: false,
            peer_sends: false,
            busy_send_timeout_close: false,
            peer_shutdown_write: false,
            read_after: Duration::from_millis(200),
        }
    }
}

const QUEUED_TOTAL: usize = 32 << 20;

/// What the peer read, and how its stream ended (`Ok` at end of stream, else the error).
struct PeerRead {
    got: Vec<u8>,
    end: std::io::Result<()>,
}

/// Accepts one connection, sends `QUEUED_TOTAL` bytes, far more than the socket buffers
/// hold, so most of it is still in the driver queue after the send is answered (or, with
/// `busy_send_timeout_close`, while it waits), ends the owner as `f.end` says, and only
/// then lets the peer read to the end of the stream.
fn queued_output_after_owner_end(f: Flush) -> PeerRead {
    let _node_identity = NODE_IDENTITY.read().unwrap_or_else(|e| e.into_inner());
    let (tx, rx) = std::sync::mpsc::channel();
    let (ended_tx, ended_rx) = std::sync::mpsc::channel::<()>();
    let peer = std::thread::spawn(move || {
        use std::io::Read as _;
        let port = rx.recv_timeout(Duration::from_secs(5)).unwrap();
        let mut stream = TcpStream::connect((std::net::Ipv4Addr::LOCALHOST, port)).unwrap();
        // While the connection is up: macOS refuses it (`EINVAL`) once both ends are shut down.
        stream.set_read_timeout(Some(Duration::from_secs(10))).unwrap();
        if f.peer_sends {
            stream.write_all(&[b'r'; 1000]).unwrap();
        }
        ended_rx.recv_timeout(Duration::from_secs(30)).unwrap();
        if f.peer_sends {
            stream.write_all(b"late").unwrap();
        }
        if f.peer_shutdown_write {
            stream.shutdown(std::net::Shutdown::Write).unwrap();
        }
        std::thread::sleep(f.read_after);
        let mut got = Vec::with_capacity(QUEUED_TOTAL);
        let end = stream.read_to_end(&mut got).map(|_| ());
        PeerRead { got, end }
    });
    let owner_body = move |p: &mut Proc| {
        let protocol = p.binary(b"tcp_inet");
        let name = p.tuple(&[atom("spawn_driver"), protocol]);
        let listener = p
            .call_bif("erlang", "open_port", &[name, Eterm::NIL])
            .unwrap();
        assert_eq!(control(p, listener, 1, &[1, 1, 1]), [1]);
        let addr = control(p, listener, 6, &[4, 0, 0]);
        let port = u16::from_be_bytes([addr[1], addr[2]]);
        assert_eq!(control(p, listener, 27, &16u16.to_be_bytes()), [1]);
        tx.send(port).unwrap();
        let accept = control(p, listener, 26, &5000u32.to_be_bytes());
        let result = expect_inet(p, listener, u16::from_be_bytes([accept[1], accept[2]]));
        assert_eq!(result.tuple_elems()[0], Eterm::OK);
        let session = result.tuple_elems()[1];
        if f.active {
            assert_eq!(control(p, session, 7, &[22, 0, 0, 0, 1]), [1]);
        }
        if f.peer_sends {
            // The peer's first bytes are in before the owner sends.
            std::thread::sleep(Duration::from_millis(100));
        }
        let data: Vec<u8> = (0..QUEUED_TOTAL).map(|i| (i % 251) as u8).collect();
        if f.busy_send_timeout_close {
            // `{send_timeout, 200}`, `{send_timeout_close, true}`.
            assert_eq!(control(p, session, 7, &[30, 0, 0, 0, 200, 35, 0, 0, 0, 1]), [1]);
            // Two `prim_inet:send/3` commands (a 16-bit header size, the reference in
            // external format, the data). The first is written in part and queued; the
            // second finds the queue above the high watermark (`tcp_sendv`): the port goes
            // busy, its answer waits and its `send_timeout` starts.
            let (first, last) = data.split_at(QUEUED_TOTAL - 5);
            for part in [first, last] {
                let reference = p.call_bif("erlang", "make_ref", &[]).unwrap();
                let header = p.call_bif("erlang", "term_to_binary", &[reference]).unwrap();
                let header = beamrt::binary::as_bytes(header).unwrap().to_vec();
                let mut command = (header.len() as u16).to_be_bytes().to_vec();
                command.extend_from_slice(&header);
                command.extend_from_slice(part);
                let command = p.binary(&command);
                assert_eq!(
                    p.call_bif("erlang", "port_command", &[session, command]).unwrap(),
                    Eterm::TRUE
                );
            }
        } else {
            // `{high_watermark, 64 MiB}`, `{low_watermark, 32 MiB}`: the send is queued
            // without making the port busy, so it answers `ok` at once (as in OTP).
            assert_eq!(control(p, session, 7, &[27, 4, 0, 0, 0, 28, 2, 0, 0, 0]), [1]);
            let data = p.binary(&data);
            assert_eq!(
                p.call_bif("prim_inet", "send", &[session, data]).unwrap(),
                Eterm::OK
            );
        }
        session
    };
    let end = f.end;
    match end {
        OwnerEnd::Normal | OwnerEnd::KillPort => {
            let result = common::spawn_and_wait(
                move |p| {
                    if end == OwnerEnd::KillPort {
                        // The port's `killed` exit signal must not end the owner here.
                        p.call_bif("erlang", "process_flag", &[atom("trap_exit"), Eterm::TRUE])
                            .unwrap();
                    }
                    let session = owner_body(p);
                    if end == OwnerEnd::KillPort {
                        p.call_bif("erlang", "exit", &[session, atom("kill")])
                            .unwrap();
                    }
                },
                SpawnOpts::default(),
            );
            assert_eq!(result.term, Eterm::NORMAL, "{}", result.term);
        }
        OwnerEnd::Shutdown => {
            let result = common::spawn_and_wait(
                move |p| {
                    let parent = p.pid();
                    let owner = p.spawn(
                        checked(parent, move |q| {
                            owner_body(q);
                            let me = q.pid();
                            let sent = q.tuple(&[atom("sent"), me]);
                            q.call_bif("erlang", "send", &[parent, sent]).unwrap();
                            // Returns once the exit signal is pending; the body then ends with it.
                            while q.receive_any_or_exit().is_some() {}
                        }),
                    );
                    p.call_bif("erlang", "monitor", &[atom("process"), owner])
                        .unwrap();
                    p.receive(
                        |m| m.is_tuple() && m.tuple_elems() == [atom("sent"), owner],
                        Some(Duration::from_secs(10)),
                    )
                    .expect("the owner sent");
                    p.call_bif("erlang", "exit", &[owner, atom("shutdown")])
                        .unwrap();
                    let down = p
                        .receive(
                            |m| {
                                // A reference is boxed: match the DOWN by its pid.
                                m.is_tuple()
                                    && m.tuple_elems().len() == 5
                                    && m.tuple_elems()[0] == atom("DOWN")
                                    && m.tuple_elems()[3] == owner
                            },
                            Some(Duration::from_secs(10)),
                        )
                        .expect("the owner exits");
                    assert_eq!(down.tuple_elems()[4], atom("shutdown"));
                },
                SpawnOpts::default(),
            );
            assert_eq!(result.term, Eterm::NORMAL, "{}", result.term);
        }
    }
    ended_tx.send(()).unwrap();
    peer.join().unwrap()
}

fn assert_all_queued_output(read: &PeerRead) {
    assert!(read.end.is_ok(), "the stream ends with a FIN: {:?}", read.end);
    assert_eq!(read.got.len(), QUEUED_TOTAL, "bytes the peer read before end of stream");
    assert!(
        read.got.iter().enumerate().all(|(i, b)| *b == (i % 251) as u8),
        "the stream is the bytes sent, in order"
    );
}

/// OTP 29.1.2 (`erts_deliver_port_exit`, `flush_port`, `tcp_inet_flush`): a TCP port whose
/// owner exits with output still queued writes the queue out before the socket closes, so
/// data `gen_tcp:send` answered `ok` for reaches the peer (Weft: the last chunk of a
/// chunked HTTP response, sent just before the connection process stopped, was lost).
#[test]
fn queued_tcp_output_is_flushed_when_the_owner_exits_normally() {
    report_panics_to_stderr();
    assert_all_queued_output(&queued_output_after_owner_end(Flush::new(OwnerEnd::Normal)));
}

/// The same when the owner is exited by another process (any reason but `kill`).
#[test]
fn queued_tcp_output_is_flushed_when_the_owner_is_exited() {
    report_panics_to_stderr();
    assert_all_queued_output(&queued_output_after_owner_end(Flush::new(OwnerEnd::Shutdown)));
}

/// `exit(Port, kill)` ends the port at once: the queue is discarded (`erts_deliver_port_exit`
/// terminates without flushing for `kill`).
#[test]
fn queued_tcp_output_is_discarded_when_the_port_is_killed() {
    report_panics_to_stderr();
    let read = queued_output_after_owner_end(Flush::new(OwnerEnd::KillPort));
    assert!(read.got.len() < QUEUED_TOTAL, "read {} of {QUEUED_TOTAL}", read.got.len());
}

/// An active socket goes on reading while it flushes (nothing changes for a closing port
/// in ERTS), so what the peer sends meanwhile does not turn the final close into a reset:
/// the peer reads everything and then a FIN. OTP 29.1.2 gives 33,554,437 of 33,554,437
/// bytes and `closed` here; with `{active, false}` or `once` it reads nothing and resets.
#[test]
fn queued_tcp_output_of_an_active_socket_is_flushed_while_the_peer_sends() {
    report_panics_to_stderr();
    let mut f = Flush::new(OwnerEnd::Normal);
    f.active = true;
    f.peer_sends = true;
    assert_all_queued_output(&queued_output_after_owner_end(f));
}

/// A busy send's `send_timeout` still runs while the port flushes and, with
/// `send_timeout_close`, closes the socket (`tcp_inet_send_timeout`): a peer that stops
/// reading cannot keep the port and its descriptor forever.
#[test]
fn flushing_tcp_port_closes_on_send_timeout_close() {
    report_panics_to_stderr();
    let mut f = Flush::new(OwnerEnd::Normal);
    f.busy_send_timeout_close = true;
    f.read_after = Duration::from_millis(1500);
    let read = queued_output_after_owner_end(f);
    assert!(
        read.got.len() < QUEUED_TOTAL,
        "the send timeout closed the socket before the queue was written: read {} of {QUEUED_TOTAL}",
        read.got.len()
    );
    if let Err(e) = &read.end {
        assert!(
            !matches!(e.kind(), std::io::ErrorKind::WouldBlock | std::io::ErrorKind::TimedOut),
            "the stream ends (FIN or reset), it does not stall: {e}"
        );
    }
}

/// The end of the peer's stream reaches a flushing active socket with `exit_on_close`:
/// ERTS's `driver_exit` (`tcp_recv_closed`) on a `ERTS_PORT_SFLG_CLOSING` port terminates
/// it at once, its queue unwritten (`driver_failure_term`). OTP 29.1.2: the peer, which
/// shut down writing and reads later, gets 2,614,080 of 33,554,437 bytes and `closed`.
#[test]
fn flushing_active_tcp_port_ends_when_the_peer_shuts_down_writing() {
    report_panics_to_stderr();
    let mut f = Flush::new(OwnerEnd::Normal);
    f.active = true;
    f.peer_shutdown_write = true;
    f.read_after = Duration::from_millis(500);
    let read = queued_output_after_owner_end(f);
    assert!(read.got.len() < QUEUED_TOTAL, "read {} of {QUEUED_TOTAL}", read.got.len());
    if let Err(e) = &read.end {
        assert!(
            !matches!(e.kind(), std::io::ErrorKind::WouldBlock | std::io::ErrorKind::TimedOut),
            "the stream ends (FIN or reset), it does not stall: {e}"
        );
    }
}

/// A passive socket does not read the peer's end of stream while it flushes, so it writes
/// its queue out (OTP 29.1.2: 33,554,437 of 33,554,437 bytes, then `closed`).
#[test]
fn flushing_passive_tcp_port_writes_out_after_the_peer_shuts_down_writing() {
    report_panics_to_stderr();
    let mut f = Flush::new(OwnerEnd::Normal);
    f.peer_shutdown_write = true;
    assert_all_queued_output(&queued_output_after_owner_end(f));
}
