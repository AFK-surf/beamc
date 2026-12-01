//! Runtime-side tests for the native inet port lifecycle and fd readiness.

use beamrt::atom::atom;
use beamrt::{scheduler, Eterm, Proc, SpawnOpts};
use std::io::Write as _;
use std::net::TcpStream;
use std::time::Duration;

const MAGIC: i64 = 0x03f1_a300;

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
    let result = scheduler::spawn_and_wait(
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
    let result = scheduler::spawn_and_wait(
        |p| {
            let driver = p.binary(b"tcp_inet");
            let name = p.tuple(&[atom("spawn_driver"), driver]);
            let port = p
                .call_bif("erlang", "open_port", &[name, Eterm::NIL])
                .unwrap();
            let reference = p
                .call_bif("erlang", "monitor", &[atom("port"), port])
                .unwrap();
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
