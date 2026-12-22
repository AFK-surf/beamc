//! OTP 29 External Term Format and Erlang Distribution Protocol
//! (Track 5: opus-nif-dist-ets).
//!
//! * [`etf`] — ETF v131 encoder/decoder (incl. zlib-compressed tag 80).
//! * [`epmd`] — EPMD client (`ALIVE2_REQ`, `PORT_PLEASE2_REQ`, `NAMES_REQ`).
//! * [`handshake_initiate`] / [`handshake_accept`] — distribution handshake
//!   version 6 (OTP 23+ `N` names, 64-bit flags, MD5 cookie challenge).
//! * [`Connection`] — 4-byte framed pass-through (`'p'`) messages with
//!   automatic tick replies and a background ticker.
//! * [`Control`] — every control message used by `erpc`, `pg`, links and
//!   monitors (`REG_SEND`, `SEND_SENDER`, `LINK`, `EXIT2`, `MONITOR_P`,
//!   `DEMONITOR_P`, `MONITOR_P_EXIT`, `SPAWN_REQUEST`/`SPAWN_REPLY`, payload
//!   variants, `ALIAS_SEND`, `UNLINK_ID`…).
//! * [`Node::erpc_call`] — `erpc:call/4` against a remote `beam.smp`.
//! * [`PgScope`] — `pg` scope peer speaking OTP 29's `data_publisher` protocol.

pub(crate) mod control;
pub(crate) mod node_monitor;
pub mod etf;
pub mod md5;
pub mod zlib;

use crate::nif::atom;
use crate::nif::heap::{self, Heap, OwnedTerm, Term, View, NIL};
use std::collections::{HashMap, VecDeque};
use std::io::{self, Read, Write};
use std::net::{TcpListener, TcpStream, ToSocketAddrs};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Duration;

// ---------------------------------------------------------------------------
// Local node identity
// ---------------------------------------------------------------------------

// Low word is the atom ID. Zero creation identifies a non-distributed runtime.
pub(crate) static IDENTITY: AtomicU64 = AtomicU64::new(0);

/// `(node(), creation)` of this runtime.
pub fn local_node_identity() -> (Term, u32) {
    let id = IDENTITY.load(Ordering::Acquire);
    if id == 0 {
        return (crate::atom!("nonode@nohost").0, 0);
    }
    (crate::Eterm::from_atom(id as u32).0, (id >> 32) as u32)
}

/// Sets `node()` / creation (done by [`Node::start`] for the primary node).
pub fn set_local_node(name: &str, creation: u32) {
    let id = crate::atom::intern(name);
    IDENTITY.store(
        u64::from(id) | (u64::from(creation) << 32),
        Ordering::Release,
    );
}

// ---------------------------------------------------------------------------
// Flags
// ---------------------------------------------------------------------------

pub const DFLAG_PUBLISHED: u64 = 0x01;
pub const DFLAG_ATOM_CACHE: u64 = 0x02;
pub const DFLAG_EXTENDED_REFERENCES: u64 = 0x04;
pub const DFLAG_DIST_MONITOR: u64 = 0x08;
pub const DFLAG_FUN_TAGS: u64 = 0x10;
pub const DFLAG_DIST_MONITOR_NAME: u64 = 0x20;
pub const DFLAG_HIDDEN_ATOM_CACHE: u64 = 0x40;
pub const DFLAG_NEW_FUN_TAGS: u64 = 0x80;
pub const DFLAG_EXTENDED_PIDS_PORTS: u64 = 0x100;
pub const DFLAG_EXPORT_PTR_TAG: u64 = 0x200;
pub const DFLAG_BIT_BINARIES: u64 = 0x400;
pub const DFLAG_NEW_FLOATS: u64 = 0x800;
pub const DFLAG_UNICODE_IO: u64 = 0x1000;
pub const DFLAG_DIST_HDR_ATOM_CACHE: u64 = 0x2000;
pub const DFLAG_SMALL_ATOM_TAGS: u64 = 0x4000;
pub const DFLAG_UTF8_ATOMS: u64 = 0x10000;
pub const DFLAG_MAP_TAG: u64 = 0x20000;
pub const DFLAG_BIG_CREATION: u64 = 0x40000;
pub const DFLAG_SEND_SENDER: u64 = 0x80000;
pub const DFLAG_BIG_SEQTRACE_LABELS: u64 = 0x100000;
pub const DFLAG_EXIT_PAYLOAD: u64 = 0x400000;
pub const DFLAG_FRAGMENTS: u64 = 0x800000;
pub const DFLAG_HANDSHAKE_23: u64 = 0x1000000;
pub const DFLAG_UNLINK_ID: u64 = 0x2000000;
pub const DFLAG_MANDATORY_25_DIGEST: u64 = 0x4000000;
pub const DFLAG_SPAWN: u64 = 1 << 32;
pub const DFLAG_NAME_ME: u64 = 2 << 32;
pub const DFLAG_V4_NC: u64 = 4 << 32;
pub const DFLAG_ALIAS: u64 = 8 << 32;

pub const MANDATORY_DFLAGS_25: u64 = DFLAG_EXTENDED_REFERENCES
    | DFLAG_FUN_TAGS
    | DFLAG_EXTENDED_PIDS_PORTS
    | DFLAG_NEW_FUN_TAGS
    | DFLAG_EXPORT_PTR_TAG
    | DFLAG_BIT_BINARIES
    | DFLAG_NEW_FLOATS
    | DFLAG_UTF8_ATOMS
    | DFLAG_MAP_TAG
    | DFLAG_BIG_CREATION
    | DFLAG_HANDSHAKE_23;
pub const MANDATORY_DFLAGS_26: u64 = DFLAG_V4_NC | DFLAG_UNLINK_ID;
pub const DFLAGS_MANDATORY: u64 = MANDATORY_DFLAGS_25 | MANDATORY_DFLAGS_26;

/// Capabilities advertised by beamrt (no atom cache, no fragments: plain pass-through framing).
pub const BEAMRT_DFLAGS: u64 = DFLAGS_MANDATORY
    | DFLAG_MANDATORY_25_DIGEST
    | DFLAG_PUBLISHED
    | DFLAG_DIST_MONITOR
    | DFLAG_DIST_MONITOR_NAME
    | DFLAG_UNICODE_IO
    | DFLAG_SMALL_ATOM_TAGS
    | DFLAG_SEND_SENDER
    | DFLAG_BIG_SEQTRACE_LABELS
    | DFLAG_EXIT_PAYLOAD
    | DFLAG_SPAWN
    | DFLAG_ALIAS;

/// Highest/lowest supported distribution protocol version.
pub const DIST_VERSION: u16 = 6;

// ---------------------------------------------------------------------------
// Errors
// ---------------------------------------------------------------------------

#[derive(Debug)]
pub enum DistError {
    Io(io::Error),
    Epmd(String),
    Handshake(String),
    BadCookie,
    Protocol(String),
    Etf(etf::EtfError),
    Remote(String),
}

impl core::fmt::Display for DistError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{self:?}")
    }
}
impl std::error::Error for DistError {}

impl From<io::Error> for DistError {
    fn from(e: io::Error) -> Self {
        DistError::Io(e)
    }
}
impl From<etf::EtfError> for DistError {
    fn from(e: etf::EtfError) -> Self {
        DistError::Etf(e)
    }
}

// ---------------------------------------------------------------------------
// EPMD client
// ---------------------------------------------------------------------------

pub mod epmd {
    use super::*;

    pub const EPMD_PORT: u16 = 4369;
    pub const ALIVE2_REQ: u8 = 120;
    pub const ALIVE2_RESP: u8 = 121;
    pub const ALIVE2_X_RESP: u8 = 118;
    pub const PORT_PLEASE2_REQ: u8 = 122;
    pub const PORT2_RESP: u8 = 119;
    pub const NAMES_REQ: u8 = 110;

    /// A node entry returned by `PORT_PLEASE2_REQ`.
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct NodeInfo {
        pub port: u16,
        pub node_type: u8,
        pub protocol: u8,
        pub highest: u16,
        pub lowest: u16,
        pub name: String,
        pub extra: Vec<u8>,
    }

    fn epmd_port() -> u16 {
        std::env::var("ERL_EPMD_PORT")
            .ok()
            .and_then(|p| p.parse().ok())
            .unwrap_or(EPMD_PORT)
    }

    fn connect(host: &str) -> io::Result<TcpStream> {
        let addrs: Vec<_> = (host, epmd_port()).to_socket_addrs()?.collect();
        let mut last = io::Error::new(io::ErrorKind::NotFound, "no address");
        for a in addrs {
            match TcpStream::connect_timeout(&a, Duration::from_secs(5)) {
                Ok(s) => return Ok(s),
                Err(e) => last = e,
            }
        }
        Err(last)
    }

    fn request(s: &mut TcpStream, body: &[u8]) -> io::Result<()> {
        let mut req = (body.len() as u16).to_be_bytes().to_vec();
        req.extend_from_slice(body);
        s.write_all(&req)
    }

    /// Registers `alive` (the part before `@`) listening on `port`. The returned
    /// stream must stay open for the registration to persist.
    pub fn register(
        host: &str,
        alive: &str,
        port: u16,
        hidden: bool,
    ) -> Result<(TcpStream, u32), DistError> {
        let mut s = connect(host)?;
        let mut b = vec![ALIVE2_REQ];
        b.extend_from_slice(&port.to_be_bytes());
        b.push(if hidden { 72 } else { 77 });
        b.push(0); // TCP/IPv4
        b.extend_from_slice(&DIST_VERSION.to_be_bytes());
        b.extend_from_slice(&DIST_VERSION.to_be_bytes());
        b.extend_from_slice(&(alive.len() as u16).to_be_bytes());
        b.extend_from_slice(alive.as_bytes());
        b.extend_from_slice(&0u16.to_be_bytes());
        request(&mut s, &b)?;
        let mut hdr = [0u8; 2];
        s.read_exact(&mut hdr)?;
        match hdr[0] {
            ALIVE2_X_RESP => {
                let mut c = [0u8; 4];
                s.read_exact(&mut c)?;
                if hdr[1] != 0 {
                    return Err(DistError::Epmd(format!(
                        "ALIVE2 refused ({}), name in use?",
                        hdr[1]
                    )));
                }
                Ok((s, u32::from_be_bytes(c)))
            }
            ALIVE2_RESP => {
                let mut c = [0u8; 2];
                s.read_exact(&mut c)?;
                if hdr[1] != 0 {
                    return Err(DistError::Epmd(format!("ALIVE2 refused ({})", hdr[1])));
                }
                Ok((s, u16::from_be_bytes(c) as u32))
            }
            other => Err(DistError::Epmd(format!(
                "unexpected ALIVE2 response tag {other}"
            ))),
        }
    }

    /// Looks up `alive` on `host` (`PORT_PLEASE2_REQ`).
    pub fn port_please(host: &str, alive: &str) -> Result<Option<NodeInfo>, DistError> {
        let mut s = connect(host)?;
        let mut b = vec![PORT_PLEASE2_REQ];
        b.extend_from_slice(alive.as_bytes());
        request(&mut s, &b)?;
        let mut resp = Vec::new();
        s.read_to_end(&mut resp)?;
        if resp.len() < 2 || resp[0] != PORT2_RESP {
            return Err(DistError::Epmd("bad PORT2_RESP".into()));
        }
        if resp[1] != 0 {
            return Ok(None);
        }
        let r = &resp[2..];
        if r.len() < 10 {
            return Err(DistError::Epmd("short PORT2_RESP".into()));
        }
        let nlen = u16::from_be_bytes([r[8], r[9]]) as usize;
        let name = String::from_utf8_lossy(r.get(10..10 + nlen).unwrap_or_default()).into_owned();
        let rest = r.get(10 + nlen..).unwrap_or_default();
        let extra = if rest.len() >= 2 {
            let elen = u16::from_be_bytes([rest[0], rest[1]]) as usize;
            rest.get(2..2 + elen).unwrap_or_default().to_vec()
        } else {
            Vec::new()
        };
        Ok(Some(NodeInfo {
            port: u16::from_be_bytes([r[0], r[1]]),
            node_type: r[2],
            protocol: r[3],
            highest: u16::from_be_bytes([r[4], r[5]]),
            lowest: u16::from_be_bytes([r[6], r[7]]),
            name,
            extra,
        }))
    }

    /// `NAMES_REQ`: the textual listing of registered names.
    pub fn names(host: &str) -> Result<String, DistError> {
        let mut s = connect(host)?;
        request(&mut s, &[NAMES_REQ])?;
        let mut resp = Vec::new();
        s.read_to_end(&mut resp)?;
        Ok(String::from_utf8_lossy(resp.get(4..).unwrap_or_default()).into_owned())
    }
}

// ---------------------------------------------------------------------------
// Handshake
// ---------------------------------------------------------------------------

/// The remote side of an established connection.
#[derive(Debug, Clone)]
pub struct Peer {
    pub name: String,
    pub flags: u64,
    pub creation: u32,
}

fn hs_send(s: &mut TcpStream, body: &[u8]) -> io::Result<()> {
    let mut m = (body.len() as u16).to_be_bytes().to_vec();
    m.extend_from_slice(body);
    s.write_all(&m)
}

fn hs_recv(s: &mut TcpStream) -> io::Result<Vec<u8>> {
    let mut l = [0u8; 2];
    s.read_exact(&mut l)?;
    let mut b = vec![0u8; u16::from_be_bytes(l) as usize];
    s.read_exact(&mut b)?;
    Ok(b)
}

fn random_u32() -> u32 {
    let ts = crate::nif::sys::now(crate::nif::sys::CLOCK_REALTIME);
    let mut x = (ts.tv_nsec as u64)
        ^ ((ts.tv_sec as u64) << 32)
        ^ (std::process::id() as u64).rotate_left(17);
    static CTR: AtomicU64 = AtomicU64::new(0x9E37_79B9);
    x ^= CTR.fetch_add(0x9E37_79B9_7F4A_7C15, Ordering::Relaxed);
    x ^= x >> 33;
    x = x.wrapping_mul(0xff51_afd7_ed55_8ccd);
    x ^= x >> 33;
    (x as u32).max(1)
}

fn name_msg(tag: u8, flags: u64, challenge: Option<u32>, creation: u32, name: &str) -> Vec<u8> {
    let mut b = vec![tag];
    b.extend_from_slice(&flags.to_be_bytes());
    if let Some(c) = challenge {
        b.extend_from_slice(&c.to_be_bytes());
    }
    b.extend_from_slice(&creation.to_be_bytes());
    b.extend_from_slice(&(name.len() as u16).to_be_bytes());
    b.extend_from_slice(name.as_bytes());
    b
}

fn check_flags(flags: u64) -> Result<u64, DistError> {
    let f = if flags & DFLAG_MANDATORY_25_DIGEST != 0 {
        flags | MANDATORY_DFLAGS_25
    } else {
        flags
    };
    let missing = DFLAGS_MANDATORY & !f;
    if missing != 0 {
        return Err(DistError::Handshake(format!(
            "peer lacks mandatory flags {missing:#x}"
        )));
    }
    Ok(f)
}

/// Initiator side (`dist_util:handshake_we_started/1`).
pub fn handshake_initiate(
    s: &mut TcpStream,
    our_name: &str,
    our_creation: u32,
    cookie: &str,
    flags: u64,
) -> Result<Peer, DistError> {
    hs_send(s, &name_msg(b'N', flags, None, our_creation, our_name))?;
    let st = hs_recv(s)?;
    if st.first() != Some(&b's') {
        return Err(DistError::Handshake("expected status".into()));
    }
    let status = String::from_utf8_lossy(&st[1..]).into_owned();
    match status.as_str() {
        "ok" | "ok_simultaneous" => {}
        "alive" => hs_send(s, b"strue")?,
        other => return Err(DistError::Handshake(format!("status {other}"))),
    }
    let ch = hs_recv(s)?;
    if ch.len() < 19 || ch[0] != b'N' {
        return Err(DistError::Handshake("expected 'N' challenge".into()));
    }
    let peer_flags = check_flags(u64::from_be_bytes(ch[1..9].try_into().expect("8")))?;
    let challenge_b = u32::from_be_bytes(ch[9..13].try_into().expect("4"));
    let creation = u32::from_be_bytes(ch[13..17].try_into().expect("4"));
    let nlen = u16::from_be_bytes([ch[17], ch[18]]) as usize;
    let name = String::from_utf8_lossy(ch.get(19..19 + nlen).unwrap_or_default()).into_owned();
    let challenge_a = random_u32();
    let mut reply = vec![b'r'];
    reply.extend_from_slice(&challenge_a.to_be_bytes());
    reply.extend_from_slice(&md5::gen_digest(challenge_b, cookie));
    hs_send(s, &reply)?;
    let ack = hs_recv(s)?;
    if ack.len() != 17 || ack[0] != b'a' {
        return Err(DistError::BadCookie);
    }
    if ack[1..] != md5::gen_digest(challenge_a, cookie) {
        return Err(DistError::BadCookie);
    }
    Ok(Peer {
        name,
        flags: peer_flags,
        creation,
    })
}

/// Receiver side (`dist_util:handshake_other_started/1`).
pub fn handshake_accept(
    s: &mut TcpStream,
    our_name: &str,
    our_creation: u32,
    cookie: &str,
    flags: u64,
) -> Result<Peer, DistError> {
    let n = hs_recv(s)?;
    if n.len() < 15 || n[0] != b'N' {
        return Err(DistError::Handshake(
            "expected 'N' send_name (protocol version 6)".into(),
        ));
    }
    let peer_flags = check_flags(u64::from_be_bytes(n[1..9].try_into().expect("8")))?;
    let creation = u32::from_be_bytes(n[9..13].try_into().expect("4"));
    let nlen = u16::from_be_bytes([n[13], n[14]]) as usize;
    let name = String::from_utf8_lossy(n.get(15..15 + nlen).unwrap_or_default()).into_owned();
    hs_send(s, b"sok")?;
    let challenge_b = random_u32();
    hs_send(
        s,
        &name_msg(b'N', flags, Some(challenge_b), our_creation, our_name),
    )?;
    let r = hs_recv(s)?;
    if r.len() != 21 || r[0] != b'r' {
        return Err(DistError::Handshake("expected challenge reply".into()));
    }
    let challenge_a = u32::from_be_bytes(r[1..5].try_into().expect("4"));
    if r[5..] != md5::gen_digest(challenge_b, cookie) {
        return Err(DistError::BadCookie);
    }
    let mut ack = vec![b'a'];
    ack.extend_from_slice(&md5::gen_digest(challenge_a, cookie));
    hs_send(s, &ack)?;
    Ok(Peer {
        name,
        flags: peer_flags,
        creation,
    })
}

// ---------------------------------------------------------------------------
// Control messages
// ---------------------------------------------------------------------------

pub const DOP_LINK: i64 = 1;
pub const DOP_SEND: i64 = 2;
pub const DOP_EXIT: i64 = 3;
pub const DOP_UNLINK: i64 = 4;
pub const DOP_REG_SEND: i64 = 6;
pub const DOP_GROUP_LEADER: i64 = 7;
pub const DOP_EXIT2: i64 = 8;
pub const DOP_SEND_TT: i64 = 12;
pub const DOP_EXIT_TT: i64 = 13;
pub const DOP_REG_SEND_TT: i64 = 16;
pub const DOP_EXIT2_TT: i64 = 18;
pub const DOP_MONITOR_P: i64 = 19;
pub const DOP_DEMONITOR_P: i64 = 20;
pub const DOP_MONITOR_P_EXIT: i64 = 21;
pub const DOP_SEND_SENDER: i64 = 22;
pub const DOP_SEND_SENDER_TT: i64 = 23;
pub const DOP_PAYLOAD_EXIT: i64 = 24;
pub const DOP_PAYLOAD_EXIT_TT: i64 = 25;
pub const DOP_PAYLOAD_EXIT2: i64 = 26;
pub const DOP_PAYLOAD_EXIT2_TT: i64 = 27;
pub const DOP_PAYLOAD_MONITOR_P_EXIT: i64 = 28;
pub const DOP_SPAWN_REQUEST: i64 = 29;
pub const DOP_SPAWN_REQUEST_TT: i64 = 30;
pub const DOP_SPAWN_REPLY: i64 = 31;
pub const DOP_SPAWN_REPLY_TT: i64 = 32;
pub const DOP_ALIAS_SEND: i64 = 33;
pub const DOP_ALIAS_SEND_TT: i64 = 34;
pub const DOP_UNLINK_ID: i64 = 35;
pub const DOP_UNLINK_ID_ACK: i64 = 36;

/// A decoded control message. Terms live in the heap passed to [`Connection::recv`]
/// (or the heap used with [`Control::to_term`]).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Control {
    Link {
        from: Term,
        to: Term,
    },
    Send {
        to: Term,
    },
    Exit {
        from: Term,
        to: Term,
        reason: Term,
    },
    RegSend {
        from: Term,
        to_name: Term,
    },
    GroupLeader {
        from: Term,
        to: Term,
    },
    Exit2 {
        from: Term,
        to: Term,
        reason: Term,
    },
    MonitorP {
        from: Term,
        to_proc: Term,
        reference: Term,
    },
    DemonitorP {
        from: Term,
        to_proc: Term,
        reference: Term,
    },
    MonitorPExit {
        from_proc: Term,
        to: Term,
        reference: Term,
        reason: Term,
    },
    SendSender {
        from: Term,
        to: Term,
    },
    PayloadExit {
        from: Term,
        to: Term,
    },
    PayloadExit2 {
        from: Term,
        to: Term,
    },
    PayloadMonitorPExit {
        from_proc: Term,
        to: Term,
        reference: Term,
    },
    SpawnRequest {
        req_id: Term,
        from: Term,
        group_leader: Term,
        mfa: (Term, Term, u8),
        opts: Term,
    },
    SpawnReply {
        req_id: Term,
        to: Term,
        flags: i64,
        result: Term,
    },
    AliasSend {
        from: Term,
        alias: Term,
    },
    UnlinkId {
        id: Term,
        from: Term,
        to: Term,
    },
    UnlinkIdAck {
        id: Term,
        from: Term,
        to: Term,
    },
    /// Any other (or `_TT` trace-token) control message, kept as its raw tuple.
    Other(Term),
}

impl Control {
    /// Whether a payload message follows this control message.
    pub fn has_payload(&self) -> bool {
        matches!(
            self,
            Control::Send { .. }
                | Control::RegSend { .. }
                | Control::SendSender { .. }
                | Control::PayloadExit { .. }
                | Control::PayloadExit2 { .. }
                | Control::PayloadMonitorPExit { .. }
                | Control::SpawnRequest { .. }
                | Control::AliasSend { .. }
        )
    }

    pub fn to_term(&self, h: &mut Heap) -> Term {
        let s = heap::small;
        let empty = heap::atom_term(atom::atom(""));
        match *self {
            Control::Link { from, to } => h.tuple(&[s(DOP_LINK), from, to]),
            Control::Send { to } => h.tuple(&[s(DOP_SEND), empty, to]),
            Control::Exit { from, to, reason } => h.tuple(&[s(DOP_EXIT), from, to, reason]),
            Control::RegSend { from, to_name } => h.tuple(&[s(DOP_REG_SEND), from, empty, to_name]),
            Control::GroupLeader { from, to } => h.tuple(&[s(DOP_GROUP_LEADER), from, to]),
            Control::Exit2 { from, to, reason } => h.tuple(&[s(DOP_EXIT2), from, to, reason]),
            Control::MonitorP {
                from,
                to_proc,
                reference,
            } => h.tuple(&[s(DOP_MONITOR_P), from, to_proc, reference]),
            Control::DemonitorP {
                from,
                to_proc,
                reference,
            } => h.tuple(&[s(DOP_DEMONITOR_P), from, to_proc, reference]),
            Control::MonitorPExit {
                from_proc,
                to,
                reference,
                reason,
            } => h.tuple(&[s(DOP_MONITOR_P_EXIT), from_proc, to, reference, reason]),
            Control::SendSender { from, to } => h.tuple(&[s(DOP_SEND_SENDER), from, to]),
            Control::PayloadExit { from, to } => h.tuple(&[s(DOP_PAYLOAD_EXIT), from, to]),
            Control::PayloadExit2 { from, to } => h.tuple(&[s(DOP_PAYLOAD_EXIT2), from, to]),
            Control::PayloadMonitorPExit {
                from_proc,
                to,
                reference,
            } => h.tuple(&[s(DOP_PAYLOAD_MONITOR_P_EXIT), from_proc, to, reference]),
            Control::SpawnRequest {
                req_id,
                from,
                group_leader,
                mfa,
                opts,
            } => {
                let m = h.tuple(&[mfa.0, mfa.1, s(mfa.2 as i64)]);
                h.tuple(&[s(DOP_SPAWN_REQUEST), req_id, from, group_leader, m, opts])
            }
            Control::SpawnReply {
                req_id,
                to,
                flags,
                result,
            } => h.tuple(&[s(DOP_SPAWN_REPLY), req_id, to, s(flags), result]),
            Control::AliasSend { from, alias } => h.tuple(&[s(DOP_ALIAS_SEND), from, alias]),
            Control::UnlinkId { id, from, to } => h.tuple(&[s(DOP_UNLINK_ID), id, from, to]),
            Control::UnlinkIdAck { id, from, to } => h.tuple(&[s(DOP_UNLINK_ID_ACK), id, from, to]),
            Control::Other(t) => t,
        }
    }

    pub fn from_term(t: Term) -> Option<Control> {
        let e = heap::tuple_elems(t)?;
        let op = heap::small_value(*e.first().filter(|x| heap::is_small(**x))?);
        let g = |i: usize| e.get(i).copied();
        Some(match (op, e.len()) {
            (DOP_LINK, 3) => Control::Link {
                from: g(1)?,
                to: g(2)?,
            },
            (DOP_SEND, 3) => Control::Send { to: g(2)? },
            (DOP_EXIT, 4) => Control::Exit {
                from: g(1)?,
                to: g(2)?,
                reason: g(3)?,
            },
            (DOP_REG_SEND, 4) => Control::RegSend {
                from: g(1)?,
                to_name: g(3)?,
            },
            (DOP_GROUP_LEADER, 3) => Control::GroupLeader {
                from: g(1)?,
                to: g(2)?,
            },
            (DOP_EXIT2, 4) => Control::Exit2 {
                from: g(1)?,
                to: g(2)?,
                reason: g(3)?,
            },
            (DOP_MONITOR_P, 4) => Control::MonitorP {
                from: g(1)?,
                to_proc: g(2)?,
                reference: g(3)?,
            },
            (DOP_DEMONITOR_P, 4) => Control::DemonitorP {
                from: g(1)?,
                to_proc: g(2)?,
                reference: g(3)?,
            },
            (DOP_MONITOR_P_EXIT, 5) => Control::MonitorPExit {
                from_proc: g(1)?,
                to: g(2)?,
                reference: g(3)?,
                reason: g(4)?,
            },
            (DOP_SEND_SENDER, 3) => Control::SendSender {
                from: g(1)?,
                to: g(2)?,
            },
            (DOP_PAYLOAD_EXIT, 3) => Control::PayloadExit {
                from: g(1)?,
                to: g(2)?,
            },
            (DOP_PAYLOAD_EXIT2, 3) => Control::PayloadExit2 {
                from: g(1)?,
                to: g(2)?,
            },
            (DOP_PAYLOAD_MONITOR_P_EXIT, 4) => Control::PayloadMonitorPExit {
                from_proc: g(1)?,
                to: g(2)?,
                reference: g(3)?,
            },
            (DOP_SPAWN_REQUEST, 6) => {
                let mfa = heap::tuple_elems(g(4)?)?;
                if mfa.len() != 3 || !heap::is_small(mfa[2]) {
                    return None;
                }
                Control::SpawnRequest {
                    req_id: g(1)?,
                    from: g(2)?,
                    group_leader: g(3)?,
                    mfa: (mfa[0], mfa[1], heap::small_value(mfa[2]) as u8),
                    opts: g(5)?,
                }
            }
            (DOP_SPAWN_REPLY, 5) => Control::SpawnReply {
                req_id: g(1)?,
                to: g(2)?,
                flags: heap::small_value(g(3)?),
                result: g(4)?,
            },
            (DOP_ALIAS_SEND, 3) => Control::AliasSend {
                from: g(1)?,
                alias: g(2)?,
            },
            (DOP_UNLINK_ID, 4) => Control::UnlinkId {
                id: g(1)?,
                from: g(2)?,
                to: g(3)?,
            },
            (DOP_UNLINK_ID_ACK, 4) => Control::UnlinkIdAck {
                id: g(1)?,
                from: g(2)?,
                to: g(3)?,
            },
            _ => Control::Other(t),
        })
    }
}

/// One received distribution message.
#[derive(Debug)]
pub struct DistMessage {
    pub control: Control,
    pub payload: Option<Term>,
}

/// A received message with its own heap (for queueing).
pub struct OwnedDistMessage {
    heap: Heap,
    pub control: Control,
    pub payload: Option<Term>,
}

impl OwnedDistMessage {
    pub fn heap(&self) -> &Heap {
        &self.heap
    }
}

// ---------------------------------------------------------------------------
// Connections
// ---------------------------------------------------------------------------

const PASS_THROUGH: u8 = 112;

fn encode_payload(control: &Control, payload: Option<Term>) -> Result<Vec<u8>, DistError> {
    let mut h = Heap::new();
    let ct = control.to_term(&mut h);
    let mut bytes = vec![PASS_THROUGH];
    bytes.extend_from_slice(&etf::encode(ct)?);
    if let Some(data) = payload {
        bytes.extend_from_slice(&etf::encode(data)?);
    }
    Ok(bytes)
}

fn decode_payload(frame: &[u8]) -> Result<OwnedDistMessage, DistError> {
    let frame = frame
        .strip_prefix(&[PASS_THROUGH])
        .ok_or_else(|| DistError::Protocol("unsupported distribution header".into()))?;
    let mut h = Heap::new();
    let (ct, used) = etf::decode_prefix(frame, &mut h, false)?;
    let control =
        Control::from_term(ct).ok_or_else(|| DistError::Protocol("bad control".into()))?;
    let rest = &frame[used..];
    let payload = if rest.is_empty() {
        None
    } else {
        Some(etf::decode(rest, &mut h)?)
    };
    Ok(OwnedDistMessage {
        heap: h,
        control,
        payload,
    })
}

/// An established distribution connection.
pub struct Connection {
    writer: Arc<Mutex<TcpStream>>,
    reader: TcpStream,
    pub peer: Peer,
    stop_ticker: Arc<AtomicBool>,
    pending: VecDeque<OwnedDistMessage>,
}

impl Drop for Connection {
    fn drop(&mut self) {
        self.stop_ticker.store(true, Ordering::Release);
        let _ = self.reader.shutdown(std::net::Shutdown::Both);
    }
}

impl Connection {
    fn new(stream: TcpStream, peer: Peer, tick: Duration) -> io::Result<Self> {
        stream.set_nodelay(true)?;
        let writer = Arc::new(Mutex::new(stream.try_clone()?));
        let stop = Arc::new(AtomicBool::new(false));
        {
            let writer = Arc::clone(&writer);
            let stop = Arc::clone(&stop);
            crate::sys::thread::Builder::new()
                .name("beamrt_dist_tick".into())
                .spawn(move || {
                    let step = Duration::from_millis(100);
                    let mut waited = Duration::ZERO;
                    while !stop.load(Ordering::Acquire) {
                        crate::sys::thread::sleep(step);
                        waited += step;
                        if waited >= tick {
                            waited = Duration::ZERO;
                            let mut w = writer.lock().unwrap_or_else(|e| e.into_inner());
                            if w.write_all(&[0, 0, 0, 0]).is_err() {
                                break;
                            }
                        }
                    }
                })?;
        }
        Ok(Connection {
            writer,
            reader: stream,
            peer,
            stop_ticker: stop,
            pending: VecDeque::new(),
        })
    }

    /// Sends a control message (and payload, for message-carrying operations).
    pub fn send(&self, control: &Control, payload: Option<Term>) -> Result<(), DistError> {
        let payload = encode_payload(control, payload)?;
        let len = u32::try_from(payload.len())
            .map_err(|_| DistError::Protocol("distribution message too large".into()))?;
        let mut body = Vec::with_capacity(payload.len() + 4);
        body.extend_from_slice(&len.to_be_bytes());
        body.extend_from_slice(&payload);
        self.writer
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .write_all(&body)?;
        Ok(())
    }

    /// `Dest ! Msg` for a remote pid.
    pub fn send_to_pid(&self, from: Term, to: Term, msg: Term) -> Result<(), DistError> {
        self.send(&Control::SendSender { from, to }, Some(msg))
    }

    /// `{Name, Node} ! Msg`.
    pub fn reg_send(&self, from: Term, name: &str, msg: Term) -> Result<(), DistError> {
        self.send(
            &Control::RegSend {
                from,
                to_name: heap::mk_atom(name),
            },
            Some(msg),
        )
    }

    fn read_frame(&mut self) -> io::Result<Vec<u8>> {
        loop {
            let mut l = [0u8; 4];
            self.reader.read_exact(&mut l)?;
            let n = u32::from_be_bytes(l) as usize;
            if n == 0 {
                // Tick from the peer: answer so it sees traffic.
                self.writer
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .write_all(&[0, 0, 0, 0])?;
                continue;
            }
            let mut b = vec![0u8; n];
            self.reader.read_exact(&mut b)?;
            return Ok(b);
        }
    }

    fn recv_raw(&mut self) -> Result<OwnedDistMessage, DistError> {
        let frame = self.read_frame()?;
        decode_payload(&frame)
    }

    /// Answers runtime-level requests every node must serve itself: currently
    /// `net_kernel`'s `{is_auth, Node}` gen_server call (used by
    /// `net_adm:ping/1` and `net_kernel:connect_node/1`). Returns `true` if
    /// `msg` was consumed.
    pub fn auto_reply(&self, msg: &DistMessage) -> Result<bool, DistError> {
        let Control::RegSend { to_name, .. } = msg.control else {
            return Ok(false);
        };
        if heap::atom_text(to_name) != Some("net_kernel") {
            return Ok(false);
        }
        let Some(p) = msg.payload else {
            return Ok(false);
        };
        let Some([tag, from, req]) = heap::tuple_elems(p) else {
            return Ok(false);
        };
        if heap::atom_text(*tag) != Some("$gen_call") {
            return Ok(false);
        }
        let Some([from_pid, mtag]) = heap::tuple_elems(*from) else {
            return Ok(false);
        };
        let is_auth = matches!(heap::tuple_elems(*req), Some([k, _]) if heap::atom_text(*k) == Some("is_auth"));
        let mut h = Heap::new();
        let answer = if is_auth {
            heap::mk_atom("yes")
        } else {
            heap::mk_atom("error")
        };
        let reply = h.tuple(&[*mtag, answer]);
        // OTP 24+ replies to the request alias carried in `[alias | Ref]` tags.
        let me = heap::mk_atom("undefined");
        match heap::view(*mtag) {
            View::Cons(head, alias) if heap::atom_text(head) == Some("alias") => {
                self.send(&Control::AliasSend { from: me, alias }, Some(reply))?
            }
            _ => self.send(&Control::Send { to: *from_pid }, Some(reply))?,
        }
        Ok(true)
    }

    /// Receives the next message (queued ones first); its terms are copied into `heap`.
    pub fn recv(&mut self, heap: &mut Heap) -> Result<DistMessage, DistError> {
        let m = match self.pending.pop_front() {
            Some(m) => m,
            None => self.recv_raw()?,
        };
        Ok(adopt_message(m, heap))
    }

    /// Receives with a timeout (`None` on timeout).
    pub fn recv_timeout(
        &mut self,
        heap: &mut Heap,
        timeout: Duration,
    ) -> Result<Option<DistMessage>, DistError> {
        if let Some(m) = self.pending.pop_front() {
            return Ok(Some(adopt_message(m, heap)));
        }
        self.reader.set_read_timeout(Some(timeout))?;
        let r = self.recv_raw();
        self.reader.set_read_timeout(None)?;
        match r {
            Ok(m) => Ok(Some(adopt_message(m, heap))),
            Err(DistError::Io(e))
                if matches!(
                    e.kind(),
                    io::ErrorKind::WouldBlock | io::ErrorKind::TimedOut
                ) =>
            {
                Ok(None)
            }
            Err(e) => Err(e),
        }
    }

    /// Receives until `pred` matches; non-matching messages stay queued in order.
    pub fn recv_match(
        &mut self,
        heap: &mut Heap,
        timeout: Duration,
        mut pred: impl FnMut(&Control, Option<Term>) -> bool,
    ) -> Result<DistMessage, DistError> {
        if let Some(i) = self
            .pending
            .iter()
            .position(|m| pred(&m.control, m.payload))
        {
            let m = self.pending.remove(i).expect("index");
            return Ok(adopt_message(m, heap));
        }
        let deadline = crate::sys::clock::Instant::now() + timeout;
        loop {
            let left = deadline.saturating_duration_since(crate::sys::clock::Instant::now());
            if left.is_zero() {
                return Err(DistError::Io(io::Error::new(
                    io::ErrorKind::TimedOut,
                    "recv_match timeout",
                )));
            }
            self.reader.set_read_timeout(Some(left))?;
            let r = self.recv_raw();
            self.reader.set_read_timeout(None)?;
            let m = r?;
            if pred(&m.control, m.payload) {
                return Ok(adopt_message(m, heap));
            }
            self.pending.push_back(m);
        }
    }
}

fn adopt_message(m: OwnedDistMessage, heap: &mut Heap) -> DistMessage {
    let OwnedDistMessage {
        heap: h,
        control,
        payload,
    } = m;
    heap.absorb(h);
    DistMessage { control, payload }
}

// ---------------------------------------------------------------------------
// Nodes
// ---------------------------------------------------------------------------

/// How a [`Node`] makes itself reachable.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Publish {
    /// Listen on an ephemeral port and register with EPMD.
    Epmd,
    /// Listen on an ephemeral loopback port without EPMD (peers use [`Node::connect_addr`]).
    ListenOnly,
    /// Client-only node.
    No,
}

/// A beamrt distribution node.
pub struct Node {
    pub name: String,
    pub cookie: String,
    pub creation: u32,
    pub flags: u64,
    pub tick: Duration,
    listener: Option<TcpListener>,
    _epmd: Option<TcpStream>,
    next_pid: AtomicU64,
    primary: bool,
}

impl Node {
    /// Starts a node. With `publish`, listens on an ephemeral port and registers
    /// with EPMD (so `beam.smp` nodes can connect to it). The first node started
    /// in a process becomes `node()` for ETF pid/ref encoding.
    pub fn start(name: &str, cookie: &str, publish: bool) -> Result<Node, DistError> {
        Self::start_with(
            name,
            cookie,
            if publish { Publish::Epmd } else { Publish::No },
        )
    }

    /// Starts a node with explicit listening/EPMD behaviour.
    pub fn start_with(name: &str, cookie: &str, publish: Publish) -> Result<Node, DistError> {
        let (alive, host) = name
            .split_once('@')
            .ok_or_else(|| DistError::Handshake(format!("bad node name {name}")))?;
        let (listener, epmd, creation) = match publish {
            Publish::Epmd => {
                let l = TcpListener::bind("0.0.0.0:0")?;
                let port = l.local_addr()?.port();
                let (s, c) = epmd::register(host, alive, port, false)?;
                (Some(l), Some(s), c)
            }
            Publish::ListenOnly => (Some(TcpListener::bind("127.0.0.1:0")?), None, random_u32()),
            Publish::No => (None, None, random_u32()),
        };
        static PRIMARY: AtomicBool = AtomicBool::new(false);
        let primary = !PRIMARY.swap(true, Ordering::AcqRel);
        if primary {
            set_local_node(name, creation);
        }
        Ok(Node {
            name: name.to_owned(),
            cookie: cookie.to_owned(),
            creation,
            flags: BEAMRT_DFLAGS,
            tick: Duration::from_secs(15),
            listener,
            _epmd: epmd,
            next_pid: AtomicU64::new(1000),
            primary,
        })
    }

    /// Allocates a fresh pid of this node.
    pub fn make_pid(&self, h: &mut Heap) -> Term {
        let n = self.next_pid.fetch_add(1, Ordering::Relaxed);
        if self.primary {
            heap::local_pid(n)
        } else {
            let node = heap::mk_atom(&self.name);
            h.ext_pid(node, n as u32, 0, self.creation)
        }
    }

    /// A fresh reference of this node.
    pub fn make_ref(&self, h: &mut Heap) -> Term {
        let w = crate::nif::api::new_ref_words();
        if self.primary {
            h.local_ref(&w)
        } else {
            h.ext_ref(heap::mk_atom(&self.name), self.creation, &w)
        }
    }

    /// Connects to `remote` (`alive@host`) via EPMD and performs the handshake.
    pub fn connect(&self, remote: &str) -> Result<Connection, DistError> {
        let (alive, host) = remote
            .split_once('@')
            .ok_or_else(|| DistError::Handshake(format!("bad node name {remote}")))?;
        let info = epmd::port_please(host, alive)?
            .ok_or_else(|| DistError::Epmd(format!("{remote} is not registered with EPMD")))?;
        if info.lowest > DIST_VERSION || info.highest < DIST_VERSION {
            return Err(DistError::Handshake(format!(
                "no common protocol version with {remote}"
            )));
        }
        let addr = (host, info.port)
            .to_socket_addrs()?
            .next()
            .ok_or_else(|| DistError::Handshake(format!("cannot resolve {host}")))?;
        let mut s = TcpStream::connect_timeout(&addr, Duration::from_secs(5))?;
        s.set_read_timeout(Some(Duration::from_secs(10)))?;
        let peer = handshake_initiate(&mut s, &self.name, self.creation, &self.cookie, self.flags)?;
        s.set_read_timeout(None)?;
        Ok(Connection::new(s, peer, self.tick)?)
    }

    /// Port this node listens on (when published).
    pub fn port(&self) -> Option<u16> {
        self.listener
            .as_ref()
            .and_then(|l| l.local_addr().ok())
            .map(|a| a.port())
    }

    /// Connects directly to a listening beamrt/beam node at `addr` (no EPMD).
    pub fn connect_addr(&self, addr: impl ToSocketAddrs) -> Result<Connection, DistError> {
        let mut s = TcpStream::connect(addr)?;
        let peer = handshake_initiate(&mut s, &self.name, self.creation, &self.cookie, self.flags)?;
        Ok(Connection::new(s, peer, self.tick)?)
    }

    /// Accepts one incoming connection and performs the receiver handshake.
    pub fn accept(&self) -> Result<Connection, DistError> {
        let l = self
            .listener
            .as_ref()
            .ok_or_else(|| DistError::Handshake("node is not listening".into()))?;
        let (mut s, _) = l.accept()?;
        s.set_read_timeout(Some(Duration::from_secs(10)))?;
        let peer = handshake_accept(&mut s, &self.name, self.creation, &self.cookie, self.flags)?;
        s.set_read_timeout(None)?;
        Ok(Connection::new(s, peer, self.tick)?)
    }

    /// `erpc:call(Node, M, F, Args)` implemented exactly like `erpc` does:
    /// `SPAWN_REQUEST` of `erpc:execute_call/4` with a monitor, result taken
    /// from the `DOWN` reason `{Ref, return, Result}`.
    pub fn erpc_call(
        &self,
        conn: &mut Connection,
        heap: &mut Heap,
        m: &str,
        f: &str,
        args: &[Term],
        timeout: Duration,
    ) -> Result<Term, DistError> {
        let me = self.make_pid(heap);
        let res = self.make_ref(heap);
        let req_id = self.make_ref(heap);
        let inner_args = heap.list(args);
        let call_args = heap.list(&[res, heap::mk_atom(m), heap::mk_atom(f), inner_args]);
        let opts = heap.list(&[heap::mk_atom("monitor")]);
        conn.send(
            &Control::SpawnRequest {
                req_id,
                from: me,
                group_leader: me,
                mfa: (heap::mk_atom("erpc"), heap::mk_atom("execute_call"), 4),
                opts,
            },
            Some(call_args),
        )?;
        let msg = conn.recv_match(heap, timeout, |c, _| match c {
            Control::SpawnReply { req_id: r, .. } => heap::eq_exact(*r, req_id),
            Control::MonitorPExit { reference, .. }
            | Control::PayloadMonitorPExit { reference, .. } => heap::eq_exact(*reference, req_id),
            _ => false,
        })?;
        let msg = match msg.control {
            Control::SpawnReply { result, .. } if !heap::is_pid(result) => {
                return Err(DistError::Remote(format!(
                    "spawn_request failed: {}",
                    heap::format_term(result)
                )));
            }
            Control::SpawnReply { .. } => conn.recv_match(heap, timeout, |c, _| match c {
                Control::MonitorPExit { reference, .. }
                | Control::PayloadMonitorPExit { reference, .. } => {
                    heap::eq_exact(*reference, req_id)
                }
                _ => false,
            })?,
            _ => msg,
        };
        let reason = match msg.control {
            Control::MonitorPExit { reason, .. } => reason,
            Control::PayloadMonitorPExit { .. } => msg.payload.unwrap_or(NIL),
            _ => unreachable!("matched above"),
        };
        match heap::tuple_elems(reason) {
            Some([r, tag, value])
                if heap::eq_exact(*r, res) && heap::atom_text(*tag) == Some("return") =>
            {
                Ok(*value)
            }
            _ => Err(DistError::Remote(heap::format_term(reason))),
        }
    }
}

// ---------------------------------------------------------------------------
// pg scope peer (OTP 29 data_publisher protocol, version 1)
// ---------------------------------------------------------------------------

/// Group → member pids.
type PgGroups = Vec<(OwnedTerm, Vec<OwnedTerm>)>;

/// A `pg` scope process living on a beamrt node.
pub struct PgScope {
    pub scope: String,
    pub pid: OwnedTerm,
    /// Our groups: group → member pids.
    local: Vec<(OwnedTerm, Vec<OwnedTerm>)>,
    /// Remote scope processes we exchanged `discover` with.
    peers: Vec<OwnedTerm>,
    /// Remote view: peer scope pid → (group → pids).
    remote: HashMap<u64, (OwnedTerm, PgGroups)>,
}

impl PgScope {
    pub const VERSION: i64 = 1;

    pub fn new(node: &Node, scope: &str) -> Self {
        let mut h = Heap::new();
        let pid = node.make_pid(&mut h);
        PgScope {
            scope: scope.to_owned(),
            pid: OwnedTerm::new(pid),
            local: Vec::new(),
            peers: Vec::new(),
            remote: HashMap::new(),
        }
    }

    fn local_data(&self, h: &mut Heap) -> Term {
        let pairs: Vec<(Term, Term)> = self
            .local
            .iter()
            .map(|(g, ps)| {
                let pids: Vec<Term> = ps.iter().map(|p| heap::copy_term(p.term(), h)).collect();
                (heap::copy_term(g.term(), h), h.list(&pids))
            })
            .collect();
        h.map(&pairs, false).expect("map")
    }

    /// Announces this scope to the remote node's scope process.
    pub fn discover(&mut self, conn: &Connection) -> Result<(), DistError> {
        let mut h = Heap::new();
        let msg = h.tuple(&[
            heap::mk_atom("discover"),
            self.pid.term(),
            heap::small(Self::VERSION),
        ]);
        conn.reg_send(self.pid.term(), &self.scope, msg)
    }

    /// `pg:join(Scope, Group, Pids)` for local pids.
    pub fn join(&mut self, conn: &Connection, group: Term, pids: &[Term]) -> Result<(), DistError> {
        match self
            .local
            .iter_mut()
            .find(|(g, _)| heap::eq_exact(g.term(), group))
        {
            Some((_, v)) => v.extend(pids.iter().map(|&p| OwnedTerm::new(p))),
            None => self.local.push((
                OwnedTerm::new(group),
                pids.iter().map(|&p| OwnedTerm::new(p)).collect(),
            )),
        }
        let mut h = Heap::new();
        let add = h.list(pids);
        let upd = h.tuple(&[group, add, NIL]);
        let upd_list = h.list(&[upd]);
        let msg = h.tuple(&[heap::mk_atom("update"), self.pid.term(), upd_list]);
        for p in &self.peers {
            conn.send_to_pid(self.pid.term(), p.term(), msg)?;
        }
        Ok(())
    }

    /// Members of `group` known from remote peers.
    pub fn remote_members(&self, group: Term) -> Vec<OwnedTerm> {
        let mut out = Vec::new();
        for (_, groups) in self.remote.values() {
            for (g, pids) in groups {
                if heap::eq_exact(g.term(), group) {
                    out.extend(pids.iter().cloned());
                }
            }
        }
        out
    }

    fn peer_key(pid: Term) -> u64 {
        heap::hash_exact(pid, 0)
    }

    fn set_remote(&mut self, peer: Term, data: Term) {
        let mut groups = Vec::new();
        if let Some((ks, vs)) = heap::map_parts(data) {
            for (k, v) in ks.iter().zip(vs.iter()) {
                let pids = heap::list_to_vec(*v)
                    .unwrap_or_default()
                    .into_iter()
                    .map(OwnedTerm::new)
                    .collect();
                groups.push((OwnedTerm::new(*k), pids));
            }
        }
        self.remote
            .insert(Self::peer_key(peer), (OwnedTerm::new(peer), groups));
    }

    fn apply_update(&mut self, peer: Term, updates: Term) {
        let key = Self::peer_key(peer);
        let entry = self
            .remote
            .entry(key)
            .or_insert_with(|| (OwnedTerm::new(peer), Vec::new()));
        for u in heap::list_to_vec(updates).unwrap_or_default() {
            let Some([g, add, remove]) = heap::tuple_elems(u) else {
                continue;
            };
            let add = heap::list_to_vec(*add).unwrap_or_default();
            let remove = heap::list_to_vec(*remove).unwrap_or_default();
            let idx = match entry
                .1
                .iter()
                .position(|(gg, _)| heap::eq_exact(gg.term(), *g))
            {
                Some(i) => i,
                None => {
                    entry.1.push((OwnedTerm::new(*g), Vec::new()));
                    entry.1.len() - 1
                }
            };
            let pids = &mut entry.1[idx].1;
            pids.retain(|p| !remove.iter().any(|r| heap::eq_exact(p.term(), *r)));
            pids.extend(add.into_iter().map(OwnedTerm::new));
        }
    }

    /// Handles one message addressed to this scope. Returns `true` if consumed.
    pub fn handle(&mut self, conn: &Connection, msg: Term) -> Result<bool, DistError> {
        let msg = match heap::tuple_elems(msg) {
            Some([tag, inner]) if heap::atom_text(*tag) == Some("$gen_cast") => *inner,
            _ => msg,
        };
        let Some(e) = heap::tuple_elems(msg) else {
            return Ok(false);
        };
        match (e.first().and_then(|t| heap::atom_text(*t)), e.len()) {
            (Some("discover"), 2 | 3) => {
                let peer = e[1];
                let mut h = Heap::new();
                let data = self.local_data(&mut h);
                let reply = h.tuple(&[
                    heap::mk_atom("local_data"),
                    self.pid.term(),
                    heap::small(Self::VERSION),
                    data,
                ]);
                let cast = h.tuple(&[heap::mk_atom("$gen_cast"), reply]);
                conn.send_to_pid(self.pid.term(), peer, cast)?;
                if !self.peers.iter().any(|p| heap::eq_exact(p.term(), peer)) {
                    self.peers.push(OwnedTerm::new(peer));
                    let d = h.tuple(&[
                        heap::mk_atom("discover"),
                        self.pid.term(),
                        heap::small(Self::VERSION),
                    ]);
                    conn.send_to_pid(self.pid.term(), peer, d)?;
                }
                Ok(true)
            }
            (Some("local_data"), 4) => {
                self.set_remote(e[1], e[3]);
                if !self.peers.iter().any(|p| heap::eq_exact(p.term(), e[1])) {
                    self.peers.push(OwnedTerm::new(e[1]));
                }
                Ok(true)
            }
            (Some("sync"), 3) => {
                // Legacy (version 0) peers send `{sync, Peer, [{Group, Pids}]}`.
                let mut h = Heap::new();
                let pairs: Vec<(Term, Term)> = heap::list_to_vec(e[2])
                    .unwrap_or_default()
                    .into_iter()
                    .filter_map(|gp| match heap::tuple_elems(gp) {
                        Some([g, p]) => Some((*g, *p)),
                        _ => None,
                    })
                    .collect();
                let m = h.map(&pairs, false).expect("map");
                self.set_remote(e[1], m);
                Ok(true)
            }
            (Some("update"), 3) => {
                self.apply_update(e[1], e[2]);
                Ok(true)
            }
            _ => Ok(false),
        }
    }
}

/// Whether `t` is a pid/ref/port of node `name`.
pub fn term_node(t: Term) -> Option<&'static str> {
    match heap::view(t) {
        View::ExtPid { node, .. } | View::ExtPort { node, .. } | View::ExtRef { node, .. } => {
            heap::atom_text(node)
        }
        View::LocalPid(_) | View::LocalPort(_) | View::LocalRef(_) => {
            heap::atom_text(local_node_identity().0)
        }
        _ => None,
    }
}
