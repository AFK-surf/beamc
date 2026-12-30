//! The packets of OTP's `inet_gethost` port program
//! (OTP 29 `erts/etc/common/inet_gethost.c`, `inet_gethost_native.erl`), all integers big-endian,
//! one request or reply per packet:
//!
//! ```text
//! request   Serial:32 OP_GETHOSTBYNAME:8 Proto:8 Name... 0
//!           Serial:32 OP_GETHOSTBYADDR:8 Proto:8 Address (4 or 16 bytes)
//!           Serial:32 OP_CANCEL_REQUEST:8                  no reply
//!           -1:32     OP_CONTROL:8 Ctl:8 Data...           no reply
//! reply     Serial:32 UNIT_ERROR:8 Reason... 0
//!           Serial:32 Unit:8 (4 or 16) Naddr:32 Naddr*Unit bytes Nnames:32 Nnames*(Name 0)
//! ```
//!
//! The first name of a reply is the host's name, the others its aliases.

/// The program's file name in a release's `bin` directory.
pub(super) const PROGRAM: &str = "bin/inet_gethost";

pub(super) const OP_GETHOSTBYNAME: u8 = 1;
pub(super) const OP_GETHOSTBYADDR: u8 = 2;
pub(super) const OP_CANCEL_REQUEST: u8 = 3;
pub(super) const OP_CONTROL: u8 = 4;

pub(super) const PROTO_IPV4: u8 = 1;
pub(super) const PROTO_IPV6: u8 = 2;

pub(super) const UNIT_ERROR: u8 = 0;
pub(super) const UNIT_IPV4: u8 = 4;
pub(super) const UNIT_IPV6: u8 = 16;

// The reasons `inet_gethost.c` gives (`errcode_to_string`).
pub(super) const NOT_SUPPORTED: &str = "enotsup";
pub(super) const NOT_FOUND: &str = "notfound";
pub(super) const TRY_AGAIN: &str = "try_again";
pub(super) const NO_RECOVERY: &str = "no_recovery";
pub(super) const NO_DATA: &str = "no_data";
pub(super) const INTERNAL: &str = "netdb_internal";

/// What a lookup asks for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Lookup {
    /// The addresses of a host name in one address family (`UNIT_IPV4` or `UNIT_IPV6`).
    Name { unit: u8, name: Vec<u8> },
    /// The name of an address (4 or 16 bytes).
    Address(Vec<u8>),
    /// A protocol or operation the program does not know.
    Unsupported,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Request {
    Lookup { serial: u32, lookup: Lookup },
    Cancel { serial: u32 },
    /// A control request (the debug level) or a packet too short to answer.
    Ignored,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Answer {
    Error(&'static str),
    Host {
        unit: u8,
        addresses: Vec<Vec<u8>>,
        names: Vec<Vec<u8>>,
    },
}

pub(super) fn parse(packet: &[u8]) -> Request {
    let Some((serial, rest)) = packet.split_first_chunk::<4>() else {
        return Request::Ignored;
    };
    let serial = u32::from_be_bytes(*serial);
    let lookup = match rest {
        [OP_CANCEL_REQUEST, ..] => return Request::Cancel { serial },
        [OP_CONTROL, ..] | [] => return Request::Ignored,
        [OP_GETHOSTBYNAME, proto, name @ ..] => {
            // The name ends at its terminating zero.
            let name = name.split(|&byte| byte == 0).next().unwrap_or(name);
            match *proto {
                PROTO_IPV4 => Lookup::Name { unit: UNIT_IPV4, name: name.to_vec() },
                PROTO_IPV6 => Lookup::Name { unit: UNIT_IPV6, name: name.to_vec() },
                _ => Lookup::Unsupported,
            }
        }
        [OP_GETHOSTBYADDR, PROTO_IPV4, address @ ..] if address.len() >= 4 => {
            Lookup::Address(address[..4].to_vec())
        }
        [OP_GETHOSTBYADDR, PROTO_IPV6, address @ ..] if address.len() >= 16 => {
            Lookup::Address(address[..16].to_vec())
        }
        _ => Lookup::Unsupported,
    };
    Request::Lookup { serial, lookup }
}

pub(super) fn encode(serial: u32, answer: &Answer) -> Vec<u8> {
    let mut reply = serial.to_be_bytes().to_vec();
    match answer {
        Answer::Error(reason) => {
            reply.push(UNIT_ERROR);
            reply.extend_from_slice(reason.as_bytes());
            reply.push(0);
        }
        Answer::Host { unit, addresses, names } => {
            reply.push(*unit);
            reply.extend_from_slice(&(addresses.len() as u32).to_be_bytes());
            for address in addresses {
                reply.extend_from_slice(address);
            }
            reply.extend_from_slice(&(names.len() as u32).to_be_bytes());
            for name in names {
                reply.extend_from_slice(name);
                reply.push(0);
            }
        }
    }
    reply
}
