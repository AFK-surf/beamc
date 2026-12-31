//! OTP's `inet_gethost` port program on the reactor: the host answers for the names of its
//! network (`socket_lookup`), at once.

use super::inet_gethost_protocol::*;

#[link(wasm_import_module = "beamrt_host")]
extern "C" {
    #[link_name = "socket_lookup"]
    fn host_lookup(family: i32, name: *const u8, len: usize, addrs: *mut u8, cap: usize) -> i32;
}

/// The most addresses asked for one name.
const MAX_ADDRESSES: usize = 16;

pub(super) struct Resolver;

impl Resolver {
    /// One packet from the port's owner, and its reply.
    #[must_use]
    pub(super) fn command(&mut self, packet: &[u8]) -> Option<Vec<u8>> {
        match parse(packet) {
            Request::Ignored | Request::Cancel { .. } => None,
            Request::Lookup { serial, lookup } => Some(encode(serial, &resolve(&lookup))),
        }
    }
}

fn loopback(unit: u8) -> Vec<u8> {
    match unit {
        UNIT_IPV4 => vec![127, 0, 0, 1],
        _ => std::net::Ipv6Addr::LOCALHOST.octets().to_vec(),
    }
}

fn resolve(lookup: &Lookup) -> Answer {
    let (unit, name, addresses) = match lookup {
        Lookup::Name { unit, name } if name == b"localhost" => {
            (*unit, name.clone(), vec![loopback(*unit)])
        }
        Lookup::Name { unit, name } => match ask_host(*unit, name) {
            Ok(addresses) => (*unit, name.clone(), addresses),
            Err(reason) => return Answer::Error(reason),
        },
        Lookup::Address(address) => {
            let unit = address.len() as u8;
            if *address != loopback(unit) {
                return Answer::Error(NOT_FOUND);
            }
            (unit, b"localhost".to_vec(), vec![address.clone()])
        }
        Lookup::Unsupported => return Answer::Error(NOT_SUPPORTED),
    };
    Answer::Host { unit, addresses, names: vec![name] }
}

fn ask_host(unit: u8, name: &[u8]) -> Result<Vec<Vec<u8>>, &'static str> {
    let size = usize::from(unit);
    let mut addresses = [0; MAX_ADDRESSES * UNIT_IPV6 as usize];
    let cap = MAX_ADDRESSES * size;
    let family = if unit == UNIT_IPV4 { 4 } else { 6 };
    let written = unsafe {
        host_lookup(family, name.as_ptr(), name.len(), addresses.as_mut_ptr(), cap)
    };
    match usize::try_from(written) {
        Ok(0) => Err(NOT_FOUND),
        Ok(n) if n <= cap && n % size == 0 => {
            Ok(addresses[..n].chunks(size).map(<[u8]>::to_vec).collect())
        }
        Ok(_) => Err(INTERNAL),
        Err(_) if written == -crate::sys::errno::EAGAIN => Err(TRY_AGAIN),
        Err(_) => Err(NOT_FOUND),
    }
}
