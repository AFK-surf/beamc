//! `erlang:decode_packet/3` (Track 11A): the ERTS packet parser
//! (`erts/emulator/beam/packet_parser.c`, OTP 29), used by ranch/cowboy/bandit-style socket
//! code and `inet`-free HTTP parsing.
//!
//! Supported types: `raw`/`0`, `1`, `2`, `4`, `sunrm`, `fcgi`, `tpkt`, `line` and
//! `http`/`httph`/`http_bin`/`httph_bin` (request line, status line, headers with the
//! ERTS header-name normalization and well-known header atoms, `http_eoh`, `http_error`).
//! `asn1`, `cdr` and `ssl_tls` are `badarg` (not used by the apps this runtime targets).

use crate::bif::{BifResult, Exc};
use crate::heap::{self, TermAlloc};
use crate::process::Process;
use crate::term::Eterm;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Ty {
    Raw,
    P1,
    P2,
    P4,
    Rm,
    Fcgi,
    Tpkt,
    Line,
    Http { headers: bool, bin: bool },
}

/// Well-known header names (`http_hdr_strings`); `{http_header, Index + 1, Atom, ...}`.
const HTTP_HEADERS: [&str; 52] = [
    "Cache-Control",
    "Connection",
    "Date",
    "Pragma",
    "Transfer-Encoding",
    "Upgrade",
    "Via",
    "Accept",
    "Accept-Charset",
    "Accept-Encoding",
    "Accept-Language",
    "Authorization",
    "From",
    "Host",
    "If-Modified-Since",
    "If-Match",
    "If-None-Match",
    "If-Range",
    "If-Unmodified-Since",
    "Max-Forwards",
    "Proxy-Authorization",
    "Range",
    "Referer",
    "User-Agent",
    "Age",
    "Location",
    "Proxy-Authenticate",
    "Public",
    "Retry-After",
    "Server",
    "Vary",
    "Warning",
    "Www-Authenticate",
    "Allow",
    "Content-Base",
    "Content-Encoding",
    "Content-Language",
    "Content-Length",
    "Content-Location",
    "Content-Md5",
    "Content-Range",
    "Content-Type",
    "Etag",
    "Expires",
    "Last-Modified",
    "Accept-Ranges",
    "Set-Cookie",
    "Set-Cookie2",
    "X-Forwarded-For",
    "Cookie",
    "Keep-Alive",
    "Proxy-Connection",
];

/// Method atoms (`http_meth_strings`).
const HTTP_METHODS: [&str; 7] = ["OPTIONS", "GET", "HEAD", "POST", "PUT", "DELETE", "TRACE"];

const HTTP_MAX_NAME_LEN: usize = 50;

fn a(s: &str) -> Eterm {
    crate::atom::atom(s)
}

fn get_u32(t: Eterm) -> Option<u32> {
    t.as_small().and_then(|v| u32::try_from(v).ok())
}

/// `erlang:decode_packet(Type, Bin, Options)`.
pub fn decode_packet(p: &mut Process, x: &[Eterm]) -> BifResult {
    let ty = match x[0] {
        t if t == Eterm::small(0) || t == a("raw") => Ty::Raw,
        t if t == Eterm::small(1) => Ty::P1,
        t if t == Eterm::small(2) => Ty::P2,
        t if t == Eterm::small(4) => Ty::P4,
        t if t == a("sunrm") => Ty::Rm,
        t if t == a("fcgi") => Ty::Fcgi,
        t if t == a("tpkt") => Ty::Tpkt,
        t if t == a("line") => Ty::Line,
        t if t == a("http") => Ty::Http {
            headers: false,
            bin: false,
        },
        t if t == a("httph") => Ty::Http {
            headers: true,
            bin: false,
        },
        t if t == a("http_bin") => Ty::Http {
            headers: false,
            bin: true,
        },
        t if t == a("httph_bin") => Ty::Http {
            headers: true,
            bin: true,
        },
        _ => return Err(Exc::badarg()),
    };
    let bin = x[1];
    if !bin.is_bitstring() || x[2].proper_list_len().is_none() {
        return Err(Exc::badarg());
    }
    let (mut max_plen, mut trunc_len, mut delim) = (0u32, 0u32, b'\n');
    for o in x[2].list_iter() {
        let ok = o.is_tuple() && o.tuple_elems().len() == 2 && {
            let (k, v) = (o.tuple_elems()[0], o.tuple_elems()[1]);
            match get_u32(v) {
                Some(v) if k == a("packet_size") => {
                    max_plen = v;
                    true
                }
                Some(v) if k == a("line_length") => {
                    trunc_len = v;
                    true
                }
                Some(v) if k == a("line_delimiter") && ty == Ty::Line && v <= 255 => {
                    delim = v as u8;
                    true
                }
                _ => false,
            }
        };
        if !ok {
            return Err(Exc::badarg());
        }
    }
    // ERTS accepts any whole-byte binary (`is_binary`); a bitstring with trailing bits is `badarg`.
    let data = crate::binary::borrow_binary(bin).ok_or_else(Exc::badarg)?;
    let mut http_state = matches!(ty, Ty::Http { headers: true, .. });
    let plen = match get_length(ty, &data, max_plen, trunc_len, delim) {
        Length::Error => {
            return Ok(heap::make_tuple(p, &[Eterm::ERROR, a("invalid")]));
        }
        Length::More(None) => {
            return Ok(heap::make_tuple(p, &[a("more"), Eterm::UNDEFINED]));
        }
        Length::More(Some(n)) => {
            let n = heap::make_int(p, n as i64);
            return Ok(heap::make_tuple(p, &[a("more"), n]));
        }
        Length::Packet(n) if n > data.len() => {
            let n = heap::make_int(p, n as i64);
            return Ok(heap::make_tuple(p, &[a("more"), n]));
        }
        Length::Packet(n) => n,
    };
    let packet = &data[..plen];
    let res = match ty {
        Ty::Http { bin, .. } => http_parse(p, packet, &mut http_state, bin),
        _ => {
            let (start, len) = body(ty, packet);
            sub(p, bin, &data, start, len)
        }
    };
    let rest = sub(p, bin, &data, plen, data.len() - plen);
    Ok(heap::make_tuple(p, &[Eterm::OK, res, rest]))
}

/// Byte range `[start, start + len)` of the binary `bin` whose bytes are `data`: a sub-binary
/// (as in ERTS, no copy of a large packet body), or a heap binary when short.
fn sub(p: &mut Process, bin: Eterm, data: &[u8], start: usize, len: usize) -> Eterm {
    if len <= crate::term::HEAP_BIN_LIMIT {
        return heap::make_binary(p, &data[start..start + len]);
    }
    let (root, off) = crate::binary::unwrap_root(bin);
    heap::make_sub_binary(p, root, off + start as u64 * 8, len as u64 * 8)
}

pub(crate) enum Length {
    Error,
    /// `{more, undefined}` (`None`) or `{more, Total}`.
    More(Option<usize>),
    Packet(usize),
}

/// `packet_get_length`.
pub(crate) fn get_length(ty: Ty, d: &[u8], max_plen: u32, trunc_len: u32, delim: u8) -> Length {
    let n = d.len();
    let be = |b: &[u8]| b.iter().fold(0u64, |acc, &x| acc << 8 | x as u64);
    let (hlen, plen) = match ty {
        Ty::Raw => {
            return if n == 0 {
                Length::More(None)
            } else {
                Length::Packet(n)
            }
        }
        Ty::P1 | Ty::P2 | Ty::P4 | Ty::Rm => {
            let h = match ty {
                Ty::P1 => 1,
                Ty::P2 => 2,
                _ => 4,
            };
            if n < h {
                return Length::More(None);
            }
            let mut l = be(&d[..h]);
            if ty == Ty::Rm {
                l &= 0x7fff_ffff;
            }
            (h, l)
        }
        Ty::Fcgi => {
            if n < 8 {
                return Length::More(None);
            }
            if d[0] != 1 {
                return Length::Error;
            }
            (8, (be(&d[4..6]) + d[6] as u64))
        }
        Ty::Tpkt => {
            if n < 4 {
                return Length::More(None);
            }
            if d[0] != 3 {
                return Length::Error;
            }
            // Unsigned C arithmetic: a length field below 4 wraps to a huge size.
            (4, (be(&d[2..4]) as u32).wrapping_sub(4) as u64)
        }
        Ty::Line => {
            let (max, trunc) = (max_plen as usize, trunc_len as usize);
            return match find_delimiter(d, delim) {
                None => {
                    if max != 0 && n > max {
                        Length::Error
                    } else if trunc != 0 && n >= trunc {
                        Length::Packet(trunc)
                    } else {
                        Length::More(None)
                    }
                }
                Some(i) => {
                    let len = i + 1;
                    if max != 0 && len > max {
                        Length::Error
                    } else if trunc != 0 && len > trunc {
                        Length::Packet(trunc)
                    } else {
                        Length::Packet(len)
                    }
                }
            };
        }
        Ty::Http { headers, .. } => return http_length(d, headers, max_plen, trunc_len),
    };
    // `remain`.
    let max = if max_plen == 0 {
        (i32::MAX as u64) - hlen as u64
    } else {
        max_plen as u64
    };
    if plen > max {
        return Length::Error;
    }
    let total = hlen as u64 + plen;
    if (n as u64) < total {
        Length::More(Some(total as usize))
    } else {
        Length::Packet(total as usize)
    }
}

fn find_delimiter(data: &[u8], delim: u8) -> Option<usize> {
    let found = data.iter().position(|&c| c == delim);
    crate::work::count(found.map_or(data.len(), |i| i + 1), crate::work::SCAN_BYTES);
    found
}

fn http_length(d: &[u8], headers: bool, max_plen: u32, trunc_len: u32) -> Length {
    let n = d.len();
    if (n == 1 && d[0] == b'\n') || (n == 2 && d[0] == b'\r' && d[1] == b'\n') {
        return Length::Packet(n);
    }
    let max = if max_plen == 0 { trunc_len } else { max_plen } as usize;
    let mut from = 0usize;
    loop {
        let Some(i) = find_delimiter(&d[from..], b'\n') else {
            if max != 0 && n >= max {
                return Length::Error;
            }
            return Length::More(None);
        };
        let plen = from + i + 1;
        if !headers {
            if max != 0 && plen > max {
                return Length::Error;
            }
            return Length::Packet(plen);
        }
        if plen < n {
            if (d[plen] == b' ' || d[plen] == b'\t') && plen > 2 {
                // Header value continues on the next line.
                from = plen;
                continue;
            }
            if max != 0 && plen > max {
                return Length::Error;
            }
            return Length::Packet(plen);
        }
        if max != 0 && plen > max {
            return Length::Error;
        }
        return Length::More(None);
    }
}

/// `packet_get_body`: `(start, len)` of the packet body.
pub(crate) fn body(ty: Ty, packet: &[u8]) -> (usize, usize) {
    let n = packet.len();
    match ty {
        Ty::P1 => (1, n - 1),
        Ty::P2 => (2, n - 2),
        Ty::P4 => (4, n - 4),
        Ty::Fcgi => (0, n - packet[6] as usize),
        _ => (0, n),
    }
}

/// `tspecial` of the ERTS HTTP parser.
fn is_tspecial(c: u8) -> bool {
    // ERTS: 0..=32 and 128.. are special, 127 (DEL) is not.
    !(33..128).contains(&c) || b"()<>@,;:\\\"/[]?={} \t".contains(&c)
}

fn is_sp(c: u8) -> bool {
    c == b' ' || c == b'\t'
}

/// An HTTP string: a charlist, or (`http_bin`) a binary.
fn hstr(p: &mut impl TermAlloc, s: &[u8], bin: bool) -> Eterm {
    if bin {
        heap::make_binary(p, s)
    } else {
        heap::make_bytelist(p, s)
    }
}

/// `packet_parse_http` + the Erlang callbacks of `erl_bif_port.c`.
pub(crate) fn http_parse(p: &mut impl TermAlloc, buf: &[u8], state: &mut bool, bin: bool) -> Eterm {
    match http_parse_inner(p, buf, state, bin) {
        Some(t) => t,
        None => {
            let line = hstr(p, buf, bin);
            heap::make_tuple(p, &[a("http_error"), line])
        }
    }
}

/// Decimal digits at `*i` read as ERTS's `packet_parser.c` reads them, into a C `int`
/// (`v = 10*v + digit`) that wraps: `HTTP/4294967297.1` is version `{1,1}` and a value
/// past `INT_MAX` comes out negative, as `make_small` of that `int` gives it. `None` when
/// there are no digits.
fn digits(s: &[u8], i: &mut usize) -> Option<i64> {
    let start = *i;
    let mut v: i32 = 0;
    while *i < s.len() && s[*i].is_ascii_digit() {
        v = v.wrapping_mul(10).wrapping_add(i32::from(s[*i] - b'0'));
        *i += 1;
    }
    (*i > start).then_some(i64::from(v))
}

fn skip_sp(s: &[u8], i: &mut usize) -> bool {
    let start = *i;
    while *i < s.len() && is_sp(s[*i]) {
        *i += 1;
    }
    *i > start
}

/// `HTTP/Major.Minor` at `*i`.
fn http_version(s: &[u8], i: &mut usize) -> Option<(i64, i64)> {
    if !s[*i..].starts_with(b"HTTP/") {
        return None;
    }
    *i += 5;
    let major = digits(s, i)?;
    if *i >= s.len() || s[*i] != b'.' {
        return None;
    }
    *i += 1;
    let minor = digits(s, i)?;
    Some((major, minor))
}

fn http_parse_inner(
    p: &mut impl TermAlloc,
    buf: &[u8],
    state: &mut bool,
    bin: bool,
) -> Option<Eterm> {
    // Remove the trailing CRLF (or LF).
    let mut n = buf.len();
    if n >= 2 && buf[n - 2] == b'\r' {
        n -= 2;
    } else if n >= 1 && buf[n - 1] == b'\n' {
        n -= 1;
    }
    let s = &buf[..n];
    if !*state {
        if s.starts_with(b"HTTP/") {
            // Status-Line = HTTP-Version SP Status-Code SP Reason-Phrase
            let mut i = 0;
            let (major, minor) = http_version(s, &mut i)?;
            if i == s.len() || !skip_sp(s, &mut i) {
                return None;
            }
            let status = digits(s, &mut i).unwrap_or(0);
            if !skip_sp(s, &mut i) && i < s.len() {
                return None;
            }
            *state = true;
            let phrase = hstr(p, &s[i..], bin);
            let ver = heap::make_tuple(p, &[Eterm::small(major), Eterm::small(minor)]);
            return Some(heap::make_tuple(
                p,
                &[a("http_response"), ver, Eterm::small(status), phrase],
            ));
        }
        // Request-Line = Method SP Request-URI SP HTTP-Version
        let mut i = 0;
        while i < s.len() && !is_tspecial(s[i]) {
            i += 1;
        }
        let meth = &s[..i];
        if i == s.len() || meth.is_empty() || !is_sp(s[i]) {
            return None;
        }
        skip_sp(s, &mut i);
        let uri_start = i;
        while i < s.len() && !is_sp(s[i]) {
            i += 1;
        }
        let uri = &s[uri_start..i];
        if uri.is_empty() {
            return None;
        }
        skip_sp(s, &mut i);
        let (major, minor) = if i == s.len() {
            (0, 9)
        } else {
            if s.len() - i < 8 {
                return None;
            }
            http_version(s, &mut i)?
        };
        *state = true;
        let meth_t = match HTTP_METHODS.iter().find(|m| m.as_bytes() == meth) {
            Some(m) => a(m),
            None => hstr(p, meth, bin),
        };
        let uri_t = http_uri(p, uri, bin);
        let ver = heap::make_tuple(p, &[Eterm::small(major), Eterm::small(minor)]);
        return Some(heap::make_tuple(
            p,
            &[a("http_request"), meth_t, uri_t, ver],
        ));
    }
    if s.is_empty() {
        *state = false;
        return Some(a("http_eoh"));
    }
    // Header: canonical name ("content-type" -> "Content-Type").
    let mut name = Vec::with_capacity(HTTP_MAX_NAME_LEN);
    let mut up = true;
    let mut i = 0;
    while !is_tspecial(s[i]) {
        if name.len() < HTTP_MAX_NAME_LEN {
            let mut c = s[i];
            if up {
                c = c.to_ascii_uppercase();
                up = false;
            } else if c.is_ascii_uppercase() {
                c = c.to_ascii_lowercase();
            } else if c == b'-' {
                up = true;
            }
            name.push(c);
        }
        i += 1;
        if i == s.len() {
            return None;
        }
    }
    if i == 0 || s[i] != b':' {
        return None;
    }
    let name_len = i;
    i += 1;
    skip_sp(s, &mut i);
    let (bit, name_t) = if name_len <= HTTP_MAX_NAME_LEN {
        match HTTP_HEADERS
            .iter()
            .position(|h| h.as_bytes() == name.as_slice())
        {
            Some(ix) => (ix as i64 + 1, a(HTTP_HEADERS[ix])),
            None => (0, hstr(p, &name, bin)),
        }
    } else {
        (0, hstr(p, &s[..name_len], bin))
    };
    let oname = hstr(p, &s[..name_len], bin);
    let value = hstr(p, &s[i..], bin);
    Some(heap::make_tuple(
        p,
        &[a("http_header"), Eterm::small(bit), name_t, oname, value],
    ))
}

/// `http_parse_uri` + `http_bld_uri`.
fn http_uri(p: &mut impl TermAlloc, u: &[u8], bin: bool) -> Eterm {
    if u == b"*" {
        return a("*");
    }
    if u.len() <= 1 || u[0] == b'/' {
        let s = hstr(p, u, bin);
        return heap::make_tuple(p, &[a("abs_path"), s]);
    }
    let lower: Vec<u8> = u.iter().take(8).map(|c| c.to_ascii_lowercase()).collect();
    let scheme = if lower.starts_with(b"http://") {
        Some((a("http"), 7))
    } else if lower.starts_with(b"https://") {
        Some((a("https"), 8))
    } else {
        None
    };
    if let Some((sch, skip)) = scheme {
        let rest = &u[skip..];
        let (hostport, path): (&[u8], &[u8]) = match rest.iter().position(|&c| c == b'/') {
            None => (rest, b"/"),
            Some(i) => (&rest[..i], &rest[i..]),
        };
        let (host, port) = absolute_host(hostport);
        let host_t = hstr(p, host, bin);
        let path_t = hstr(p, path, bin);
        let port_t = match port {
            0 => Eterm::UNDEFINED,
            n => Eterm::small(n),
        };
        return heap::make_tuple(p, &[a("absoluteURI"), sch, host_t, port_t, path_t]);
    }
    match u.iter().position(|&c| c == b':') {
        None => hstr(p, u, bin),
        Some(i) => {
            let s1 = hstr(p, &u[..i], bin);
            let s2 = hstr(p, &u[i + 1..], bin);
            heap::make_tuple(p, &[a("scheme"), s1, s2])
        }
    }
}

/// `host[:port]` / `[v6]:port` of an absolute URI (`http_parse_absoluteURI`); port 0 =
/// undefined. The port is read as ERTS reads it (see [`digits`]), so one past `INT_MAX`
/// wraps and may come out negative, as in OTP.
fn absolute_host(hp: &[u8]) -> (&[u8], i64) {
    let Some(colon) = hp.iter().position(|&c| c == b':') else {
        return (hp, 0);
    };
    let port_of = |s: &[u8]| -> i64 {
        let mut i = 0;
        let v = digits(s, &mut i).unwrap_or(0);
        if i == s.len() && v != 0 {
            v
        } else {
            0
        }
    };
    if hp[0] == b'[' {
        if let Some(close) = hp.iter().position(|&c| c == b']') {
            let host = &hp[..close + 1];
            let last_colon = hp.iter().rposition(|&c| c == b':');
            let port = if last_colon == Some(close + 1) {
                port_of(&hp[close + 2..])
            } else {
                0
            };
            return (host, port);
        }
    }
    (&hp[..colon], port_of(&hp[colon + 1..]))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::binary::{self, BitWriter};

    #[test]
    fn decode_packet_accepts_unaligned_whole_byte_sub_binary() {
        let mut p = Process::new(
            990_328,
            crate::process::Entry::Rust(None),
            crate::process::MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        );
        let payload = b"hello\ntail";
        let mut w = BitWriter::default();
        w.put_bits(0b101, 3);
        for &b in payload {
            w.put_bits(b as u64, 8);
        }
        w.put_bits(0b01010, 5);
        let backing = w.finish(&mut p);
        let unaligned = heap::make_sub_binary(&mut p, backing, 3, payload.len() as u64 * 8);
        assert!(unaligned.is_binary());
        assert!(binary::as_bytes(unaligned).is_none());

        let out = decode_packet(&mut p, &[a("line"), unaligned, Eterm::NIL]).unwrap();
        let elems = out.tuple_elems();
        assert_eq!(elems[0], Eterm::OK);
        assert_eq!(binary::to_bytes(elems[1]), b"hello\n");
        assert_eq!(binary::to_bytes(elems[2]), b"tail");

        // Non-whole-byte bitstring must still raise badarg.
        let non_binary = heap::make_sub_binary(&mut p, backing, 3, 15);
        assert_eq!(
            decode_packet(&mut p, &[a("line"), non_binary, Eterm::NIL]),
            Err(Exc::badarg())
        );

        // Nested non-byte-aligned sub-binary where BOTH `body` (>64B) and `rest` (>64B)
        // exceed `HEAP_BIN_LIMIT`, asserting zero-copy `unwrap_root` root & exact bit offsets.
        let body_bytes: Vec<u8> = (0u8..80u8).map(|i| b'a' + (i % 26)).collect();
        let rest_bytes: Vec<u8> = (0u8..70u8).map(|i| b'A' + (i % 26)).collect();
        let mut framed = Vec::with_capacity(4 + body_bytes.len() + rest_bytes.len());
        framed.extend_from_slice(&(body_bytes.len() as u32).to_be_bytes());
        framed.extend_from_slice(&body_bytes);
        framed.extend_from_slice(&rest_bytes);

        let mut w2 = BitWriter::default();
        w2.put_bits(0b11011, 5); // outer 5-bit prefix
        w2.put_bits(0xAA, 8); // 1 extra byte before inner sub-binary
        for &b in &framed {
            w2.put_bits(b as u64, 8);
        }
        w2.put_bits(0b010, 3);
        let root_bin = w2.finish(&mut p);
        let outer_sub = heap::make_sub_binary(&mut p, root_bin, 5, (1 + framed.len()) as u64 * 8);
        let nested_sub = heap::make_sub_binary(&mut p, outer_sub, 8, framed.len() as u64 * 8);
        let (orig_root, orig_off) = binary::unwrap_root(nested_sub);
        assert_eq!(orig_off, 5 + 8);

        let out2 = decode_packet(&mut p, &[Eterm::small(4), nested_sub, Eterm::NIL]).unwrap();
        let elems2 = out2.tuple_elems();
        assert_eq!(elems2[0], Eterm::OK);
        let (body_root, body_off) = binary::unwrap_root(elems2[1]);
        let (rest_root, rest_off) = binary::unwrap_root(elems2[2]);
        assert_eq!(body_root, orig_root);
        assert_eq!(rest_root, orig_root);
        assert_eq!(body_off, orig_off + 4 * 8);
        assert_eq!(rest_off, orig_off + (4 + body_bytes.len()) as u64 * 8);
        assert_eq!(binary::to_bytes(elems2[1]), body_bytes);
        assert_eq!(binary::to_bytes(elems2[2]), rest_bytes);
    }

    /// Numbers in an HTTP line are read into a C `int` that wraps, as in ERTS: these are the
    /// terms OTP 29's `erlang:decode_packet(http_bin, ...)` gives (an HTTP server that checks
    /// the version text itself, as Bandit does, relies on it).
    #[test]
    fn http_numbers_wrap_like_a_c_int() {
        let mut p = Process::new(
            990_329,
            crate::process::Entry::Rust(None),
            crate::process::MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        );
        let mut parse = |line: &[u8]| {
            let bin = heap::make_binary(&mut p, line);
            let out = decode_packet(&mut p, &[a("http_bin"), bin, Eterm::NIL]).unwrap();
            let elems = out.tuple_elems();
            assert_eq!(elems[0], Eterm::OK, "{line:?}");
            elems[1].tuple_elems().to_vec()
        };
        let version = |t: Eterm| {
            let v = t.tuple_elems();
            (v[0].as_small().unwrap(), v[1].as_small().unwrap())
        };
        for (line, expected) in [
            (&b"GET / HTTP/4294967297.1\r\n"[..], (1, 1)),
            (b"GET / HTTP/1.4294967297\r\n", (1, 1)),
            (b"GET / HTTP/1.18446744073709551617\r\n", (1, 1)),
            (b"GET / HTTP/4294967297.0\r\n", (1, 0)),
            (b"GET / HTTP/2147483648.0\r\n", (-2147483648, 0)),
        ] {
            let request = parse(line);
            assert_eq!(request[0], a("http_request"), "{line:?}");
            assert_eq!(version(request[3]), expected, "{line:?}");
        }
        let response = parse(b"HTTP/4294967297.1 4294967497 OK\r\n");
        assert_eq!(response[0], a("http_response"));
        assert_eq!(version(response[1]), (1, 1));
        assert_eq!(response[2].as_small(), Some(201));
        // The port of an absolute URI: 2^32 + 80 is 80; 2^32 wraps to 0, which is no port.
        for (line, port) in [
            (&b"GET http://h:4294967376/ HTTP/1.1\r\n"[..], Eterm::small(80)),
            (b"GET http://[::1]:4294967376/ HTTP/1.1\r\n", Eterm::small(80)),
            (b"GET http://h:4294967296/ HTTP/1.1\r\n", Eterm::UNDEFINED),
        ] {
            let uri = parse(line)[2].tuple_elems().to_vec();
            assert_eq!(uri[0], a("absoluteURI"), "{line:?}");
            assert_eq!(uri[3], port, "{line:?}");
        }
    }
}
