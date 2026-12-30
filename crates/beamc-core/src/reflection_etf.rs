//! The certified build's allowlist for the ETF a module carries in its `Attr` / `CInf` chunks.
//!
//! The compiler copies those bytes unchanged into the reflection tail
//! (`module_reflection::reflection_tail`), and the runtime decodes them when the program calls
//! `erlang:get_module_info(M, attributes | compile)` (beamrt `bif.rs` `module_info_etf`), an F0
//! builtin. The result is the BIF row's return value, so it must have a `FullRepr`
//! (`Sim/FullRepr.lean`). A hand-made `Attr` chunk could hold a local fun (`NEW_FUN_EXT`), which
//! the decoder interns as a remote descriptor with no code (`program::resolve_fun_entry`, no
//! `FullRepr`), a map or an external fun `fun M:F/A` (`EXPORT_EXT`; neither has a `FullRepr` yet,
//! SCOPE `ATTR-MAP`). The certified build therefore accepts only the tags whose decoded values
//! have one (META-RT `RT-MODULE-INFO-ETF`): integers, floats, atoms, `[]`, strings, lists, tuples,
//! and binaries and bitstrings. Every module of OTP 29 passes.

/// The version byte every ETF term starts with.
const VERSION: u8 = 131;

fn u8_at(e: &[u8], p: usize) -> usize {
    if p < e.len() {
        e[p] as usize
    } else {
        0
    }
}

fn u16_at(e: &[u8], p: usize) -> usize {
    u8_at(e, p) * 256 + u8_at(e, p + 1)
}

fn u32_at(e: &[u8], p: usize) -> usize {
    u16_at(e, p) * 65536 + u16_at(e, p + 2)
}

/// One allowed tag `t` whose body starts at `p`: `(allowed, body bytes, terms that follow)`. A
/// length field past the end reads as `0`; the caller then finds the body too long (or the
/// terms missing) and refuses.
fn tag_step(e: &[u8], p: usize, t: u8) -> (bool, usize, usize) {
    match t {
        // SMALL_INTEGER_EXT, INTEGER_EXT
        97 => (true, 1, 0),
        98 => (true, 4, 0),
        // SMALL_BIG_EXT, LARGE_BIG_EXT: count, sign, digits
        110 => (true, 2 + u8_at(e, p), 0),
        111 => (true, 5 + u32_at(e, p), 0),
        // NEW_FLOAT_EXT, FLOAT_EXT
        70 => (true, 8, 0),
        99 => (true, 31, 0),
        // ATOM_EXT, ATOM_UTF8_EXT; SMALL_ATOM_EXT, SMALL_ATOM_UTF8_EXT
        100 | 118 => (true, 2 + u16_at(e, p), 0),
        115 | 119 => (true, 1 + u8_at(e, p), 0),
        // NIL_EXT, STRING_EXT
        106 => (true, 0, 0),
        107 => (true, 2 + u16_at(e, p), 0),
        // LIST_EXT: the elements, then the tail
        108 => (true, 4, u32_at(e, p) + 1),
        // SMALL_TUPLE_EXT, LARGE_TUPLE_EXT
        104 => (true, 1, u8_at(e, p)),
        105 => (true, 4, u32_at(e, p)),
        // BINARY_EXT; BIT_BINARY_EXT (length, last byte's bits, bytes)
        109 => (true, 4 + u32_at(e, p), 0),
        77 => (true, 5 + u32_at(e, p), 0),
        _ => (false, 0, 0),
    }
}

/// **Whether `e` is empty or one ETF term built from allowed tags only**, with no byte left over
/// (fail closed: a tag outside the list, a truncated body or trailing bytes refuse). Iterative:
/// one count of the terms still to read (the encoding is prefix order), never above the bytes
/// left, since every term takes at least one.
pub(crate) fn allowed(e: &[u8]) -> bool {
    if e.is_empty() {
        return true;
    }
    if e[0] != VERSION {
        return false;
    }
    let n = e.len();
    let mut p = 1;
    let mut pending = 1;
    let mut ok = true;
    while ok & (pending > 0) {
        if pending > n - p {
            ok = false;
        } else {
            let t = e[p];
            p += 1;
            pending -= 1;
            let (known, body, more) = tag_step(e, p, t);
            if known & (body <= n - p) {
                p += body;
                pending += more;
            } else {
                ok = false;
            }
        }
    }
    ok & (p == n)
}

#[cfg(test)]
mod tests {
    use super::allowed;

    #[test]
    fn allowed_terms() {
        assert!(allowed(&[]));
        // [{vsn, [1]}]
        assert!(allowed(&[131, 108, 0, 0, 0, 1, 104, 2, 119, 3, b'v', b's', b'n', 107, 0, 1, 1, 106]));
        // <<1:3>>, 1.0, a bignum
        assert!(allowed(&[131, 77, 0, 0, 0, 1, 3, 0x20]));
        assert!(allowed(&[131, 70, 0x3f, 0xf0, 0, 0, 0, 0, 0, 0]));
        assert!(allowed(&[131, 110, 2, 0, 1, 1]));
    }

    #[test]
    fn refused_terms() {
        // no version, trailing byte, truncated
        assert!(!allowed(&[106]));
        assert!(!allowed(&[131, 106, 106]));
        assert!(!allowed(&[131, 108, 0, 0, 0, 2, 106]));
        assert!(!allowed(&[131, 109, 0, 0, 0, 5, 1]));
        assert!(!allowed(&[131, 104, 255]));
        assert!(!allowed(&[131, 108, 0xff, 0xff, 0xff, 0xff]));
        // #{} (MAP_EXT), a local fun (NEW_FUN_EXT), a pid, a compressed term
        assert!(!allowed(&[131, 116, 0, 0, 0, 0]));
        assert!(!allowed(&[131, 112, 0, 0, 0, 0]));
        assert!(!allowed(&[131, 88]));
        assert!(!allowed(&[131, 80, 0, 0, 0, 1, 0]));
        // fun lists:map/2 (EXPORT_EXT: no FullRepr until #1650)
        assert!(!allowed(&[131, 113, 119, 5, b'l', b'i', b's', b't', b's', 119, 3, b'm', b'a', b'p', 97, 2]));
        // a map inside an allowed list
        assert!(!allowed(&[131, 108, 0, 0, 0, 1, 116, 0, 0, 0, 0, 106]));
    }

    /// A local fun (`NEW_FUN_EXT`) decodes to one that names a function outside the program
    /// (`beamrt::program::resolve_fun_entry`): refused as the tag it is, where nothing else of the
    /// term would be. META-LOAD's "the runtime builds no local fun of its own" rests on it (V5, 12-22).
    #[test]
    fn a_local_fun_is_refused_wherever_it_stands() {
        // Size, arity 1, uniq, index 0, no free variable, module m, old index 0, old uniq 0, pid nonode@nohost
        let mut fun = alloc::vec![112u8, 0, 0, 0, 0, 1];
        fun.extend_from_slice(&[7; 16]);
        fun.extend_from_slice(&[0, 0, 0, 0, 0, 0, 0, 0, 119, 1, b'm', 97, 0, 97, 0, 88, 119, 13]);
        fun.extend_from_slice(b"nonode@nohost");
        fun.extend_from_slice(&[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]);
        fun[4] = (fun.len() - 1) as u8;
        // the term itself; the value of an attribute, [{f, [_]}]; the tail of a list. A string in its place passes
        let string = alloc::vec![107u8, 0, 1, 1];
        for (pre, post) in [(&[131u8][..], &[][..]), (&[131, 108, 0, 0, 0, 1, 104, 2, 119, 1, b'f', 108, 0, 0, 0, 1], &[106, 106]), (&[131, 108, 0, 0, 0, 1, 106], &[])] {
            assert!(allowed(&[pre, &string[..], post].concat()));
            assert!(!allowed(&[pre, &fun[..], post].concat()));
        }
        // one byte after the tag's own: refused by the tag, not by what a walk over it would leave
        assert!(!super::tag_step(&fun, 1, 112).0);
    }
}
