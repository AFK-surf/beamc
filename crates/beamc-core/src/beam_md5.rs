//! OTP module identity computed from the significant BEAM chunks.

use crate::md5::Context;

const TAGS: [[u8; 4]; 11] = [
    *b"AtU8", *b"Atom", *b"Code", *b"StrT", *b"ImpT", *b"ExpT", *b"FunT", *b"LitT", *b"Meta",
    *b"Recs", *b"DbgB",
];

fn chunk_parts(bytes: &[u8]) -> Option<[Option<&[u8]>; TAGS.len()]> {
    let bytes = bytes.strip_prefix(b"FOR1")?;
    let (len, rest) = bytes.split_first_chunk::<4>()?;
    let mut rest = rest
        .get(..u32::from_be_bytes(*len) as usize)?
        .strip_prefix(b"BEAM")?;
    let mut parts = [None; TAGS.len()];
    while !rest.is_empty() {
        let (id, data, next) = chunk(rest)?;
        if let Some(i) = TAGS.iter().position(|tag| tag == id) {
            parts[i] = Some(data);
        }
        rest = next;
    }
    Some(parts)
}

fn chunk(bytes: &[u8]) -> Option<(&[u8; 4], &[u8], &[u8])> {
    let (tag, rest) = bytes.split_first_chunk::<4>()?;
    let (len, rest) = rest.split_first_chunk::<4>()?;
    let len = u32::from_be_bytes(*len) as usize;
    let data = rest.get(..len)?;
    let padded = (len + 3) & !3;
    Some((tag, data, rest.get(padded..).unwrap_or_default()))
}

/// Module checksum as exposed by OTP `module_info(md5)`. The obsolete FunT
/// uniqueness words are zeroed before hashing. Debug information is included
/// only when carried in the OTP executable DbgB chunk.
pub fn module_digest(bytes: &[u8]) -> Option<[u8; 16]> {
    let [atu8, atom, code, strings, imports, exports, funs, literals, meta, records, debug] =
        chunk_parts(bytes)?;
    let mut digest = Context::new();
    for part in [
        atu8.or(atom)?,
        code?,
        strings.unwrap_or_default(),
        imports?,
        exports?,
    ] {
        digest.update(part);
    }
    if let Some(funs) = funs.filter(|funs| !funs.is_empty()) {
        let (count, records) = funs.split_first_chunk::<4>()?;
        let (entries, remainder) = records.as_chunks::<24>();
        if !remainder.is_empty() || u32::from_be_bytes(*count) as usize != entries.len() {
            return None;
        }
        digest.update(count);
        for entry in entries {
            digest.update(&entry[..20]);
            digest.update(&[0; 4]);
        }
    }
    for part in [literals, meta, records, debug].into_iter().flatten() {
        digest.update(part);
    }
    Some(digest.finish())
}
