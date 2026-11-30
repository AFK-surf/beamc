//! Tiny SysV / BSD-common `ar` archive writer.
//!
//! The linker (`cc` / `clang`) accepts `.a` archives of relocatable objects as link inputs
//! identically to loose `.o` files, so the per-module CAS path (`beamc-driver`'s
//! `--cache-dir` incremental build) hands one archive of cached objects to the link stage
//! rather than reinventing partial ELF linking. The writer emits the common ar format
//! (`!<arch>\n` header + 60-byte per-member header, no symbol index: `ranlib` isn't
//! needed — `cc` runs its own indexer) which both GNU binutils and macOS libtool read.

use std::fmt::Write as _;

const MAGIC: &str = "!<arch>\n";

/// Builds an `ar` archive with members `(name, bytes)`, in order.
/// Names are truncated to 15 bytes (SysV short-form) and padded with spaces as `ar` requires.
pub fn write_archive(members: &[(String, Vec<u8>)]) -> Vec<u8> {
    let mut out = Vec::with_capacity(
        MAGIC.len() + members.iter().map(|(_, b)| 60 + b.len() + 1).sum::<usize>(),
    );
    out.extend_from_slice(MAGIC.as_bytes());
    for (name, bytes) in members {
        // Truncate to 15 bytes, append '/' terminator (SysV convention) and space-pad to 16.
        let short = name.as_bytes();
        let short = if short.len() > 15 { &short[..15] } else { short };
        let mut hdr = Vec::with_capacity(60);
        let mut name_field = Vec::with_capacity(16);
        name_field.extend_from_slice(short);
        name_field.push(b'/');
        while name_field.len() < 16 {
            name_field.push(b' ');
        }
        hdr.extend_from_slice(&name_field);
        // Timestamp, uid, gid, mode: fixed deterministic values (reproducible archives).
        write_space_padded(&mut hdr, "0", 12); // mtime
        write_space_padded(&mut hdr, "0", 6); // uid
        write_space_padded(&mut hdr, "0", 6); // gid
        write_space_padded(&mut hdr, "644", 8); // mode
        let mut size_s = String::new();
        let _ = write!(size_s, "{}", bytes.len());
        write_space_padded(&mut hdr, &size_s, 10);
        hdr.extend_from_slice(b"`\n");
        debug_assert_eq!(hdr.len(), 60);
        out.extend_from_slice(&hdr);
        out.extend_from_slice(bytes);
        if bytes.len() % 2 != 0 {
            out.push(b'\n');
        }
    }
    out
}

fn write_space_padded(out: &mut Vec<u8>, s: &str, width: usize) {
    let bytes = s.as_bytes();
    let n = bytes.len().min(width);
    out.extend_from_slice(&bytes[..n]);
    for _ in n..width {
        out.push(b' ');
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn archive_round_trips_member_layout() {
        let members: Vec<(String, Vec<u8>)> = vec![
            ("a.o".into(), b"hello".to_vec()),
            ("bbbbbbbbbbbbbbbbbbb.o".into(), b"world!".to_vec()),
        ];
        let a = write_archive(&members);
        assert!(a.starts_with(b"!<arch>\n"));
        // `hello` at offset 8 + 60 = 68.
        assert_eq!(&a[68..73], b"hello");
        // Odd-sized members are newline-padded.
        assert_eq!(a[73], b'\n');
        // Second member header begins right after the padding byte.
        assert_eq!(&a[74..74 + 16], b"bbbbbbbbbbbbbbb/");
    }
}
