//! Place shared frame-move bodies near the functions that use them.

use alloc::string::String;
use alloc::vec::Vec;

use crate::encode::{enc_err, FuncCode, RelocKind, Relocation};
use crate::CompileError;

use super::branch_islands::{BranchIslands, BRANCH_REACH, ISLAND_SPAN, VENEER_SIZE};
use super::{bl, A64Emitter, RET};

const PREFIX: &str = "$beamc.a64.frame.v1.";
const HEX: &[u8; 16] = b"0123456789abcdef";
const GROUP_LIMIT: u64 = 64 * 1024 * 1024;
// Each ordinary branch fixup can add at most one veneer and alignment padding.
const FIXUP_BUDGET: u64 = VENEER_SIZE as u64 + 15;

pub(super) fn record(relocs: &mut Vec<Relocation>, e: &mut A64Emitter, start: usize) {
    let body = &e.buf[start..];
    let mut symbol = String::with_capacity(PREFIX.len() + 2 * body.len());
    symbol.push_str(PREFIX);
    // Descending keys group exact suffixes, with their longest body first.
    for &byte in body.iter().rev() {
        symbol.push(HEX[(byte >> 4) as usize] as char);
        symbol.push(HEX[(byte & 15) as usize] as char);
    }
    e.buf.resize(start, 0);
    relocs.push(Relocation {
        offset: e.pos(),
        kind: RelocKind::AArch64Call26,
        addend: 0,
        symbol,
    });
    e.w(bl(0));
}

fn veneer_budget(code: &FuncCode) -> u64 {
    // The relocation count covers local sites that are promoted to a fixup later.
    FIXUP_BUDGET * (code.func_fixups.len() + code.relocs.len()) as u64
}

fn budget(code: &FuncCode) -> u64 {
    let mut bytes = code.text.len() as u64 + 15 + veneer_budget(code);
    for reloc in &code.relocs {
        if let Some(key) = reloc.symbol.strip_prefix(PREFIX) {
            bytes += (key.len() / 2 + 4) as u64;
        }
    }
    bytes
}

pub(super) fn needs_inline(code: &FuncCode) -> bool {
    budget(code) > BRANCH_REACH - ISLAND_SPAN
        && code.relocs.iter().any(|r| r.symbol.starts_with(PREFIX))
}

fn take_sites(code: &mut FuncCode, base: u64, sites: &mut Vec<(String, u32)>) -> Result<(), CompileError> {
    let mut valid = true;
    code.relocs.retain_mut(|reloc| {
        if !reloc.symbol.starts_with(PREFIX) {
            return true;
        }
        let pos = reloc.offset as usize;
        let word = code.text.get(pos..pos.saturating_add(4));
        if reloc.kind == RelocKind::AArch64Call26 && reloc.addend == 0 && reloc.offset.is_multiple_of(4)
            && word == Some(bl(0).to_le_bytes().as_slice())
        {
            if let Ok(pos) = u32::try_from(base + u64::from(reloc.offset)) {
                sites.push((core::mem::take(&mut reloc.symbol), pos));
            } else {
                valid = false;
            }
        } else {
            valid = false;
        }
        false
    });
    if !valid {
        return Err(enc_err("invalid AArch64 frame-move call site"));
    }
    Ok(())
}

fn hex(value: u8) -> Option<u8> {
    match value {
        b'0'..=b'9' => Some(value - b'0'),
        b'a'..=b'f' => Some(value - b'a' + 10),
        _ => None,
    }
}

fn emit_body(text: &mut Vec<u8>, key: &[u8]) -> Result<(), CompileError> {
    if key.is_empty() || !key.len().is_multiple_of(8) {
        return Err(enc_err("invalid AArch64 frame-move body length"));
    }
    for byte in key.rchunks_exact(2) {
        let high = hex(byte[0]).ok_or_else(|| enc_err("invalid AArch64 frame-move body"))?;
        let low = hex(byte[1]).ok_or_else(|| enc_err("invalid AArch64 frame-move body"))?;
        text.push((high << 4) | low);
    }
    text.extend_from_slice(&RET.to_le_bytes());
    Ok(())
}

fn append_group(
    codes: &mut [FuncCode],
    text_end: &mut u64,
    patches: &mut Vec<(u32, u32)>,
) -> Result<(), CompileError> {
    let mut sites = Vec::new();
    for code in &mut *codes {
        let align = u64::from(code.align.max(1));
        let base = text_end.next_multiple_of(align);
        take_sites(code, base, &mut sites)?;
        *text_end = base + code.text.len() as u64;
    }
    sites.sort_unstable_by(|a, b| b.0.cmp(&a.0));
    let text = &mut codes[codes.len() - 1].text;
    let start_len = text.len();
    let mut body_key = "";
    let mut body_start = 0;
    for (symbol, pos) in &sites {
        let key = &symbol[PREFIX.len()..];
        if key.is_empty() || !key.len().is_multiple_of(8) {
            return Err(enc_err("invalid AArch64 frame-move suffix length"));
        }
        if !body_key.starts_with(key) {
            body_start = *text_end + (text.len() - start_len) as u64;
            emit_body(text, key.as_bytes())?;
            body_key = key;
        }
        let target = body_start + ((body_key.len() - key.len()) / 2) as u64;
        let target = u32::try_from(target).map_err(|_| enc_err("AArch64 frame-move body offset overflow"))?;
        patches.push((*pos, target));
    }
    *text_end += (text.len() - start_len) as u64;
    Ok(())
}

/// Append each pool at a function boundary. The budget includes both its
/// worst-case code and any intervening veneers inserted by branch relaxation.
pub(super) fn append(codes: &mut [FuncCode]) -> Result<Vec<(u32, u32)>, CompileError> {
    // A pool group can cross one island whose sources start before the group.
    // Allow for that island separately from the veneers budgeted inside the
    // group. An oversized function is followed by a cut at its end, where
    // insertion shifts the next function and its entire pool together.
    let incoming_veneers = codes.iter().map(veneer_budget).sum::<u64>().min(ISLAND_SPAN);
    let limit = GROUP_LIMIT.min(BRANCH_REACH - incoming_veneers);
    let mut patches = Vec::new();
    let mut start = 0;
    let mut bytes = 0;
    let mut text_end = 0;
    for i in 0..codes.len() {
        let next = budget(&codes[i]);
        if bytes + next > limit && i > start {
            append_group(&mut codes[start..i], &mut text_end, &mut patches)?;
            start = i;
            bytes = 0;
        }
        bytes += next;
    }
    if start < codes.len() {
        append_group(&mut codes[start..], &mut text_end, &mut patches)?;
    }
    Ok(patches)
}

pub(super) fn patch(
    e: &mut A64Emitter,
    islands: &BranchIslands,
    patches: Vec<(u32, u32)>,
) -> Result<(), CompileError> {
    for (pos, target) in patches {
        let from = islands.shifted(pos);
        let to = islands.shifted(target);
        let bytes = i64::from(to) - i64::from(from);
        let reach = BRANCH_REACH as i64;
        if !(-reach..reach).contains(&bytes) {
            return Err(enc_err("AArch64 frame-move pool out of call range"));
        }
        e.patch(from, bl((bytes / 4) as i32));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::encode::{empty_meta, FuncLayout};

    fn code(body: &[u8]) -> FuncCode {
        let mut emitter = A64Emitter::new();
        let mut relocs = Vec::new();
        emitter.buf.extend_from_slice(body);
        record(&mut relocs, &mut emitter, 0);
        FuncCode {
            text: emitter.buf,
            relocs,
            func_fixups: Vec::new(),
            prim_fixups: Vec::new(),
            sym_fixups: Vec::new(),
            layout: FuncLayout { start: 0, len: 4, safepoint_pcs: Vec::new() },
            meta: empty_meta(),
            align: 16,
            outline: crate::encode::OutlineInfo::default(),
        }
    }

    #[test]
    fn suffix_enters_shared_body_after_the_last_function() {
        let long = [1, 2, 3, 4, 5, 6, 7, 8];
        let mut codes = [code(&long), code(&long[4..])];
        assert_eq!(append(&mut codes).unwrap(), [(0, 20), (16, 24)]);
        assert!(codes.iter().all(|c| c.relocs.is_empty() && c.layout.len == 4));
        assert_eq!(&codes[1].text[4..12], &long);
        assert_eq!(&codes[1].text[12..], RET.to_le_bytes());
    }
}
