//! Range extension for direct AArch64 branches between compiled functions.
//!
//! Islands occupy function boundaries so intra-function branches and PC-relative
//! instructions move with their function. Their sizes preserve 16-byte alignment.

use super::{addsub_reg, adr, br, A64Emitter, BRK0, IP0, S0};
use crate::encode::native::switch_stubs::ldrsw_uimm;
use crate::encode::{enc_err, FuncFixup, FuncLayout};
use crate::CompileError;
use alloc::vec::Vec;

pub(super) const ISLAND_SPAN: u64 = 96 * 1024 * 1024;
pub(super) const BRANCH_REACH: u64 = (1 << 25) * 4;
pub(super) const VENEER_SIZE: u32 = 20;

struct Island {
    cut: u32,
    /// Bytes inserted at earlier cuts.
    before: u32,
    targets: Vec<u32>,
}

impl Island {
    fn size(&self) -> u64 {
        (self.targets.len() as u64 * u64::from(VENEER_SIZE)).next_multiple_of(16)
    }
}

pub(super) struct BranchIslands {
    islands: Vec<Island>,
    added: u32,
}

impl BranchIslands {
    pub(super) fn is_empty(&self) -> bool {
        self.islands.is_empty()
    }

    /// First cut strictly after an instruction or symbol.
    fn following(&self, pos: u32) -> usize {
        let mut lo = 0;
        let mut hi = self.islands.len();
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if self.islands[mid].cut <= pos {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        lo
    }

    pub(super) fn shifted(&self, pos: u32) -> u32 {
        let before = match self.islands.get(self.following(pos)) {
            Some(island) => island.before,
            None => self.added,
        };
        pos + before
    }

    fn update_offsets(&mut self, text_len: u32) -> Result<(), CompileError> {
        let mut added = 0;
        let mut i = 0;
        while i < self.islands.len() && added + u64::from(text_len) <= u64::from(u32::MAX) {
            let island = &mut self.islands[i];
            island.before = added as u32;
            added += island.size();
            i += 1;
        }
        if added + u64::from(text_len) > u64::from(u32::MAX) {
            return Err(enc_err(
                "aarch64: branch islands exceed the code offset range",
            ));
        }
        self.added = added as u32;
        Ok(())
    }
}

fn branch_delta(pos: u32, target: u32) -> Option<u32> {
    let bytes = i64::from(target) - i64::from(pos);
    let reach = BRANCH_REACH as i64;
    if (-reach..reach).contains(&bytes) {
        Some(((bytes / 4) as u32) & 0x03FF_FFFF)
    } else {
        None
    }
}

fn set_branch(e: &mut A64Emitter, pos: u32, delta: u32) {
    e.patch(pos, (e.read(pos) & 0xFC00_0000) | delta);
}

fn cuts(boundaries: &[u32], fixups: &[FuncFixup]) -> BranchIslands {
    let mut islands = Vec::new();
    let mut start = 0;
    let mut first = 0;
    let mut next = 0;
    let mut i = 1;
    while i < boundaries.len() {
        let end = boundaries[i];
        let frag = next;
        while next < fixups.len() && fixups[next].pos < end {
            next += 1;
        }
        let budget = u64::from(end - start) + u64::from(VENEER_SIZE) * (next - first) as u64;
        let at = boundaries[i - 1];
        if budget > ISLAND_SPAN && at > start {
            islands.push(Island {
                cut: at,
                before: 0,
                targets: Vec::new(),
            });
            start = at;
            first = frag;
        }
        i += 1;
    }
    islands.push(Island {
        cut: boundaries[boundaries.len() - 1],
        before: 0,
        targets: Vec::new(),
    });
    BranchIslands { islands, added: 0 }
}

/// Use direct branches wherever they still reach after insertion. Adding an island
/// can push another branch out of range, so keep planning until no target is added.
fn plan(
    boundaries: &[u32],
    fixups: &[FuncFixup],
    layouts: &[FuncLayout],
) -> Result<BranchIslands, CompileError> {
    let text_len = boundaries[boundaries.len() - 1];
    let mut p = cuts(boundaries, fixups);
    let mut changed = true;
    while changed {
        changed = false;
        let mut pending = alloc::vec![Vec::new(); p.islands.len()];
        let mut i = 0;
        while i < fixups.len() {
            let fx = fixups[i];
            let group = p.following(fx.pos);
            let target = p.shifted(layouts[fx.func as usize].start);
            if branch_delta(p.shifted(fx.pos), target).is_none()
                && p.islands[group].targets.binary_search(&fx.func).is_err()
            {
                pending[group].push(fx.func);
            }
            i += 1;
        }
        i = 0;
        while i < p.islands.len() {
            if !pending[i].is_empty() {
                let island = &mut p.islands[i];
                island.targets.append(&mut pending[i]);
                island.targets.sort_unstable();
                island.targets.dedup();
                changed = true;
            }
            i += 1;
        }
        p.update_offsets(text_len)?;
    }
    Ok(p)
}

fn emit_veneer(e: &mut A64Emitter, delta: i32) {
    // IP0/S0 are outside A64_ALLOC and A64_ARGS. The x-entry has already
    // copied any extra arguments to ProcessCtx before its final jump.
    e.w(adr(IP0, 0));
    // ldrsw x17, [x16, #16]: load the signed literal after the four instructions.
    e.w(ldrsw_uimm(S0, IP0, 16));
    e.w(addsub_reg(false, false, IP0, IP0, S0, 0, 0));
    e.w(br(IP0));
    e.w(delta as u32);
}

fn insert(
    e: &mut A64Emitter,
    p: &BranchIslands,
    layouts: &[FuncLayout],
) -> Result<(), CompileError> {
    let original = core::mem::take(&mut e.buf);
    e.buf = Vec::with_capacity(original.len() + p.added as usize);
    let mut from = 0;
    let mut long = false;
    let mut i = 0;
    while i < p.islands.len() {
        let island = &p.islands[i];
        let cut = island.cut as usize;
        e.buf.extend_from_slice(&original[from..cut]);
        let at = e.pos();
        let mut j = 0;
        while j < island.targets.len() {
            let target = p.shifted(layouts[island.targets[j] as usize].start);
            let delta = i64::from(target) - i64::from(e.pos());
            if let Ok(delta) = i32::try_from(delta) {
                emit_veneer(e, delta);
            } else {
                long = true;
            }
            j += 1;
        }
        while e.pos() - at < island.size() as u32 {
            e.w(BRK0);
        }
        from = cut;
        i += 1;
    }
    if long {
        return Err(enc_err(
            "aarch64: branch island target exceeds the signed 32-bit range",
        ));
    }
    Ok(())
}

pub(super) fn resolve(
    e: &mut A64Emitter,
    fixups: &[FuncFixup],
    layouts: &[FuncLayout],
    wrappers: &[(usize, u32, u32)],
    xentries: &[(usize, u32, u32)],
    xret: u32,
) -> Result<BranchIslands, CompileError> {
    let mut long = false;
    let mut unknown = false;
    for fx in fixups {
        if let Some(layout) = layouts.get(fx.func as usize) {
            if let Some(delta) = branch_delta(fx.pos, layout.start) {
                set_branch(e, fx.pos, delta);
            } else {
                long = true;
            }
        } else {
            unknown = true;
        }
    }
    if unknown {
        return Err(enc_err("aarch64: call to unknown function"));
    }
    if !long {
        return Ok(BranchIslands {
            islands: Vec::new(),
            added: 0,
        });
    }

    let mut boundaries = Vec::with_capacity(layouts.len() + wrappers.len() + xentries.len() + 2);
    for layout in layouts {
        boundaries.push(layout.start);
    }
    for (_, start, _) in wrappers {
        boundaries.push(*start);
    }
    for (_, start, _) in xentries {
        boundaries.push(*start);
    }
    boundaries.push(xret);
    boundaries.push(e.pos());
    boundaries.sort_unstable();
    boundaries.dedup();
    let p = plan(&boundaries, fixups, layouts)?;
    insert(e, &p, layouts)?;

    long = false;
    for fx in fixups {
        let pos = p.shifted(fx.pos);
        let target = p.shifted(layouts[fx.func as usize].start);
        let mut delta = branch_delta(pos, target);
        if delta.is_none() {
            let island = &p.islands[p.following(fx.pos)];
            if let Ok(k) = island.targets.binary_search(&fx.func) {
                let veneer = island.cut + island.before + k as u32 * VENEER_SIZE;
                delta = branch_delta(pos, veneer);
            }
        }
        if let Some(delta) = delta {
            set_branch(e, pos, delta);
        } else {
            long = true;
        }
    }
    if long {
        return Err(enc_err(
            "aarch64: no branch island within direct branch range",
        ));
    }
    Ok(p)
}
