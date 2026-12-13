use alloc::vec::Vec;

use crate::abi_names::tables::{PrimTableEntry, TableHeader};
use crate::mach::PhysMachFunction;
use crate::{CompileError, Target};

use super::{aarch64, enc_err, read_u32, serialize_prim, FuncCode};

const NARROW_COUNT: usize = u16::MAX as usize + 1;

/// Position relative to a function body. The cache stores its local descriptor number.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PrimFixup {
    pub pos: u32,
    pub local: u32,
}

#[derive(Debug)]
pub(super) struct PrimTable {
    entries: Vec<PrimTableEntry>,
    payload: Vec<u8>,
    starts: Vec<usize>,
    ids: Vec<u32>,
}

impl Clone for PrimTable {
    fn clone(&self) -> Self {
        let mut entries = Vec::with_capacity(self.entries.len());
        for e in &self.entries {
            entries.push(PrimTableEntry {
                opcode: e.opcode,
                payload_offset: e.payload_offset,
                payload_len: e.payload_len,
                reserved: e.reserved,
            });
        }
        PrimTable {
            entries,
            payload: self.payload.clone(),
            starts: self.starts.clone(),
            ids: self.ids.clone(),
        }
    }
}

impl PrimTable {
    pub(super) fn build(functions: &[PhysMachFunction]) -> Result<Self, CompileError> {
        let mut starts = Vec::with_capacity(functions.len() + 1);
        let mut rows = Vec::new();
        let mut blob = Vec::new();
        for function in functions {
            starts.push(rows.len());
            for prim in &function.prims {
                let offset = blob.len() as u32;
                let opcode = serialize_prim(prim, &mut blob);
                let end = u32::try_from(blob.len()).map_err(|_| enc_err("primitive payload too large"))?;
                rows.push(PrimTableEntry {
                    opcode,
                    payload_offset: offset,
                    payload_len: end - offset,
                    reserved: 0,
                });
            }
        }
        starts.push(rows.len());
        intern_rows(starts, rows, &blob)
    }

    /// Global descriptor ID of function `fi`'s local descriptor `local` (the row `patch`
    /// writes at its fixups), if the function and the local are in range.
    pub(super) fn local_id(&self, fi: usize, local: u32) -> Option<u32> {
        if fi + 1 >= self.starts.len() {
            return None;
        }
        let k = self.starts[fi] + local as usize;
        if k >= self.starts[fi + 1] || k >= self.ids.len() {
            return None;
        }
        Some(self.ids[k])
    }

    pub(super) fn needs_wide_ids(&self) -> bool {
        self.entries.len() > NARROW_COUNT
    }

    /// Global descriptor ID for a payload-free primitive opcode (`payload_len == 0`), if present.
    pub(super) fn payload_free_id(&self, opcode: u32) -> Option<u32> {
        let mut i = 0;
        while i < self.entries.len() {
            let entry = &self.entries[i];
            if entry.opcode == opcode && entry.payload_len == 0 {
                return Some(i as u32);
            }
            i += 1;
        }
        None
    }

    pub(super) fn write_to(self, out: &mut Vec<u8>) {
        TableHeader { count: self.entries.len() as u32, extra: 0 }.write_to(out);
        for entry in self.entries {
            entry.write_to(out);
        }
        out.extend_from_slice(&self.payload);
    }

    pub(super) fn patch(&self, target: Target, codes: &mut [FuncCode]) -> Result<(), CompileError> {
        if self.starts.len() != codes.len() + 1 {
            return Err(enc_err("primitive descriptor plan does not match the program"));
        }
        let wide = self.needs_wide_ids();
        for (index, code) in codes.iter_mut().enumerate() {
            let ids = &self.ids[self.starts[index]..self.starts[index + 1]];
            for fixup in &code.prim_fixups {
                let Some(&id) = ids.get(fixup.local as usize) else {
                    return Err(enc_err("invalid local primitive descriptor"));
                };
                patch_id(&mut code.text, fixup.pos, target, wide, id)?;
            }
        }
        Ok(())
    }
}

fn payload<'a>(blob: &'a [u8], row: &PrimTableEntry) -> &'a [u8] {
    let start = row.payload_offset as usize;
    &blob[start..start + row.payload_len as usize]
}

/// Group equal payloads, then equal opcodes. The first original ordinal is the
/// representative of each descriptor, so IDs follow function and local order.
fn intern_rows(
    starts: Vec<usize>,
    mut rows: Vec<PrimTableEntry>,
    blob: &[u8],
) -> Result<PrimTable, CompileError> {
    u32::try_from(rows.len()).map_err(|_| enc_err("too many primitive descriptors"))?;
    let mut order: Vec<usize> = (0..rows.len()).collect();
    order.sort_unstable_by(|&a, &b| {
        rows[a].payload_len.cmp(&rows[b].payload_len)
            .then_with(|| payload(blob, &rows[a]).cmp(payload(blob, &rows[b])))
            .then_with(|| rows[a].opcode.cmp(&rows[b].opcode))
            .then(a.cmp(&b))
    });
    let mut representatives = alloc::vec![0; rows.len()];
    let mut shared = Vec::new();
    let mut previous: &[u8] = &[];
    let mut previous_opcode = None;
    let mut shared_offset = 0;
    let mut representative = 0;
    for i in order {
        let bytes = payload(blob, &rows[i]);
        if previous != bytes {
            shared_offset = shared.len() as u32;
            shared.extend_from_slice(bytes);
            previous = bytes;
            previous_opcode = None;
        }
        let opcode = rows[i].opcode;
        if previous_opcode != Some(opcode) {
            representative = i;
            previous_opcode = Some(opcode);
        }
        representatives[i] = representative;
        rows[i].payload_offset = shared_offset;
    }

    let mut entries = Vec::new();
    let mut ids = alloc::vec![0; rows.len()];
    for (i, (row, representative)) in rows.into_iter().zip(representatives).enumerate() {
        if representative == i {
            ids[i] = entries.len() as u32;
            entries.push(row);
        } else {
            ids[i] = ids[representative];
        }
    }
    Ok(PrimTable { entries, payload: shared, starts, ids })
}

fn patch_id(text: &mut [u8], pos: u32, target: Target, wide: bool, id: u32) -> Result<(), CompileError> {
    let width = if target != Target::LinuxX86_64 && wide { 8 } else { 4 };
    let Some(bytes) = text.get_mut(pos as usize..).and_then(|tail| tail.get_mut(..width)) else {
        return Err(enc_err("primitive descriptor fixup is out of range"));
    };
    if target == Target::LinuxX86_64 {
        if bytes != [0; 4] {
            return Err(enc_err("invalid x86-64 primitive descriptor fixup"));
        }
        bytes.copy_from_slice(&id.to_le_bytes());
        return Ok(());
    }
    let first = read_u32(bytes, 0);
    let reg = (first & 31) as u8;
    if first != aarch64::movz(reg, 0, 0) ||
        (wide && read_u32(bytes, 4) != aarch64::movk(reg, 0, 1))
    {
        return Err(enc_err("invalid AArch64 primitive descriptor fixup"));
    }
    if !wide && id > u32::from(u16::MAX) {
        return Err(enc_err("primitive descriptor does not fit its AArch64 fixup"));
    }
    bytes[..4].copy_from_slice(&aarch64::movz(reg, id & 0xffff, 0).to_le_bytes());
    if wide {
        bytes[4..].copy_from_slice(&aarch64::movk(reg, id >> 16, 1).to_le_bytes());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::encode::{assemble_program, encode_context, encode_function_code};
    use crate::mach::{MachOp, PhysMachProgram, RegAllocSource};
    use crate::ssa::{FuncId, PrimOp};
    use crate::witness::FuncRegAllocWitness;
    use alloc::{string::String, vec};

    fn function(id: u32, prims: Vec<PrimOp>, locals: &[u32]) -> PhysMachFunction {
        let mut ops: Vec<_> = locals.iter().map(|&local| MachOp::PrimDesc { dst: 7, local }).collect();
        ops.push(MachOp::Ret);
        PhysMachFunction {
            id: FuncId(id),
            mod_atom: 0,
            fun_atom: 1 + id,
            arity: 0,
            nparams: 0,
            nrets: 0,
            frame_size: 0,
            saved_csr_mask: 0,
            num_labels: 0,
            ops,
            jump_tables: Vec::new(),
            safepoints: Vec::new(),
            regalloc: FuncRegAllocWitness { func: FuncId(id), frame_size: 0, assignments: Vec::new() },
            regalloc_source: RegAllocSource::Baseline,
            prims,
        }
    }

    #[test]
    fn primitive_ids_preserve_first_occurrence_and_share_equal_payloads() {
        let functions = [
            function(0, vec![PrimOp::TestArity(9), PrimOp::MapGetElements], &[0, 1]),
            function(1, vec![
                PrimOp::MapGetElements,
                PrimOp::TupleSetElement { idx: 9 },
                PrimOp::TestArity(9),
                PrimOp::MapPutAssoc,
            ], &[0, 1, 2, 3]),
        ];
        let table = PrimTable::build(&functions).expect("interned descriptors");
        assert_eq!(table.starts, [0, 2, 6]);
        assert_eq!(table.ids, [0, 1, 1, 2, 0, 3]);
        assert_eq!(table.entries.iter().map(|entry| entry.opcode).collect::<Vec<_>>(), [3, 11, 9, 12]);
        assert_eq!(table.entries[0].payload_offset, table.entries[2].payload_offset);
        assert_eq!(table.payload, 9u32.to_le_bytes());
        let mut encoded = Vec::new();
        table.write_to(&mut encoded);
        assert_eq!(read_u32(&encoded, 0), 4);
        assert_eq!(encoded.len(), 8 + 4 * 16 + 4);
    }

    #[test]
    fn aarch64_primitive_id_templates_cover_the_width_boundary() {
        for target in [Target::LinuxAArch64, Target::MacOSAArch64] {
            for count in [65_536, 65_537] {
                let prog = PhysMachProgram {
                    atom_table: vec![String::from("prim_test"), String::from("entry")],
                    functions: vec![function(0, (0..count).map(PrimOp::TestArity).collect(), &[count - 1])],
                    exports: Vec::new(),
                    literals: Vec::new(),
                    on_load: Vec::new(),
                    records: Vec::new(),
                };
                let ctx = encode_context(&prog).expect("test encoding context");
                let wide = count == 65_537;
                assert_eq!(ctx.wide_prim_ids(target), wide);
                let raw = encode_function_code(&prog, &ctx, 0, target).expect("test function");
                assert_eq!(raw.prim_fixups, [PrimFixup { pos: 0, local: count - 1 }]);
                assert_eq!(read_u32(&raw.text, 0), 0xd280_0007);
                assert_eq!(read_u32(&raw.text, 4), if wide { 0xf2a0_0007 } else { aarch64::RET });
                let linked = assemble_program(&prog, ctx, target, vec![raw]).expect("patched function");
                let start = linked.funcs[0].text_offset as usize;
                assert_eq!(read_u32(&linked.text, start), if wide { 0xd280_0007 } else { 0xd29f_ffe7 });
                if wide {
                    assert_eq!(read_u32(&linked.text, start + 4), 0xf2a0_0027);
                    assert_eq!(read_u32(&linked.text, start + 8), aarch64::RET);
                } else {
                    assert_eq!(read_u32(&linked.text, start + 4), aarch64::RET);
                }
            }
        }
    }
}
