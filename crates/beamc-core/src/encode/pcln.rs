//! Emit sorted line rows and their function, inline parent, and module tables.

use alloc::vec::Vec;
use core::mem::{offset_of, size_of};

use crate::abi::PclnEntry;
use crate::abi_names::tables::{
    PclnFunction, PclnIndexHeader, PclnLine, PclnPageHeader, PclnParent, TableHeader, COMPACT_PCLN,
    PAGED_PCLN, PCLN_LINE_BITS, PCLN_LINE_MASK, PCLN_PAGE_SHIFT, PCLN_PC_MASK,
};
use crate::CompileError;

use super::{enc_err, patch_u32, put_u32};

pub(super) fn write(rows: &[PclnEntry], modules: &[u32], out: &mut Vec<u8>) -> Result<(), CompileError> {
    if rows.windows(2).any(|w| w[0].pc_offset > w[1].pc_offset) {
        return Err(enc_err("line table PCs out of order"));
    }
    if rows.len() > u32::MAX as usize || modules.len() >= PAGED_PCLN as usize {
        return Err(enc_err("line table exceeds its index range"));
    }

    // Inline parents reference row indices, so those tables retain all rows.
    let preserve_rows = rows.iter().any(|row| row.inline_parent >= 0);
    let mut previous_line = None;
    let retained = rows.iter().filter(move |row| {
        let key = (row.mod_atom, row.fun_atom, row.arity, row.line);
        let keep = preserve_rows || previous_line != Some(key);
        previous_line = Some(key);
        keep
    });

    let mut row_count = 0;
    let mut page_count = 0;
    let mut line_fits = true;
    for row in retained.clone() {
        row_count += 1;
        page_count = (row.pc_offset >> PCLN_PAGE_SHIFT) + 1;
        line_fits &= row.line <= PCLN_LINE_MASK;
    }
    let directory_words = page_count as usize + 1;
    let packed_size = size_of::<PclnPageHeader>() + (directory_words + row_count) * size_of::<u32>();
    let paged = line_fits && packed_size < row_count * size_of::<PclnLine>();
    let format = if paged { COMPACT_PCLN | PAGED_PCLN } else { COMPACT_PCLN };
    TableHeader {
        count: row_count as u32,
        extra: format | modules.len() as u32,
    }
    .write_to(out);
    let index = out.len();
    out.resize(index + size_of::<PclnIndexHeader>(), 0);

    let mut directory = 0;
    let mut next_page = 0;
    if paged {
        PclnPageHeader { page_count }.write_to(out);
        directory = out.len();
        out.resize(directory + directory_words * size_of::<u32>(), 0);
    }

    let mut functions = Vec::new();
    let mut parents = Vec::new();
    let mut previous_function = None;
    for (i, row) in retained.enumerate() {
        let index = i as u32;
        let function = (row.mod_atom, row.fun_atom, row.arity);
        if previous_function != Some(function) {
            functions.push(PclnFunction {
                first_row: index,
                mod_atom: row.mod_atom,
                fun_atom: row.fun_atom,
                arity: row.arity,
                reserved: 0,
            });
            previous_function = Some(function);
        }
        if row.inline_parent >= 0 {
            parents.push(PclnParent { row: index, parent: row.inline_parent });
        }
        if paged {
            let page = row.pc_offset >> PCLN_PAGE_SHIFT;
            while next_page <= page {
                patch_u32(out, directory + next_page as usize * size_of::<u32>(), index);
                next_page += 1;
            }
            put_u32(out, ((row.pc_offset & PCLN_PC_MASK) << PCLN_LINE_BITS) | row.line);
        } else {
            PclnLine { pc_offset: row.pc_offset, line: row.line }.write_to(out);
        }
    }
    if paged {
        patch_u32(out, directory + page_count as usize * size_of::<u32>(), row_count as u32);
    }
    patch_u32(out, index + offset_of!(PclnIndexHeader, function_count), functions.len() as u32);
    patch_u32(out, index + offset_of!(PclnIndexHeader, parent_count), parents.len() as u32);
    for function in functions {
        function.write_to(out);
    }
    for parent in parents {
        parent.write_to(out);
    }
    for &module in modules {
        put_u32(out, module);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::encode::read_u32;

    fn line(pc_offset: u32, line: u32, inline_parent: i32) -> PclnEntry {
        PclnEntry { pc_offset, mod_atom: 7, fun_atom: 9, arity: 1, line, inline_parent }
    }

    #[test]
    fn paged_writer_keeps_original_row_ids_and_empty_pages() {
        let last_pc = (3 << PCLN_PAGE_SHIFT) + 4;
        let mut rows: Vec<_> = (0..12).map(|pc| line(pc, pc, -1)).collect();
        rows.push(line(11, 3, 2));
        rows.push(line(last_pc, PCLN_LINE_MASK, 12));
        let mut out = Vec::new();
        write(&rows, &[7], &mut out).unwrap();

        assert_eq!(read_u32(&out, 0), 14);
        assert_eq!(read_u32(&out, 4), COMPACT_PCLN | PAGED_PCLN | 1);
        let index = size_of::<TableHeader>();
        assert_eq!(read_u32(&out, index), 1);
        assert_eq!(read_u32(&out, index + 4), 2);
        let page_header = index + size_of::<PclnIndexHeader>();
        assert_eq!(read_u32(&out, page_header), 4);
        let starts = page_header + size_of::<PclnPageHeader>();
        assert_eq!((0..5).map(|i| read_u32(&out, starts + i * 4)).collect::<Vec<_>>(), [0, 13, 13, 13, 14]);
        let packed_rows = starts + 5 * size_of::<u32>();
        assert_eq!(read_u32(&out, packed_rows + 12 * 4), (11 << PCLN_LINE_BITS) | 3);
        assert_eq!(read_u32(&out, packed_rows + 13 * 4), (4 << PCLN_LINE_BITS) | PCLN_LINE_MASK);
        let parents = packed_rows + 14 * 4 + size_of::<PclnFunction>();
        assert_eq!((0..5).map(|i| read_u32(&out, parents + i * 4)).collect::<Vec<_>>(), [12, 2, 13, 12, 7]);
    }

    #[test]
    fn wide_lines_and_sparse_rows_use_legacy_layout() {
        let mut dense: Vec<_> = (0..10).map(|pc| line(pc, pc + 1, -1)).collect();
        dense.push(line(11, PCLN_LINE_MASK + 1, -1));
        let sparse = [line(4, 11, -1), line(u32::MAX, 9, -1)];
        for rows in [dense.as_slice(), sparse.as_slice()] {
            let mut out = Vec::new();
            write(rows, &[7], &mut out).unwrap();
            assert_eq!(read_u32(&out, 4), COMPACT_PCLN | 1);
            let bytes = size_of::<TableHeader>() + size_of::<PclnIndexHeader>();
            let last = bytes + (rows.len() - 1) * size_of::<PclnLine>();
            assert_eq!(read_u32(&out, last), rows[rows.len() - 1].pc_offset);
            assert_eq!(read_u32(&out, last + 4), rows[rows.len() - 1].line);
        }
    }
}
