//! Borrowed views of the compiler's compact line tables.

use beamc_core::abi_names::tables::{
    PclnFunction, PclnIndexHeader, PclnLine, PclnPageHeader, PclnParent, TableHeader, COMPACT_PCLN,
    PAGED_PCLN, PCLN_LINE_BITS, PCLN_LINE_MASK, PCLN_PAGE_SHIFT, PCLN_PC_MASK,
};
use core::slice;

use crate::gc::PclnTable;

pub(crate) enum CompactLines {
    Legacy(&'static [PclnLine]),
    Paged {
        starts: &'static [u32],
        rows: &'static [u32],
    },
}

impl CompactLines {
    /// Return the number of rows whose PC is at most `offset`.
    pub(crate) fn partition_at(&self, offset: u32) -> usize {
        match self {
            Self::Legacy(rows) => rows.partition_point(|row| row.pc_offset <= offset),
            Self::Paged { starts, rows } => {
                let page = (offset >> PCLN_PAGE_SHIFT) as usize;
                let Some(&[first, end]) = starts.get(page..page + 2) else {
                    return rows.len();
                };
                let first = first as usize;
                // Set every line bit so all rows at the same PC are included,
                // even when their source lines are in descending order.
                let key = ((offset & PCLN_PC_MASK) << PCLN_LINE_BITS) | PCLN_LINE_MASK;
                first + rows[first..end as usize].partition_point(|word| *word <= key)
            }
        }
    }

    pub(crate) fn line(&self, index: usize) -> Option<u32> {
        match self {
            Self::Legacy(rows) => rows.get(index).map(|row| row.line),
            Self::Paged { rows, .. } => rows.get(index).map(|word| *word & PCLN_LINE_MASK),
        }
    }
}

/// `header` must point to a complete aligned compiler-emitted compact line
/// table that lives for the process lifetime. `paged` comes from the validated
/// program descriptor version.
pub(crate) unsafe fn read_compact(
    header: *const TableHeader,
    paged: bool,
) -> Result<(PclnTable, &'static [u32]), &'static str> {
    let index = header.add(1).cast::<PclnIndexHeader>();
    let count = (*header).count as usize;
    let extra = (*header).extra;
    let (lines, functions_ptr, count_mask) = if paged {
        let page_header = index.add(1).cast::<PclnPageHeader>();
        let pages = (*page_header).page_count;
        if pages == 0 || pages > (u32::MAX >> PCLN_PAGE_SHIFT) + 1 {
            return Err("bad paged line table page count");
        }
        let starts = slice::from_raw_parts(page_header.add(1).cast::<u32>(), pages as usize + 1);
        if starts.first() != Some(&0) || starts.last() != Some(&(*header).count) {
            return Err("bad paged line table directory bounds");
        }
        let rows = slice::from_raw_parts(starts.as_ptr().add(starts.len()), count);
        (
            CompactLines::Paged { starts, rows },
            rows.as_ptr().add(count).cast::<PclnFunction>(),
            !(COMPACT_PCLN | PAGED_PCLN),
        )
    } else {
        let rows = slice::from_raw_parts(index.add(1).cast::<PclnLine>(), count);
        (
            CompactLines::Legacy(rows),
            rows.as_ptr().add(count).cast::<PclnFunction>(),
            !COMPACT_PCLN,
        )
    };
    let functions = slice::from_raw_parts(functions_ptr, (*index).function_count as usize);
    let parents = slice::from_raw_parts(
        functions.as_ptr().add(functions.len()).cast::<PclnParent>(),
        (*index).parent_count as usize,
    );
    let modules = slice::from_raw_parts(
        parents.as_ptr().add(parents.len()).cast::<u32>(),
        (extra & count_mask) as usize,
    );
    Ok((PclnTable::Compact { lines, functions, parents }, modules))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn paged_predecessors_match_legacy_through_page_boundaries() {
        const PAGE: u32 = 1 << PCLN_PAGE_SHIFT;
        let legacy = CompactLines::Legacy(&[
            PclnLine { pc_offset: 8, line: 9 },
            PclnLine { pc_offset: 8, line: 3 },
            PclnLine { pc_offset: PAGE - 1, line: 7 },
            PclnLine { pc_offset: PAGE, line: 0 },
            PclnLine { pc_offset: 3 * PAGE + 12, line: PCLN_LINE_MASK },
        ]);
        let paged = CompactLines::Paged {
            starts: &[0, 3, 4, 4, 5],
            rows: &[
                (8 << PCLN_LINE_BITS) | 9,
                (8 << PCLN_LINE_BITS) | 3,
                ((PAGE - 1) << PCLN_LINE_BITS) | 7,
                0,
                (12 << PCLN_LINE_BITS) | PCLN_LINE_MASK,
            ],
        };
        for offset in (0..=4 * PAGE).chain([u32::MAX]) {
            let partition = paged.partition_at(offset);
            assert_eq!(partition, legacy.partition_at(offset), "PC {offset}");
            if let Some(index) = partition.checked_sub(1) {
                assert_eq!(paged.line(index), legacy.line(index), "row {index}");
            }
        }
        assert_eq!(paged.partition_at(8), 2);
        assert_eq!(paged.line(5), None);
    }
}
