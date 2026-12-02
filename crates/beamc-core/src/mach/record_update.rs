//! Copy and update small tuples on the process heap.

use super::super::*;
use super::{boxed_word_offset, check_heap, emit_prim_slow};
use crate::abi::TAG_PRIMARY_MASK;

const MAX_INLINE_ARITY: u32 = 16;

pub(super) fn select(
    s: &mut Sel,
    dsts: &[ValId],
    op: &PrimOp,
    args: &[ValId],
    fail: Option<BlockId>,
) -> Result<bool, CompileError> {
    let PrimOp::UpdateRecord { size, idxs, .. } = op else {
        return Ok(false);
    };
    let size = *size;
    if size == 0
        || size > MAX_INLINE_ARITY
        || idxs.is_empty()
        || dsts.len() != 1
        || args.len() != idxs.len() + 1
        || idxs.iter().any(|&index| index >= size)
    {
        return Ok(false);
    }
    require(
        vtype(s, dsts[0]) == ValType::Term && all_type(s, args, ValType::Term),
        "UpdateRecord requires Term operands and result",
    )?;

    let slow = new_label(s);
    let done = new_label(s);
    let tmp = s.ri.s0;
    let source_tmp = s.ri.s1;
    let heap = s.ri.heap;
    let words = size as i32 + 1;
    check_heap(s, tmp, source_tmp, words, slow);
    let source = get(s, args[0], source_tmp)?;
    tag_check(
        s,
        source,
        tmp,
        TAG_PRIMARY_MASK as i32,
        TAG_PRIMARY_BOXED as i32,
        slow,
    );
    emit(
        s,
        MachOp::Load {
            dst: tmp,
            base: source,
            off: boxed_word_offset(0),
        },
    );
    emit(
        s,
        MachOp::CmpRI {
            a: tmp,
            imm: make_header(HDR_TUPLE, u64::from(size)) as i32,
        },
    );
    emit(
        s,
        MachOp::Jcc {
            cond: Cond::Ne,
            label: slow,
        },
    );
    emit(
        s,
        MachOp::Store {
            src: tmp,
            base: heap,
            off: 0,
        },
    );

    for index in 0..size {
        let word = index as usize + 1;
        let value = if let Some(update) = idxs.iter().rposition(|&updated| updated == index) {
            // The runtime applies repeated updates in source order.
            get(s, args[update + 1], tmp)?
        } else {
            emit(
                s,
                MachOp::Load {
                    dst: tmp,
                    base: source,
                    off: boxed_word_offset(word),
                },
            );
            tmp
        };
        emit(
            s,
            MachOp::Store {
                src: value,
                base: heap,
                off: word as i32 * 8,
            },
        );
    }

    emit(
        s,
        MachOp::Lea {
            dst: tmp,
            base: heap,
            off: TAG_PRIMARY_BOXED as i32,
        },
    );
    emit(
        s,
        MachOp::AluRI {
            op: AluOp::Add,
            dst: heap,
            imm: words * 8,
        },
    );
    put(s, dsts[0], tmp)?;
    emit_prim_slow(s, dsts, op, args, fail, slow, done)?;
    Ok(true)
}
