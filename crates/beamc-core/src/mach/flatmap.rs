//! Inline exact lookups and presence tests of static immediate keys in a flat map.

use super::hot_path::{boxed_word_offset, call_scratch, prim_nargs};
use super::*;
use crate::abi::{
    IMMED2_SHIFT, SMALL_SHIFT, TAG_ATOM, TAG_IMMED2_MASK, TAG_PRIMARY_IMMED, TAG_PRIMARY_MASK,
    TAG_SMALL, TAG_SMALL_MASK,
};
use crate::abi_names::term_layout::{MAP_KIND_FLAT, MAP_KIND_MASK, MAP_KIND_SHIFT, MAP_META};
use core::cmp::Ordering;

// Bound the inline code at each site. Wider matches use the ordinary primitive.
const MAX_KEYS: usize = 8;

pub(super) fn immediate_keys(consts: &[Option<u64>], args: &[ValId], n: usize) -> bool {
    n > 0
        && n <= MAX_KEYS
        && args.len() == n + 1
        && args[1..].iter().all(|v| {
            consts[v.0 as usize].is_some_and(|key| key & TAG_PRIMARY_MASK == TAG_PRIMARY_IMMED)
        })
}

/// Prefer the map's term order for common immediate keys. Literal maps and
/// representation changes do not have to agree on this order: if an entire
/// match cannot be proved by exact equality, the ordinary lookup retries all
/// keys in the original order and reports the original failure.
fn compare(s: &Sel, a: u64, b: u64) -> Ordering {
    let a_small = a & TAG_SMALL_MASK == TAG_SMALL;
    let b_small = b & TAG_SMALL_MASK == TAG_SMALL;
    match (a_small, b_small) {
        (true, true) => (a as i64).cmp(&(b as i64)),
        (true, false) => Ordering::Less,
        (false, true) => Ordering::Greater,
        (false, false) => {
            let atom_name = |bits: u64| {
                if bits & TAG_IMMED2_MASK == TAG_ATOM {
                    s.prog
                        .atom_table
                        .get((bits >> IMMED2_SHIFT) as usize)
                        .map(String::as_str)
                } else {
                    None
                }
            };
            atom_name(a).cmp(&atom_name(b)).then(a.cmp(&b))
        }
    }
}

pub(super) fn select(
    s: &mut Sel,
    op: &PrimOp,
    dsts: &[ValId],
    args: &[ValId],
    fail: Option<BlockId>,
) -> Result<bool, CompileError> {
    let presence = *op == PrimOp::HasMapFields;
    let n = if presence {
        require(dsts.len() == 1 && vtype(s, dsts[0]) == ValType::Bool, "map presence result must be Bool")?;
        args.len().saturating_sub(1)
    } else {
        dsts.len()
    };
    if !immediate_keys(&s.plan.consts, args, n) {
        return Ok(false);
    }
    let mut keys = [(0, 0); MAX_KEYS];
    let mut i = 0;
    let mut wide = false;
    while i < n {
        let key = s.plan.consts[args[i + 1].0 as usize]
            .ok_or_else(|| err("static map key missing constant"))?;
        wide |= imm32(Some(key)).is_none();
        keys[i] = (key, i);
        let mut at = i;
        while at > 0 && compare(s, key, keys[at - 1].0) == Ordering::Less {
            keys.swap(at - 1, at);
            at -= 1;
        }
        i += 1;
    }

    let nargs = prim_nargs(s, op, args.len(), fail);
    let slow = new_label(s);
    let done = new_label(s);
    let index = s.ri.s0;
    let key_base = s.ri.s1;
    let map = get(s, args[0], key_base)?;
    // The allocator spills every value live across the generic call. Key
    // inputs can be rematerialized, so only the original map must survive.
    let key_bytes = call_scratch(s, &args[..1], &[])?;
    let entry = call_scratch(s, &args[..1], &[key_bytes])?;
    let wide_key = if wide {
        call_scratch(s, &args[..1], &[key_bytes, entry])?
    } else {
        entry
    };
    boxed_subtag_check(s, map, index, HDR_MAP, slow);
    emit(
        s,
        MachOp::Load {
            dst: key_bytes,
            base: map,
            off: boxed_word_offset(MAP_META),
        },
    );
    tag_check(
        s,
        key_bytes,
        index,
        (MAP_KIND_MASK << SMALL_SHIFT) as i32,
        (MAP_KIND_FLAT << SMALL_SHIFT) as i32,
        slow,
    );
    // Key count times eight is both the end of the scan and the distance
    // from a key to its value. The index is monotone across the entire match.
    emit(
        s,
        MachOp::Shift {
            op: ShiftOp::Shr,
            dst: key_bytes,
            amt: MAP_KIND_SHIFT + SMALL_SHIFT as u8,
        },
    );
    emit(
        s,
        MachOp::Shift {
            op: ShiftOp::Shl,
            dst: key_bytes,
            amt: 3,
        },
    );
    emit(
        s,
        MachOp::Lea {
            dst: key_base,
            base: map,
            off: boxed_word_offset(MAP_META + 1),
        },
    );
    emit(
        s,
        MachOp::CmpRI {
            a: key_bytes,
            imm: 0,
        },
    );
    emit(
        s,
        MachOp::Jcc {
            cond: Cond::Eq,
            label: slow,
        },
    );
    emit(s, MachOp::MovRI { dst: index, imm: 0 });

    let ctx = s.ri.ctx;
    for &(key, output) in &keys[..n] {
        let search = new_label(s);
        let hit = new_label(s);
        let immediate = imm32(Some(key));
        if immediate.is_none() {
            emit_const_bits(s, wide_key, key);
        }
        emit(s, MachOp::Label(search));
        emit(
            s,
            MachOp::LoadIdx {
                dst: entry,
                base: key_base,
                index,
                size: 8,
            },
        );
        match immediate {
            Some(imm) => emit(s, MachOp::CmpRI { a: entry, imm }),
            None => emit(
                s,
                MachOp::CmpRR {
                    a: entry,
                    b: wide_key,
                },
            ),
        }
        emit(
            s,
            MachOp::Jcc {
                cond: Cond::Eq,
                label: hit,
            },
        );
        emit(
            s,
            MachOp::AluRI {
                op: AluOp::Add,
                dst: index,
                imm: 8,
            },
        );
        emit(
            s,
            MachOp::CmpRR {
                a: index,
                b: key_bytes,
            },
        );
        emit(
            s,
            MachOp::Jcc {
                cond: Cond::Ult,
                label: search,
            },
        );
        emit(s, MachOp::Jmp { label: slow });
        emit(s, MachOp::Label(hit));
        if presence {
            continue;
        }
        let value_index = if n == 1 {
            index
        } else {
            emit(
                s,
                MachOp::MovRR {
                    dst: entry,
                    src: index,
                },
            );
            entry
        };
        emit(
            s,
            MachOp::AluRR {
                op: AluOp::Add,
                dst: value_index,
                src: key_bytes,
            },
        );
        emit(
            s,
            MachOp::LoadIdx {
                dst: entry,
                base: key_base,
                index: value_index,
                size: 8,
            },
        );
        if n == 1 {
            put(s, dsts[0], entry)?;
        } else {
            // Do not overwrite a failure-edge location until all keys are present.
            emit(
                s,
                MachOp::Store {
                    src: entry,
                    base: ctx,
                    off: CTX_OFF_X_REGS + 8 * output as i32,
                },
            );
        }
    }
    if presence {
        emit(s, MachOp::MovRI { dst: index, imm: 1 });
        finish_bool(s, dsts[0], index)?;
    } else if n > 1 {
        for (i, &dst) in dsts.iter().enumerate() {
            let result = dst_reg(s, dst, index)?;
            emit(
                s,
                MachOp::Load {
                    dst: result,
                    base: ctx,
                    off: CTX_OFF_X_REGS + 8 * i as i32,
                },
            );
            put(s, dst, result)?;
        }
    }

    emit(s, MachOp::Label(done));
    let was_cold = s.in_cold;
    s.in_cold = true;
    emit(s, MachOp::Label(slow));
    store_xargs(s, &args[..1])?;
    for (i, &key) in args[1..].iter().enumerate() {
        let bits =
            s.plan.consts[key.0 as usize].ok_or_else(|| err("static map key missing constant"))?;
        emit_const_bits(s, index, bits);
        emit(
            s,
            MachOp::Store {
                src: index,
                base: ctx,
                off: CTX_OFF_X_REGS + 8 * (i + 1) as i32,
            },
        );
    }
    sel_prim_staged(s, dsts, op, nargs, fail)?;
    emit(s, MachOp::Jmp { label: done });
    s.in_cold = was_cold;
    Ok(true)
}
