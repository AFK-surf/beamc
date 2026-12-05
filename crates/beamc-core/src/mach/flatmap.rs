//! Inline exact lookups and presence tests of static immediate keys in a flat map.

use super::hot_path::{boxed_word_offset, call_scratch, prim_nargs};
use super::*;
use crate::abi::{
    IMMED2_SHIFT, SMALL_SHIFT, TAG_ATOM, TAG_IMMED2_MASK, TAG_PID, TAG_PORT, TAG_PRIMARY_IMMED,
    TAG_PRIMARY_MASK, TAG_SMALL, TAG_SMALL_MASK,
};
use crate::abi_names::native_thunk::{FLATMAP_GET_MISS, FLATMAP_SLOW, NativeThunk};
use crate::abi_names::PRIM_BRANCH_ONLY;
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

/// Prefer the runtime map's term order. Packed literals can retain a different
/// order, so scanning a suffix alone cannot establish that a key is missing.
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
    select_inner(s, op, dsts, args, fail, None)
}

pub(super) fn select_branch(
    s: &mut Sel,
    args: &[ValId],
    fail: Option<BlockId>,
    yes: u32,
    no: u32,
    next: u32,
) -> Result<(), CompileError> {
    let op = PrimOp::HasMapFields;
    if select_inner(s, &op, &[], args, fail, Some((yes, no, next)))? {
        return Ok(());
    }
    store_xargs(s, args)?;
    let nargs = prim_nargs(s, &op, args.len(), fail);
    sel_prim_branch_staged(s, &op, nargs, yes, no)
}

fn select_inner(
    s: &mut Sel,
    op: &PrimOp,
    dsts: &[ValId],
    args: &[ValId],
    fail: Option<BlockId>,
    branch: Option<(u32, u32, u32)>,
) -> Result<bool, CompileError> {
    let presence = *op == PrimOp::HasMapFields;
    let n = if presence {
        if branch.is_none() {
            require(
                dsts.len() == 1 && vtype(s, dsts[0]) == ValType::Bool,
                "map presence result must be Bool",
            )?;
        }
        args.len().saturating_sub(1)
    } else {
        dsts.len()
    };
    if !immediate_keys(&s.plan.consts, args, n) {
        if n == 1 && args.len() == 2 {
            return select_dynamic_single(s, op, dsts, args, fail, branch);
        }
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
    let done = if branch.is_some() { 0 } else { new_label(s) };
    let missing = if let Some((_, no, _)) = branch {
        no
    } else if presence {
        new_label(s)
    } else if nargs & PRIM_BRANCH_ONLY != 0 {
        exc_target(s, fail)
    } else {
        slow
    };
    let mut retries = [slow; MAX_KEYS];
    let mut retry_scan = None;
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
            label: missing,
        },
    );
    emit(s, MachOp::MovRI { dst: index, imm: 0 });

    let ctx = s.ri.ctx;
    for (ordinal, &(key, output)) in keys[..n].iter().enumerate() {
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
        let tag = key & TAG_IMMED2_MASK;
        let exhausted = if missing == slow || tag == TAG_PID || tag == TAG_PORT {
            // Local pid and port keys can compare equal to boxed identifiers.
            slow
        } else if ordinal == 0 {
            missing
        } else {
            if retry_scan.is_none() {
                retry_scan = Some(new_label(s));
            }
            let retry = new_label(s);
            retries[ordinal] = retry;
            retry
        };
        emit(s, MachOp::Jmp { label: exhausted });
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
        let load_dst = if ordinal + 1 == n {
            let preferred = dst_reg(s, dsts[output], entry)?;
            if preferred != key_base && preferred != value_index {
                preferred
            } else {
                entry
            }
        } else {
            entry
        };
        emit(
            s,
            MachOp::LoadIdx {
                dst: load_dst,
                base: key_base,
                index: value_index,
                size: 8,
            },
        );
        if ordinal + 1 == n {
            // All previous keys are present; write the final value directly.
            put(s, dsts[output], load_dst)?;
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
    if let Some((yes, _, next)) = branch {
        if next != yes {
            emit(s, MachOp::Jmp { label: yes });
        }
    } else if presence {
        emit(s, MachOp::MovRI { dst: index, imm: 1 });
        finish_bool(s, dsts[0], index)?;
    } else if n > 1 {
        let last_output = keys[n - 1].1;
        for (i, &dst) in dsts.iter().enumerate() {
            if i == last_output {
                continue;
            }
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

    if branch.is_none() {
        emit(s, MachOp::Label(done));
    }
    let was_cold = s.in_cold;
    s.in_cold = true;
    if let Some(retry_scan) = retry_scan {
        for (&(key, _), &retry) in keys[1..n].iter().zip(&retries[1..n]) {
            if retry != slow {
                emit(s, MachOp::Label(retry));
                emit_const_bits(s, index, key);
                emit(s, MachOp::Jmp { label: retry_scan });
            }
        }
        // The forward cursor has reached the end. Check the whole array in
        // reverse so a key skipped due to literal order still uses the lookup.
        emit(s, MachOp::Label(retry_scan));
        emit(
            s,
            MachOp::AluRI {
                op: AluOp::Sub,
                dst: key_bytes,
                imm: 8,
            },
        );
        emit(
            s,
            MachOp::LoadIdx {
                dst: entry,
                base: key_base,
                index: key_bytes,
                size: 8,
            },
        );
        emit(s, MachOp::CmpRR { a: entry, b: index });
        emit(
            s,
            MachOp::Jcc {
                cond: Cond::Eq,
                label: slow,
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
                cond: Cond::Ne,
                label: retry_scan,
            },
        );
        emit(s, MachOp::Jmp { label: missing });
    }
    if presence && branch.is_none() {
        emit(s, MachOp::Label(missing));
        emit(s, MachOp::MovRI { dst: index, imm: 0 });
        finish_bool(s, dsts[0], index)?;
        emit(s, MachOp::Jmp { label: done });
    }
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
    match branch {
        Some((yes, no, _)) => sel_prim_branch_staged(s, op, nargs, yes, no)?,
        None => {
            sel_prim_staged(s, dsts, op, nargs, fail)?;
            emit(s, MachOp::Jmp { label: done });
        }
    }
    s.in_cold = was_cold;
    Ok(true)
}

/// Stage up to 3 operands directly into `args[1..]` for process-stack flat-map
/// thunks (`ctx` is already pinned in `r15`/`x28`, so `args[0]` needs no setup).
pub(super) fn prepare_thunk_args(s: &mut Sel, vals: &[ValId]) -> Result<(), CompileError> {
    let mut srcs = [MLoc::Reg(0); 3];
    let mut dsts = [MLoc::Reg(0); 3];
    let mut n = 0;
    for (i, &v) in vals.iter().enumerate() {
        if !(s.plan.skip_def[v.0 as usize] && s.plan.consts[v.0 as usize].is_some()) {
            srcs[n] = vloc(s, v)?;
            dsts[n] = MLoc::Reg(s.ri.args[1 + i]);
            n += 1;
        }
    }
    parallel_move(s, &srcs[..n], &dsts[..n]);
    for (i, &v) in vals.iter().enumerate() {
        if s.plan.skip_def[v.0 as usize] {
            if let Some(bits) = s.plan.consts[v.0 as usize] {
                emit(
                    s,
                    MachOp::MovRI {
                        dst: s.ri.args[1 + i],
                        imm: bits,
                    },
                );
            }
        }
    }
    Ok(())
}

fn select_dynamic_single(
    s: &mut Sel,
    op: &PrimOp,
    dsts: &[ValId],
    args: &[ValId],
    fail: Option<BlockId>,
    branch: Option<(u32, u32, u32)>,
) -> Result<bool, CompileError> {
    if let Some(bits) = s.plan.consts[args[1].0 as usize] {
        if bits & TAG_PRIMARY_MASK != TAG_PRIMARY_IMMED {
            return Ok(false);
        }
    }
    let presence = *op == PrimOp::HasMapFields;
    let nargs = prim_nargs(s, op, args.len(), fail);
    let slow = new_label(s);
    let done = if branch.is_some() { 0 } else { new_label(s) };
    let missing = if let Some((_, no, _)) = branch {
        no
    } else if presence {
        new_label(s)
    } else if nargs & PRIM_BRANCH_ONLY != 0 {
        exc_target(s, fail)
    } else {
        slow
    };

    prepare_thunk_args(s, &args[..2])?;
    emit(
        s,
        MachOp::CallFunc {
            func: NativeThunk::FlatMapGet1.func_id(),
            safepoint: NO_SAFEPOINT,
        },
    );
    let cret = s.ri.cret;
    emit(s, MachOp::CmpRI { a: cret, imm: FLATMAP_SLOW as i32 });
    emit(
        s,
        MachOp::Jcc {
            cond: Cond::Eq,
            label: slow,
        },
    );
    emit(
        s,
        MachOp::CmpRI {
            a: cret,
            imm: FLATMAP_GET_MISS as i32,
        },
    );
    emit(
        s,
        MachOp::Jcc {
            cond: Cond::Eq,
            label: missing,
        },
    );
    if let Some((yes, _, next)) = branch {
        if next != yes {
            emit(s, MachOp::Jmp { label: yes });
        }
    } else if presence {
        emit(s, MachOp::MovRI { dst: s.ri.s0, imm: 1 });
        finish_bool(s, dsts[0], s.ri.s0)?;
    } else {
        put(s, dsts[0], cret)?;
    }

    if branch.is_none() {
        emit(s, MachOp::Label(done));
    }
    let was_cold = s.in_cold;
    s.in_cold = true;
    if presence && branch.is_none() {
        emit(s, MachOp::Label(missing));
        emit(s, MachOp::MovRI { dst: s.ri.s0, imm: 0 });
        finish_bool(s, dsts[0], s.ri.s0)?;
        emit(s, MachOp::Jmp { label: done });
    }
    emit(s, MachOp::Label(slow));
    // `FlatMapGet1`'s slow path already staged `(map, key)` into `ctx.x_regs[0..2]`.
    match branch {
        Some((yes, no, _)) => sel_prim_branch_staged(s, op, nargs, yes, no)?,
        None => {
            sel_prim_staged(s, dsts, op, nargs, fail)?;
            emit(s, MachOp::Jmp { label: done });
        }
    }
    s.in_cold = was_cold;
    Ok(true)
}

/// Process-stack thunk fast path for single-key existing-entry flat-map updates
/// (`MapPutExact` and `MapPutAssoc`, both static and dynamic immediate keys).
pub(super) fn select_put(
    s: &mut Sel,
    op: &PrimOp,
    dsts: &[ValId],
    args: &[ValId],
    fail: Option<BlockId>,
) -> Result<bool, CompileError> {
    if !matches!(op, PrimOp::MapPutAssoc | PrimOp::MapPutExact) || dsts.len() != 1 || args.len() != 3
    {
        return Ok(false);
    }
    if let Some(bits) = s.plan.consts[args[1].0 as usize] {
        if bits & TAG_PRIMARY_MASK != TAG_PRIMARY_IMMED {
            return Ok(false);
        }
    }
    require(
        vtype(s, dsts[0]) == ValType::Term && all_type(s, args, ValType::Term),
        "MapPut requires Term operands and result",
    )?;

    let slow = new_label(s);
    let done = new_label(s);
    prepare_thunk_args(s, &args[..3])?;
    emit(
        s,
        MachOp::CallFunc {
            func: NativeThunk::FlatMapPut1.func_id(),
            safepoint: NO_SAFEPOINT,
        },
    );
    emit(s, MachOp::CmpRI { a: s.ri.cret, imm: FLATMAP_SLOW as i32 });
    emit(
        s,
        MachOp::Jcc {
            cond: Cond::Eq,
            label: slow,
        },
    );
    put(s, dsts[0], s.ri.cret)?;
    emit(s, MachOp::Label(done));

    let was_cold = s.in_cold;
    s.in_cold = true;
    emit(s, MachOp::Label(slow));
    // `FlatMapPut1`'s slow path already staged `(map, key, val)` into `ctx.x_regs[0..3]`.
    let nargs = prim_nargs(s, op, args.len(), fail);
    sel_prim_staged(s, dsts, op, nargs, fail)?;
    emit(s, MachOp::Jmp { label: done });
    s.in_cold = was_cold;
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lower_rt::{LowProgram, lower_function};
    use crate::ssa::{CallConv, SsaBlock, verify_function};
    use alloc::vec;

    fn map_op(
        target: Target,
        op: PrimOp,
        keys: usize,
        fail: Option<BlockId>,
        catches: bool,
    ) -> Vec<MachOp> {
        let presence = op == PrimOp::HasMapFields;
        let ret = if presence {
            ValType::Bool
        } else {
            ValType::Term
        };
        let mut val_types = vec![ValType::Term; 1 + keys];
        let mut args = vec![ValId(0)];
        let mut instrs = vec![SsaInstr::RedsCheck { cost: 1 }];
        let mut dsts = Vec::new();
        for k in 1..=keys as u32 {
            let dst = ValId(k);
            instrs.push(SsaInstr::ConstSmall {
                dst,
                val: i64::from(k),
            });
            args.push(dst);
        }
        for _ in 0..if presence { 1 } else { keys } {
            dsts.push(ValId(val_types.len() as u32));
            val_types.push(ret);
        }
        instrs.push(SsaInstr::Prim {
            dsts: dsts.clone(),
            op,
            args,
            fail,
        });
        let mut blocks = vec![SsaBlock {
            id: BlockId(0),
            params: vec![ValId(0)],
            instrs,
            term: SsaTerm::Return(vec![dsts[0]]),
        }];
        if let Some(id) = fail {
            let mut instrs = Vec::new();
            let mut value = ValId(0);
            if catches {
                let next = val_types.len() as u32;
                val_types.extend_from_slice(&[ValType::Term; 3]);
                value = ValId(next + 1);
                instrs.push(SsaInstr::Prim {
                    dsts: vec![ValId(next), value, ValId(next + 2)],
                    op: PrimOp::GetException,
                    args: vec![],
                    fail: None,
                });
            }
            blocks.push(SsaBlock {
                id,
                params: vec![],
                instrs,
                term: SsaTerm::Return(vec![value]),
            });
        }
        let f = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ret],
            blocks,
            val_types,
        };
        verify_function(&f).expect("valid SSA for a map match");
        let prog = LowProgram {
            atom_table: vec![],
            functions: vec![lower_function(&f).expect("lower map match")],
            exports: vec![],
            literals: vec![],
            on_load: vec![],
            records: vec![],
        };
        select_function(&prog, 0, target, &[], &[false], false)
            .expect("select map match")
            .ops
    }

    fn primitive_call(ops: &[MachOp]) -> usize {
        ops.iter()
            .position(|op| {
                matches!(
                    op,
                    MachOp::CallRt {
                        sym: RtSym::Prim,
                        ..
                    }
                )
            })
            .expect("native fallback retains the primitive")
    }

    #[test]
    fn branch_only_lookup_jumps_directly_on_a_complete_miss() {
        for target in [Target::LinuxX86_64, Target::LinuxAArch64] {
            let ops = map_op(target, PrimOp::MapGetElements, 1, Some(BlockId(1)), false);
            assert!(
                ops[..primitive_call(&ops)]
                    .iter()
                    .any(|op| matches!(op, MachOp::Jmp { label: 1 }))
            );
        }
    }

    #[test]
    fn exceptional_lookup_preserves_the_runtime_failure_path() {
        let catch = map_op(
            Target::LinuxX86_64,
            PrimOp::MapGetElements,
            1,
            Some(BlockId(1)),
            true,
        );
        assert!(
            !catch[..primitive_call(&catch)]
                .iter()
                .any(|op| matches!(op, MachOp::Jmp { label: 1 }))
        );
        let propagate = map_op(Target::LinuxX86_64, PrimOp::MapGetElements, 1, None, false);
        assert!(
            propagate[primitive_call(&propagate) + 1..]
                .iter()
                .any(|op| { matches!(op, MachOp::Jcc { cond: Cond::Eq, .. }) })
        );
    }

    #[test]
    fn later_key_requires_a_complete_scan_before_direct_failure() {
        let target = Target::LinuxAArch64;
        let ops = map_op(target, PrimOp::MapGetElements, 2, Some(BlockId(1)), false);
        let cold = &ops[..primitive_call(&ops)];
        assert!(cold.windows(3).any(|window| matches!(window, [
            MachOp::Label(scan),
            MachOp::AluRI { op: AluOp::Sub, dst, imm: 8 },
            MachOp::LoadIdx { index, size: 8, .. },
        ] if dst == index && cold.iter().any(|op| matches!(op, MachOp::Jcc { cond: Cond::Ne, label } if label == scan)))));
    }

    #[test]
    fn empty_flatmap_presence_writes_false_before_the_slow_path() {
        let ops = map_op(Target::LinuxAArch64, PrimOp::HasMapFields, 1, None, false);
        let fast = &ops[..primitive_call(&ops)];
        let miss = fast
            .windows(3)
            .find_map(|window| match window {
                [
                    MachOp::Lea { off, .. },
                    MachOp::CmpRI { imm: 0, .. },
                    MachOp::Jcc {
                        cond: Cond::Eq,
                        label,
                    },
                ] if *off == boxed_word_offset(MAP_META + 1) => Some(*label),
                _ => None,
            })
            .expect("empty-map check has a distinct false path");
        assert!(fast.windows(2).any(|window| matches!(window,
            [MachOp::Label(label), MachOp::MovRI { imm: 0, .. }] if *label == miss)));
    }
}
