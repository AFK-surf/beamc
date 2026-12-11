//! Scalar LowSSA operations and synchronous runtime primitives.

use beamc_core::abi_names::nif::{module_bit, NIF_MODULES_PTR};
use beamc_core::abi_names::term_layout::{
    MAP_KIND_FLAT, MAP_KIND_MASK, MAP_KIND_ROOT, MAP_KIND_SHIFT, MAP_META, MAP_ROOT_SIZE,
    MATCH_CTX_FLAG, SUB_BIN_OFFSET, SUB_BIN_SIZE,
};
use beamc_core::abi_names::PRIM_BRANCH_ONLY;
use beamc_core::ssa::{CmpOp, FloatOp, InlineBif, IntBitOp, PrimOp, TypeTest};
use beamc_wasm_abi::{Helper, SYM_INLINE_BIF};

use super::*;

const _: () = {
    assert!(ATOM_FALSE == 0 && ATOM_TRUE == 1);
    assert!(TAG_SMALL == TAG_SMALL_MASK);
    assert!(HDR_HEAP_BIN == HDR_REFC_BIN + 4 && HDR_SUB_BIN == HDR_HEAP_BIN + 4);
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum BifFast {
    Inline(InlineBif),
    Abs,
    MapSize,
    Max,
    Min,
    Not,
    SelfPid,
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum Arith {
    Add,
    Sub,
    Mul,
}

impl Arith {
    fn instruction(self) -> u8 {
        match self {
            Self::Add => 0x7c,
            Self::Sub => 0x7d,
            Self::Mul => 0x7e,
        }
    }

    fn helper(self) -> (Helper, &'static str) {
        match self {
            Self::Add => (Helper::BifAdd, SYM_BIF_ADD),
            Self::Sub => (Helper::BifSub, SYM_BIF_SUB),
            Self::Mul => (Helper::BifMul, SYM_BIF_MUL),
        }
    }
}

impl Emitter<'_, '_> {
    pub(super) fn scalar(&mut self, instr: &SsaInstr) -> Result<Check, CompileError> {
        use SsaInstr::*;
        match instr {
            ConstSmall { dst, val } => {
                match self.val(*dst) {
                    ssa::ValType::Term => {
                        self.b.const_i64(
                            encode_small(*val)
                                .ok_or_else(|| error("small literal out of range"))?,
                        );
                    }
                    ssa::ValType::I64 => self.b.const_i64(*val as u64),
                    ssa::ValType::Bool => self.b.const_i32(*val as u32),
                    _ => return Err(error("invalid small literal type")),
                }
                self.put(*dst);
            }
            ConstAtom { dst, atom_id } => {
                self.b.const_i64(encode_atom(*atom_id));
                self.put(*dst);
            }
            ConstNil { dst } => {
                self.b.const_i64(TERM_NIL);
                self.put(*dst);
            }
            ConstFloatBits { dst, bits } => {
                match self.val(*dst) {
                    ssa::ValType::Term => self.float_box(*dst, |e| e.b.const_i64(*bits)),
                    ssa::ValType::F64 => {
                        self.b.const_i64(*bits);
                        self.b.byte(0xbf); // f64.reinterpret_i64
                        self.put(*dst);
                    }
                    _ => return Err(error("invalid float literal type")),
                }
            }
            ConstLiteral { dst, lit } => {
                self.global.literals.emit(&mut self.b, *lit);
                self.put(*dst);
            }
            BoxI64 { dst, src } => self.box_i64(*dst, *src),
            UnboxI64 { dst, src, fail } => {
                self.int_value(*src);
                self.put(*dst);
                self.tag_is(*src, TAG_SMALL_MASK, TAG_SMALL);
                self.b.byte(0x45); // i32.eqz
                return Ok(Check::Fail(Some(*fail)));
            }
            Add {
                dst,
                lhs,
                rhs,
                overflow,
            }
            | Sub {
                dst,
                lhs,
                rhs,
                overflow,
            }
            | Mul {
                dst,
                lhs,
                rhs,
                overflow,
            } => {
                let op = match instr {
                    Add { .. } => Arith::Add,
                    Sub { .. } => Arith::Sub,
                    _ => Arith::Mul,
                };
                return Ok(self.arithmetic(op, *dst, *lhs, *rhs, *overflow));
            }
            IntDiv {
                dst,
                lhs,
                rhs,
                fail,
            }
            | IntRem {
                dst,
                lhs,
                rhs,
                fail,
            } => {
                return Ok(self.divrem(matches!(instr, IntRem { .. }), *dst, *lhs, *rhs, *fail));
            }
            CmpEq { dst, lhs, rhs } | CmpLt { dst, lhs, rhs } => {
                let lt = matches!(instr, CmpLt { .. });
                if self.val(*lhs) == ssa::ValType::Term
                    && (lt || !lower_rt::term_eq_is_pure(self.f, self.constant, instr))
                {
                    self.compare_terms(
                        if lt { CmpOp::Lt } else { CmpOp::EqExact },
                        *lhs,
                        *rhs,
                        false,
                    );
                } else {
                    self.get(*lhs);
                    self.get(*rhs);
                    self.b.byte(match (ty(self.val(*lhs)), lt) {
                        (I32, false) => 0x46, // i32.eq
                        (I32, true) => 0x49,  // i32.lt_u
                        (I64, false) => 0x51, // i64.eq
                        (I64, true) => 0x53,  // i64.lt_s
                        (F64, false) => 0x61, // f64.eq
                        (F64, true) => 0x63,  // f64.lt
                    });
                }
                self.put_bool(*dst);
            }
            MakeTuple {
                dst,
                elems,
                stack_alloc,
            } => {
                let words = u32::try_from(elems.len() + 1).map_err(|_| error("tuple too large"))?;
                if *stack_alloc {
                    self.b.get(SP);
                    self.b
                        .const_i32(self.plan.tuple_slots[&(self.block, self.index)]);
                    self.b.byte(0x6a); // i32.add
                } else {
                    self.bump(words);
                }
                self.b.tee(self.i32_temp);
                self.b
                    .const_i64(make_header(HDR_TUPLE, u64::from(words - 1)));
                self.b.store(I64, 0);
                for (i, &elem) in elems.iter().enumerate() {
                    self.b.get(self.i32_temp);
                    self.get(elem);
                    self.b.store(I64, (i as u32 + 1) * 8);
                }
                let tag = if self.val(*dst) == ssa::ValType::Term {
                    TAG_PRIMARY_BOXED
                } else {
                    0
                };
                self.allocated_ptr(*dst, tag);
            }
            MakeCons { dst, head, tail } => {
                self.bump(2);
                self.b.tee(self.i32_temp);
                self.get(*head);
                self.b.store(I64, 0);
                self.b.get(self.i32_temp);
                self.get(*tail);
                self.b.store(I64, 8);
                self.allocated_ptr(*dst, TAG_PRIMARY_LIST);
            }
            TupleGet { dst, tuple, idx } => {
                self.ptr(*tuple);
                self.b.load(I64, (idx + 1) * 8);
                self.put(*dst);
            }
            ConsHead { dst, list } | ConsTail { dst, list } => {
                self.ptr(*list);
                self.b.load(
                    I64,
                    if matches!(instr, ConsHead { .. }) {
                        0
                    } else {
                        8
                    },
                );
                self.put(*dst);
            }
            Prim {
                dsts,
                op,
                args,
                fail,
            } => return self.scalar_prim(dsts, op, args, *fail),
            Line { .. } => {}
            CallDirect { .. }
            | CallBif { .. }
            | CallApply { .. }
            | CallFun { .. }
            | MakeFun { .. }
            | Send { .. }
            | RecvPeek { .. }
            | RecvWait { .. }
            | RecvRemove
            | RedsCheck { .. }
            | HeapCheck { .. } => {
                return Err(error("scheduler instruction reached scalar emitter"));
            }
        }
        Ok(Check::None)
    }

    fn ptr(&mut self, value: ValId) {
        self.get(value);
        self.b.byte(0xa7); // i32.wrap_i64
        if self.val(value) == ssa::ValType::Term {
            self.b.const_i32(!(TAG_PRIMARY_MASK as u32));
            self.b.byte(0x71); // i32.and
        }
    }

    fn allocated_ptr(&mut self, dst: ValId, tag: u64) {
        self.b.get(self.i32_temp);
        self.b.byte(0xad); // i64.extend_i32_u
        if tag != 0 {
            self.b.const_i64(tag);
            self.b.byte(0x84); // i64.or
        }
        self.put(dst);
    }

    fn int_value(&mut self, src: ValId) {
        self.get(src);
        if self.val(src) == ssa::ValType::Term {
            self.b.const_i64(u64::from(SMALL_SHIFT));
            self.b.byte(0x87); // i64.shr_s
        }
    }

    /// Turn the i64 on the operand stack into a tagged small.
    pub(super) fn tag_small(&mut self) {
        self.b.const_i64(u64::from(SMALL_SHIFT));
        self.b.byte(0x86); // i64.shl
        self.b.const_i64(TAG_SMALL);
        self.b.byte(0x84); // i64.or
    }

    /// Check that the i64 in the local round-trips through a small's payload.
    pub(super) fn fits_small(&mut self, local: u32) {
        self.b.get(local);
        self.b.const_i64(u64::from(SMALL_SHIFT));
        self.b.byte(0x86); // i64.shl
        self.b.const_i64(u64::from(SMALL_SHIFT));
        self.b.byte(0x87); // i64.shr_s
        self.b.get(local);
        self.b.byte(0x51); // i64.eq
    }

    fn put_bool(&mut self, dst: ValId) {
        if self.val(dst) == ssa::ValType::Term {
            self.b.byte(0xad); // i64.extend_i32_u
            self.b.const_i64(u64::from(IMMED2_SHIFT));
            self.b.byte(0x86); // i64.shl
            self.b.const_i64(encode_atom(ATOM_FALSE));
            self.b.byte(0x84); // i64.or
        }
        self.put(dst);
    }

    fn tag_is(&mut self, value: ValId, mask: u64, tag: u64) {
        self.get(value);
        self.b.const_i64(mask);
        self.b.byte(0x83); // i64.and
        self.b.const_i64(tag);
        self.b.byte(0x51); // i64.eq
    }

    pub(super) fn box_i64(&mut self, dst: ValId, src: ValId) {
        self.get(src);
        self.b.set(self.i64_temp);
        self.fits_small(self.i64_temp);
        self.b.open(0x04); // if
        self.get(src);
        self.tag_small();
        self.put(dst);
        self.b.byte(0x05); // else
        self.bump(2);
        self.b.set(self.i32_temp);
        self.get(src);
        self.b.const_i64(0);
        self.b.byte(0x53); // i64.lt_s
        self.b.set(self.i32_aux);

        self.b.get(self.i32_temp);
        self.b.const_i64(make_header(HDR_BIGNUM_NEG, 1));
        self.b.const_i64(make_header(HDR_BIGNUM_POS, 1));
        self.b.get(self.i32_aux);
        self.b.byte(0x1b); // select
        self.b.store(I64, 0);
        self.b.get(self.i32_temp);
        self.b.const_i64(0);
        self.get(src);
        self.b.byte(0x7d); // i64.sub, unsigned magnitude even for i64::MIN
        self.get(src);
        self.b.get(self.i32_aux);
        self.b.byte(0x1b); // select
        self.b.store(I64, 8);
        self.allocated_ptr(dst, TAG_PRIMARY_BOXED);
        self.b.byte(0x0b); // end
    }

    fn float_box(&mut self, dst: ValId, bits: impl FnOnce(&mut Self)) {
        self.bump(2);
        self.b.tee(self.i32_temp);
        self.b.const_i64(make_header(HDR_FLOAT, 1));
        self.b.store(I64, 0);
        self.b.get(self.i32_temp);
        bits(self);
        self.b.store(I64, 8);
        self.allocated_ptr(dst, TAG_PRIMARY_BOXED);
    }

    fn i32_operand(&mut self, val: ValId) {
        self.int_value(val);
        self.b.byte(0xa7); // i32.wrap_i64
        self.b.byte(0xac); // i64.extend_i32_s
        self.int_value(val);
        self.b.byte(0x51); // i64.eq
    }

    fn arithmetic(
        &mut self,
        op: Arith,
        dst: ValId,
        lhs: ValId,
        rhs: ValId,
        overflow: Option<BlockId>,
    ) -> Check {
        let tagged = self.val(dst) == ssa::ValType::Term;
        if !tagged {
            self.get(lhs);
            self.get(rhs);
            self.b.byte(op.instruction());
            if overflow.is_none() {
                self.put(dst);
                return Check::None;
            }
            self.b.tee(self.i64_temp);
            self.put(dst);
            self.integer_overflow(op, lhs, rhs);
            return Check::Fail(overflow);
        }

        if op != Arith::Mul {
            return self.tagged_add_sub(op, dst, lhs, rhs, overflow);
        }

        self.tag_is(lhs, TAG_SMALL_MASK, TAG_SMALL);
        self.tag_is(rhs, TAG_SMALL_MASK, TAG_SMALL);
        self.b.byte(0x71); // i32.and
        let checked_mul = overflow.is_some();
        if !checked_mul {
            // Larger inputs go through the existing bignum/float helper.
            self.i32_operand(lhs);
            self.i32_operand(rhs);
            self.b.byte(0x71); // i32.and
            self.b.byte(0x71); // i32.and
        }
        self.b.byte(0x04); // if (result i32)
        self.b.byte(I32 as u8);
        self.int_value(lhs);
        self.int_value(rhs);
        self.b.byte(op.instruction());
        self.b.set(self.i64_temp);
        self.fits_small(self.i64_temp);
        if checked_mul {
            self.integer_overflow(op, lhs, rhs);
            self.b.byte(0x45); // i32.eqz
            self.b.byte(0x71); // i32.and
        }
        self.b.byte(0x05);
        self.b.const_i32(0);
        self.b.byte(0x0b);
        self.b.tee(self.i32_aux);
        self.b.open(0x04);
        self.b.get(self.i64_temp);
        self.tag_small();
        self.put(dst);
        if overflow.is_none() {
            self.b.byte(0x05);
            let (helper, symbol) = op.helper();
            self.runtime_arith(helper, symbol, dst, lhs, rhs);
        }
        self.b.byte(0x0b);
        if overflow.is_some() {
            self.b.get(self.i32_aux);
            self.b.byte(0x45);
        } else {
            self.non_value(dst);
        }
        Check::Fail(overflow)
    }

    fn tagged_add_sub(
        &mut self,
        op: Arith,
        dst: ValId,
        lhs: ValId,
        rhs: ValId,
        overflow: Option<BlockId>,
    ) -> Check {
        let small = |v: ValId| {
            self.constant[v.0 as usize].filter(|&bits| bits & TAG_SMALL_MASK == TAG_SMALL)
        };
        let constant = small(rhs).map(|bits| (lhs, bits)).or_else(|| {
            (op == Arith::Add)
                .then(|| small(lhs).map(|bits| (rhs, bits)))
                .flatten()
        });
        if let Some((input, _)) = constant {
            self.tag_is(input, TAG_SMALL_MASK, TAG_SMALL);
        } else {
            self.both_small(lhs, rhs);
        }
        self.b.raw(&[0x04, I32 as u8]); // if (result i32)
        if let Some((input, bits)) = constant {
            let delta = bits & !TAG_SMALL_MASK;
            self.get(input);
            if delta == 0 {
                self.b.set(self.i64_temp);
                self.b.const_i32(1);
            } else {
                self.b.const_i64(delta);
                self.b.byte(op.instruction());
                self.b.tee(self.i64_temp);
                self.get(input);
                // A nonzero delta must move the result in the expected
                // signed direction. Subtraction works even for i64::MIN.
                let increases = ((delta as i64) > 0) == (op == Arith::Add);
                self.b.byte(if increases { 0x55 } else { 0x53 }); // i64.gt_s / lt_s
            }
        } else {
            self.get(lhs);
            self.get(rhs);
            self.b.const_i64(!TAG_SMALL_MASK);
            self.b.byte(0x83); // remove rhs's tag, preserving lhs's tag
            self.b.tee(self.i64_aux);
            self.b.byte(op.instruction());
            self.b.set(self.i64_temp);
            // Add: (lhs ^ result) & (delta ^ result).
            // Sub: (lhs ^ result) & (delta ^ lhs).
            self.get(lhs);
            self.b.get(self.i64_temp);
            self.b.byte(0x85); // i64.xor
            self.b.get(self.i64_aux);
            if op == Arith::Add {
                self.b.get(self.i64_temp);
            } else {
                self.get(lhs);
            }
            self.b.raw(&[0x85, 0x83]); // i64.xor; i64.and
            self.b.const_i64(0);
            self.b.byte(0x59); // i64.ge_s, no overflow
        }
        self.b.byte(0x05);
        self.b.const_i32(0);
        self.b.byte(0x0b);
        self.b.raw(&[0x04, I32 as u8]); // if (result failure)
        self.b.get(self.i64_temp);
        self.put(dst);
        self.b.const_i32(0);
        self.b.byte(0x05);
        if overflow.is_none() {
            let (helper, symbol) = op.helper();
            self.runtime_arith(helper, symbol, dst, lhs, rhs);
            self.non_value(dst);
        } else {
            self.b.const_i32(1);
        }
        self.b.byte(0x0b);
        Check::Fail(overflow)
    }

    fn integer_overflow(&mut self, op: Arith, lhs: ValId, rhs: ValId) {
        match op {
            Arith::Add | Arith::Sub => {
                self.int_value(lhs);
                self.int_value(rhs);
                self.b.byte(0x85); // i64.xor
                if op == Arith::Add {
                    self.b.const_i64(u64::MAX);
                    self.b.byte(0x85); // invert for equal operand signs
                }
                self.int_value(lhs);
                self.b.get(self.i64_temp);
                self.b.byte(0x85); // result sign differs from lhs
                self.b.byte(0x83); // i64.and
                self.b.const_i64(0);
                self.b.byte(0x53); // i64.lt_s
            }
            Arith::Mul => {
                self.i32_operand(lhs);
                self.i32_operand(rhs);
                self.b.byte(0x71);
                self.b.byte(0x04); // if (result i32)
                self.b.byte(I32 as u8);
                self.b.const_i32(0);
                self.b.byte(0x05);
                // Handle 0 and -1 without dividing. In all other cases,
                // wrapped_result / rhs differs from lhs exactly on overflow.
                self.int_value(rhs);
                self.b.const_i64(0);
                self.b.byte(0x51);
                self.b.byte(0x04);
                self.b.byte(I32 as u8);
                self.b.const_i32(0);
                self.b.byte(0x05);
                self.int_value(rhs);
                self.b.const_i64(u64::MAX);
                self.b.byte(0x51);
                self.b.byte(0x04);
                self.b.byte(I32 as u8);
                self.int_value(lhs);
                self.b.const_i64(i64::MIN as u64);
                self.b.byte(0x51);
                self.b.byte(0x05);
                self.b.get(self.i64_temp);
                self.int_value(rhs);
                self.b.byte(0x7f); // i64.div_s
                self.int_value(lhs);
                self.b.byte(0x52); // i64.ne
                self.b.raw(&[0x0b, 0x0b, 0x0b]);
            }
        }
    }

    fn divrem(&mut self, rem: bool, dst: ValId, lhs: ValId, rhs: ValId, fail: BlockId) -> Check {
        if self.val(dst) == ssa::ValType::Term {
            let (helper, symbol) = if rem {
                (Helper::BifRem, SYM_BIF_REM)
            } else {
                (Helper::BifIntDiv, SYM_BIF_DIV)
            };
            self.small_divisor(lhs, rhs, !rem);
            self.b.open(0x04);
            self.emit_small_divrem(lhs, rhs, rem);
            self.put(dst);
            self.b.byte(0x05);
            self.runtime_arith(helper, symbol, dst, lhs, rhs);
            self.b.byte(0x0b);
            self.non_value(dst);
            return Check::Fail(Some(fail));
        }

        self.get(rhs);
        self.b.const_i64(0);
        self.b.byte(0x51); // i64.eq
        if !rem {
            self.get(lhs);
            self.b.const_i64(i64::MIN as u64);
            self.b.byte(0x51);
            self.get(rhs);
            self.b.const_i64(u64::MAX);
            self.b.byte(0x51);
            self.b.raw(&[0x71, 0x72]); // i32.and; i32.or
        }
        self.b.tee(self.i32_aux);
        self.b.byte(0x45);
        self.b.open(0x04);
        self.get(lhs);
        self.get(rhs);
        // Wasm rem_s defines MIN % -1 as zero. Only div_s needs the overflow guard.
        self.b.byte(if rem { 0x81 } else { 0x7f });
        self.put(dst);
        self.b.byte(0x0b);
        self.b.get(self.i32_aux);
        Check::Fail(Some(fail))
    }

    fn runtime_arith(&mut self, helper: Helper, symbol: &str, dst: ValId, lhs: ValId, rhs: ValId) {
        let call = self.helper(helper, symbol, &[I32, I64, I64]);
        self.save_site();
        self.b.get(CTX);
        self.get(lhs);
        self.get(rhs);
        self.b.call(call);
        self.after_helper();
        self.b.get(self.result_local);
        self.put(dst);
    }

    pub(super) fn non_value(&mut self, val: ValId) {
        self.get(val);
        self.b.const_i64(TERM_THE_NON_VALUE);
        self.b.byte(0x51);
    }

    fn both_small(&mut self, lhs: ValId, rhs: ValId) {
        self.get(lhs);
        self.get(rhs);
        self.b.byte(0x83); // i64.and
        self.b.const_i64(TAG_SMALL_MASK);
        self.b.byte(0x83);
        self.b.const_i64(TAG_SMALL);
        self.b.byte(0x51); // i64.eq
    }

    fn compare_terms(&mut self, op: CmpOp, lhs: ValId, rhs: ValId, immediate: bool) {
        if immediate {
            self.get(lhs);
            self.get(rhs);
            self.b.byte(if matches!(op, CmpOp::Ne | CmpOp::NeExact) {
                0x52
            } else {
                0x51
            });
            return;
        }

        let comparison = match op {
            CmpOp::EqExact | CmpOp::NeExact => {
                self.exact_equality(lhs, rhs);
                if op == CmpOp::NeExact {
                    self.b.byte(0x45); // i32.eqz
                }
                return;
            }
            CmpOp::Eq => 0x51, // i64.eq
            CmpOp::Ne => 0x52, // i64.ne
            CmpOp::Lt => 0x53, // i64.lt_s
            CmpOp::Ge => 0x59, // i64.ge_s
        };
        self.both_small(lhs, rhs);
        self.b.raw(&[0x04, I32 as u8]); // if (result i32)
        self.get(lhs);
        self.get(rhs);
        self.b.byte(comparison);
        self.b.byte(0x05); // else
        self.b.get(CTX);
        self.get(lhs);
        self.get(rhs);
        let call = self.helper(Helper::Compare, SYM_BIF_CMP, &[I32, I64, I64, I64]);
        self.b.const_i64(0);
        self.b.call(call);
        self.b.const_i64(0);
        self.b.byte(comparison);
        self.b.byte(0x0b);
    }

    /// Pushes `lhs =:= rhs` as an i32. The word tests are the native ones in
    /// `equality_tests` (`beamc-core` `mach.rs`, `TermCmp::Exact`), and the two
    /// must stay the same: identical words are exactly equal; words with
    /// different primary tags, or two different immediates, are not. Only two
    /// boxed terms or two lists reach the runtime.
    fn exact_equality(&mut self, lhs: ValId, rhs: ValId) {
        self.get(lhs);
        self.get(rhs);
        self.b.byte(0x51); // i64.eq
        self.b.raw(&[0x04, I32 as u8]); // if (result i32)
        self.b.const_i32(1);
        self.b.byte(0x05); // else
        self.get(lhs);
        self.get(rhs);
        self.b.byte(0x85); // i64.xor
        self.b.const_i64(TAG_PRIMARY_MASK);
        self.b.byte(0x83); // i64.and
        self.b.byte(0x50); // i64.eqz: same primary tag
        self.get(lhs);
        self.b.const_i64(TAG_PRIMARY_MASK);
        self.b.byte(0x83); // i64.and
        self.b.const_i64(TAG_PRIMARY_IMMED);
        self.b.byte(0x52); // i64.ne: not an immediate
        self.b.byte(0x71); // i32.and
        self.b.raw(&[0x04, I32 as u8]); // if (result i32)
        self.b.get(CTX);
        self.get(lhs);
        self.get(rhs);
        let call = self.helper(Helper::EqExact, SYM_BIF_EQ_EXACT, &[I32, I64, I64]);
        self.b.call(call);
        self.b.byte(0xa7); // i32.wrap_i64 (0 or 1)
        self.b.byte(0x05); // else
        self.b.const_i32(0);
        self.b.byte(0x0b);
        self.b.byte(0x0b);
    }

    pub(super) fn header_test(&mut self, value: ValId, mask: u64, headers: &[u64]) {
        self.tag_is(value, TAG_PRIMARY_MASK, TAG_PRIMARY_BOXED);
        self.b.byte(0x04); // if (result i32)
        self.b.byte(I32 as u8);
        self.ptr(value);
        self.b.load(I64, 0);
        self.b.const_i64(mask);
        self.b.byte(0x83);
        self.b.set(self.i64_aux);
        for (i, &header) in headers.iter().enumerate() {
            self.b.get(self.i64_aux);
            self.b.const_i64(header);
            self.b.byte(0x51);
            if i != 0 {
                self.b.byte(0x72);
            }
        }
        self.b.byte(0x05);
        self.b.const_i32(0);
        self.b.byte(0x0b);
    }

    fn type_test(&mut self, op: TypeTest, value: ValId) {
        use TypeTest::*;
        match op {
            Atom => self.tag_is(value, TAG_IMMED2_MASK, TAG_ATOM),
            Nil => self.tag_is(value, u64::MAX, TERM_NIL),
            Boolean => {
                self.tag_is(value, u64::MAX, encode_atom(ATOM_FALSE));
                self.tag_is(value, u64::MAX, encode_atom(ATOM_TRUE));
                self.b.byte(0x72); // i32.or
            }
            List | NonEmptyList => {
                self.tag_is(value, TAG_PRIMARY_MASK, TAG_PRIMARY_LIST);
                if op == List {
                    self.tag_is(value, u64::MAX, TERM_NIL);
                    self.b.byte(0x72);
                }
            }
            Float | Tuple | Map | Function | Reference | AnyNativeRecord => {
                let headers: &[u64] = match op {
                    Float => &[HDR_FLOAT],
                    Tuple => &[HDR_TUPLE],
                    Map => &[HDR_MAP],
                    Function => &[HDR_FUN, HDR_EXPORT],
                    Reference => &[HDR_REF, HDR_EXT_REF, HDR_RESOURCE_BIN],
                    AnyNativeRecord => &[HDR_NATIVE_RECORD],
                    _ => unreachable!(),
                };
                self.header_test(value, HDR_SUBTAG_MASK, headers);
            }
            Integer | Number | Pid | Port => {
                let (mask, tag, headers): (_, _, &[u64]) = match op {
                    Integer => (TAG_SMALL_MASK, TAG_SMALL, &[HDR_BIGNUM_POS, HDR_BIGNUM_NEG]),
                    Number => (
                        TAG_SMALL_MASK,
                        TAG_SMALL,
                        &[HDR_BIGNUM_POS, HDR_BIGNUM_NEG, HDR_FLOAT],
                    ),
                    Pid => (TAG_IMMED2_MASK, TAG_PID, &[HDR_EXT_PID]),
                    Port => (TAG_IMMED2_MASK, TAG_PORT, &[HDR_EXT_PORT]),
                    _ => unreachable!(),
                };
                self.tag_is(value, mask, tag);
                self.header_test(value, HDR_SUBTAG_MASK, headers);
                self.b.byte(0x72);
            }
            Binary | Bitstring => self.binary_type_test(value, op == Binary),
        }
    }

    /// The three bitstring headers are contiguous. Match contexts reuse the
    /// sub-binary layout with a reserved bit in its offset.
    fn binary_type_test(&mut self, value: ValId, whole_bytes: bool) {
        self.tag_is(value, TAG_PRIMARY_MASK, TAG_PRIMARY_BOXED);
        self.b.raw(&[0x04, I32 as u8]); // if (result i32)
        self.ptr(value);
        self.b.tee(self.i32_temp);
        self.b.load(I64, 0);
        self.b.const_i64(HDR_SUBTAG_MASK);
        self.b.byte(0x83); // i64.and
        self.b.tee(self.i64_temp);
        self.b.const_i64(HDR_REFC_BIN);
        self.b.byte(0x7d); // i64.sub
        self.b.const_i64(HDR_SUB_BIN - HDR_REFC_BIN);
        self.b.byte(0x58); // i64.le_u
        self.b.raw(&[0x04, I32 as u8]);
        self.b.get(self.i64_temp);
        self.b.const_i64(HDR_SUB_BIN);
        self.b.byte(0x51);
        self.b.raw(&[0x04, I32 as u8]);
        self.b.get(self.i32_temp);
        self.b.load(I64, (SUB_BIN_OFFSET * size_of::<u64>()) as u32);
        self.b.const_i64(MATCH_CTX_FLAG);
        self.b.byte(0x83);
        self.b.byte(0x50); // i64.eqz
        self.b.byte(0x05);
        self.b.const_i32(1);
        self.b.byte(0x0b);
        if whole_bytes {
            // Refcounted binaries store a byte count. Heap and sub binaries
            // store the bit count in their first payload word.
            self.b.get(self.i64_temp);
            self.b.const_i64(HDR_REFC_BIN);
            self.b.byte(0x51);
            self.b.get(self.i32_temp);
            self.b.load(I64, (SUB_BIN_SIZE * size_of::<u64>()) as u32);
            self.b.const_i64(7);
            self.b.byte(0x83);
            self.b.byte(0x50);
            self.b.raw(&[0x72, 0x71]); // i32.or, i32.and
        }
        self.b.byte(0x05);
        self.b.const_i32(0);
        self.b.byte(0x0b);
        self.b.byte(0x05);
        self.b.const_i32(0);
        self.b.byte(0x0b);
    }

    fn scalar_prim(
        &mut self,
        dsts: &[ValId],
        op: &PrimOp,
        args: &[ValId],
        fail: Option<BlockId>,
    ) -> Result<Check, CompileError> {
        match op {
            PrimOp::TypeTest(kind) => {
                self.type_test(*kind, args[0]);
                self.put_bool(dsts[0]);
            }
            PrimOp::TestArity(arity) => {
                self.header_test(
                    args[0],
                    u64::MAX,
                    &[make_header(HDR_TUPLE, u64::from(*arity))],
                );
                self.put_bool(dsts[0]);
            }
            PrimOp::IsTaggedTuple { arity, tag_atom } => {
                if *arity == 0 {
                    self.b.const_i32(0);
                } else {
                    self.header_test(
                        args[0],
                        u64::MAX,
                        &[make_header(HDR_TUPLE, u64::from(*arity))],
                    );
                    self.b.byte(0x04); // if (result i32)
                    self.b.byte(I32 as u8);
                    self.ptr(args[0]);
                    self.b.load(I64, 8);
                    self.b.const_i64(encode_atom(*tag_atom));
                    self.b.byte(0x51);
                    self.b.byte(0x05);
                    self.b.const_i32(0);
                    self.b.byte(0x0b);
                }
                self.put_bool(dsts[0]);
            }
            PrimOp::Cmp(cmp) => {
                let immediate =
                    lower_rt::prim_class(self.constant, op, args) == lower_rt::PrimClass::Pure;
                self.compare_terms(*cmp, args[0], args[1], immediate);
                self.put_bool(dsts[0]);
            }
            PrimOp::FloatBox => self.float_box(dsts[0], |e| {
                e.get(args[0]);
                e.b.byte(0xbd); // i64.reinterpret_f64
            }),
            PrimOp::FloatFromTerm | PrimOp::FloatUnbox => {
                return self.float_from_term(dsts[0], op, args[0], fail);
            }
            PrimOp::FloatArith(float) | PrimOp::FloatArithUnchecked(float) => {
                self.get(args[0]);
                if !matches!(float, FloatOp::Neg | FloatOp::Sqrt) {
                    self.get(args[1]);
                }
                self.b.byte(match float {
                    FloatOp::Add => 0xa0,
                    FloatOp::Sub => 0xa1,
                    FloatOp::Mul => 0xa2,
                    FloatOp::Div => 0xa3,
                    FloatOp::Neg => 0x9a,
                    FloatOp::Sqrt => 0x9f,
                });
                self.b.tee(self.f64_temp);
                self.put(dsts[0]);
                if matches!(op, PrimOp::FloatArith(float) if *float != FloatOp::Neg) {
                    self.b.get(self.f64_temp);
                    self.b.byte(0x99); // f64.abs
                    self.b.const_i64(f64::MAX.to_bits());
                    self.b.byte(0xbf); // f64.reinterpret_i64
                    self.b.byte(0x65); // f64.le (also false for NaN)
                    if fail.is_none() {
                        self.b.byte(0x45); // i32.eqz
                        self.check_badarith()?;
                        return Ok(Check::None);
                    }
                    self.b.byte(0x04); // if (result i32)
                    self.b.byte(I32 as u8);
                    self.b.const_i32(0);
                    self.b.byte(0x05);
                    self.raise(EXC_ERROR, encode_atom(ATOM_BADARITH));
                    self.b.const_i32(1);
                    self.b.byte(0x0b);
                    return Ok(Check::Fail(fail));
                }
            }
            PrimOp::FloatCmp(cmp) => {
                self.get(args[0]);
                self.get(args[1]);
                self.b.byte(match cmp {
                    CmpOp::Lt => 0x63,
                    CmpOp::Ge => 0x66,
                    _ => return Err(error("unsupported unboxed float comparison")),
                });
                self.put_bool(dsts[0]);
            }
            PrimOp::FloatTrunc { mod_atom, fun_atom } => {
                self.get(args[0]);
                self.b.raw(&[0xfc, 6]); // i64.trunc_sat_f64_s
                self.b.set(self.i64_temp);
                self.fits_small(self.i64_temp);
                self.b.open(0x04);
                self.b.get(self.i64_temp);
                self.tag_small();
                self.put(dsts[0]);
                self.b.byte(0x05);
                self.xargs(args);
                // The operand is raw float bits, so no x register is a root.
                self.call_primitive(&PrimOp::FloatBox, 0);
                self.call_inline_bif(*mod_atom, *fun_atom, 1);
                self.b.get(self.result_local);
                self.put(dsts[0]);
                self.b.byte(0x0b);
                self.non_value(dsts[0]);
                return Ok(Check::Fail(fail));
            }
            PrimOp::IntBitOp(bit) => {
                self.get(args[0]);
                let opcode = match bit {
                    IntBitOp::Band | IntBitOp::Bor | IntBitOp::Bxor => {
                        self.get(args[1]);
                        match bit {
                            IntBitOp::Band => 0x83,
                            IntBitOp::Bor => 0x84,
                            _ => 0x85,
                        }
                    }
                    IntBitOp::Bnot => {
                        self.b.const_i64(u64::MAX);
                        0x85
                    }
                    IntBitOp::Shl(amount) | IntBitOp::Sar(amount) => {
                        self.b.const_i64(u64::from(*amount));
                        if matches!(bit, IntBitOp::Shl(_)) {
                            0x86
                        } else {
                            0x87
                        }
                    }
                };
                self.b.byte(opcode);
                self.put(dsts[0]);
            }
            PrimOp::Bif {
                bif,
                mod_atom,
                fun_atom,
            } => {
                let inline = self.inline_bif_fast(BifFast::Inline(*bif), args, None);
                if inline {
                    self.b.byte(0x05); // else
                }
                self.xargs(args);
                self.call_inline_bif(*mod_atom, *fun_atom, args.len() as u64);
                self.b.get(self.result_local);
                if inline {
                    self.b.byte(0x0b);
                }
                self.put(dsts[0]);
                self.non_value(dsts[0]);
                return Ok(Check::Fail(fail));
            }
            PrimOp::IsFunctionArity
            | PrimOp::IsNativeRecord(_)
            | PrimOp::IsRecordAccessible(_)
            | PrimOp::HasMapFields
            | PrimOp::TupleSetElement { .. }
            | PrimOp::UpdateRecord { .. }
            | PrimOp::MapGetElements
            | PrimOp::MapPutAssoc
            | PrimOp::MapPutExact
            | PrimOp::PutRecord { .. }
            | PrimOp::GetRecordElements { .. }
            | PrimOp::GetRecordField { .. }
            | PrimOp::GetException
            | PrimOp::CatchValue
            | PrimOp::BuildStacktrace
            | PrimOp::RawRaise
            | PrimOp::ReRaise
            | PrimOp::Raise { .. }
            | PrimOp::CheckTimeout
            | PrimOp::RecvNext
            | PrimOp::RecvTimeout
            | PrimOp::RecvMarkerReserve
            | PrimOp::RecvMarkerBind
            | PrimOp::RecvMarkerUse
            | PrimOp::RecvMarkerClear
            | PrimOp::BsStartMatch
            | PrimOp::BsGetPosition
            | PrimOp::BsSetPosition
            | PrimOp::BsGetTail
            | PrimOp::BsTestTail { .. }
            | PrimOp::BsTestUnit { .. }
            | PrimOp::BsEnsureAtLeast { .. }
            | PrimOp::BsEnsureExactly { .. }
            | PrimOp::BsMatchString { .. }
            | PrimOp::BsEqual { .. }
            | PrimOp::BsGet { .. }
            | PrimOp::BsSkip { .. }
            | PrimOp::BsInitWritable
            | PrimOp::BsCreateBin { .. }
            | PrimOp::NifStart => return Ok(self.generic_primitive(dsts, op, args, fail)),
        }
        Ok(Check::None)
    }

    /// Open a result-valued fast path only for cases that cannot fail or
    /// allocate. The pure read path uses charge_bif() without touching heap bounds.
    /// The caller emits the general BIF on the other branch.
    fn inline_bif_fast(&mut self, bif: BifFast, args: &[ValId], module: Option<u32>) -> bool {
        use BifFast::*;
        use InlineBif::*;

        match bif {
            Inline(Hd | Tl) => self.tag_is(args[0], TAG_PRIMARY_MASK, TAG_PRIMARY_LIST),
            Inline(TupleSize) => self.header_test(args[0], HDR_SUBTAG_MASK, &[HDR_TUPLE]),
            Inline(Trunc | Bnot) => self.tag_is(args[0], TAG_SMALL_MASK, TAG_SMALL),
            Inline(Band | Bor | Bxor) | Max | Min => self.both_small(args[0], args[1]),
            Inline(Div | Rem) => self.small_divisor(args[0], args[1], bif == Inline(Div)),
            Inline(Element) => {
                self.tag_is(args[0], TAG_SMALL_MASK, TAG_SMALL);
                self.header_test(args[1], HDR_SUBTAG_MASK, &[HDR_TUPLE]);
                self.b.byte(0x71); // i32.and
                self.b.raw(&[0x04, I32 as u8]);
                self.int_value(args[0]);
                self.b.const_i64(1);
                self.b.byte(0x7d); // i64.sub
                self.ptr(args[1]);
                self.b.tee(self.i32_temp);
                self.b.load(I64, 0);
                self.b.const_i64(u64::from(HDR_ARITY_SHIFT));
                self.b.raw(&[0x88, 0x54]); // i64.shr_u; i64.lt_u
                self.b.byte(0x05);
                self.b.const_i32(0);
                self.b.byte(0x0b);
            }
            Inline(Bsl | Bsr) => {
                self.both_small(args[0], args[1]);
                self.int_value(args[1]);
                self.b.tee(self.i64_aux);
                if bif == Inline(Bsl) {
                    self.b.const_i64(u64::from(64 - SMALL_SHIFT));
                    self.b.raw(&[0x54, 0x71]); // i64.lt_u; i32.and
                    self.b.raw(&[0x04, I32 as u8]);
                    self.int_value(args[0]);
                    self.b.get(self.i64_aux);
                    self.b.byte(0x86); // i64.shl
                    self.b.tee(self.i64_temp);
                    self.b.get(self.i64_aux);
                    self.b.byte(0x87); // i64.shr_s
                    self.int_value(args[0]);
                    self.b.byte(0x51);
                    self.fits_small(self.i64_temp);
                    self.b.byte(0x71);
                    self.b.byte(0x05);
                    self.b.const_i32(0);
                    self.b.byte(0x0b);
                } else {
                    self.b.const_i64(0);
                    self.b.raw(&[0x59, 0x71]); // i64.ge_s; i32.and
                }
            }
            Inline(ByteSize | BitSize) => self.binary_type_test(args[0], false),
            Abs => {
                self.tag_is(args[0], TAG_SMALL_MASK, TAG_SMALL);
                self.get(args[0]);
                self.b
                    .const_i64(encode_small(-(1_i64 << (63 - SMALL_SHIFT))).unwrap());
                self.b.raw(&[0x52, 0x71]); // i64.ne; i32.and
            }
            MapSize => {
                self.header_test(args[0], HDR_SUBTAG_MASK, &[HDR_MAP]);
                self.b.raw(&[0x04, I32 as u8]);
                self.ptr(args[0]);
                self.b.tee(self.i32_temp);
                self.b.load(I64, (MAP_META * size_of::<u64>()) as u32);
                self.b.const_i64(u64::from(SMALL_SHIFT));
                self.b.byte(0x87); // i64.shr_s
                self.b.tee(self.i64_aux);
                self.b.const_i64(MAP_KIND_MASK as u64);
                self.b.byte(0x83); // i64.and
                self.b.tee(self.i64_temp);
                self.b.const_i64(MAP_KIND_FLAT as u64);
                self.b.byte(0x51);
                self.b.get(self.i64_temp);
                self.b.const_i64(MAP_KIND_ROOT as u64);
                self.b.raw(&[0x51, 0x72]); // i64.eq; i32.or
                self.b.byte(0x05);
                self.b.const_i32(0);
                self.b.byte(0x0b);
            }
            Not => self.type_test(TypeTest::Boolean, args[0]),
            SelfPid => self.b.const_i32(1),
            Inline(MathSqrt) => return false,
        }
        if let Some(module) = module {
            self.bif_nif_uncovered(module);
            self.b.byte(0x71); // i32.and
        }
        self.b.raw(&[0x04, I64 as u8]); // if (result i64)
        match bif {
            Inline(Hd | Tl) => {
                self.ptr(args[0]);
                self.b.load(I64, if bif == Inline(Hd) { 0 } else { 8 });
            }
            Inline(Element) => {
                self.b.get(self.i32_temp);
                self.int_value(args[0]);
                self.b.byte(0xa7); // i32.wrap_i64
                self.b.const_i32(3);
                self.b.raw(&[0x74, 0x6a]); // i32.shl; i32.add
                self.b.load(I64, 0);
            }
            Inline(TupleSize) => {
                self.ptr(args[0]);
                self.b.load(I64, 0);
                self.b.const_i64(u64::from(HDR_ARITY_SHIFT));
                self.b.byte(0x88); // i64.shr_u
                self.tag_small();
            }
            Inline(Trunc) => self.get(args[0]),
            Inline(Bnot) => {
                self.get(args[0]);
                self.b.const_i64(!TAG_SMALL_MASK);
                self.b.byte(0x85); // i64.xor
            }
            Inline(Band | Bor | Bxor) => {
                self.get(args[0]);
                self.get(args[1]);
                self.b.byte(match bif {
                    Inline(Band) => 0x83,
                    Inline(Bor) => 0x84,
                    _ => 0x85,
                });
                if bif == Inline(Bxor) {
                    self.b.const_i64(TAG_SMALL);
                    self.b.byte(0x84);
                }
            }
            Inline(Div | Rem) => self.emit_small_divrem(args[0], args[1], bif == Inline(Rem)),
            Inline(Bsl) => {
                self.b.get(self.i64_temp);
                self.tag_small();
            }
            Inline(Bsr) => {
                self.int_value(args[0]);
                self.b.get(self.i64_aux);
                self.b.const_i64(63);
                self.b.get(self.i64_aux);
                self.b.const_i64(63);
                self.b.raw(&[0x54, 0x1b, 0x87]); // i64.lt_u; select; i64.shr_s
                self.tag_small();
            }
            Inline(ByteSize | BitSize) => {
                self.b.get(self.i32_temp);
                self.b.load(I64, (SUB_BIN_SIZE * size_of::<u64>()) as u32);
                self.b.set(self.i64_aux);
                self.b.get(self.i64_temp);
                self.b.const_i64(HDR_REFC_BIN);
                self.b.byte(0x51);
                self.b.raw(&[0x04, I64 as u8]);
                self.b.get(self.i64_aux);
                if bif == Inline(BitSize) {
                    self.b.const_i64(3);
                    self.b.byte(0x86); // byte count to bit count
                }
                self.b.byte(0x05);
                self.b.get(self.i64_aux);
                if bif == Inline(ByteSize) {
                    self.b.const_i64(7);
                    self.b.byte(0x7c);
                    self.b.const_i64(3);
                    self.b.byte(0x88);
                }
                self.b.byte(0x0b);
                self.tag_small();
            }
            Abs => {
                self.b.const_i64(0);
                self.int_value(args[0]);
                self.b.byte(0x7d); // i64.sub
                self.int_value(args[0]);
                self.int_value(args[0]);
                self.b.const_i64(0);
                self.b.raw(&[0x53, 0x1b]); // i64.lt_s; select
                self.tag_small();
            }
            MapSize => {
                self.b.get(self.i64_temp);
                self.b.const_i64(MAP_KIND_FLAT as u64);
                self.b.byte(0x51);
                self.b.raw(&[0x04, I64 as u8]);
                self.b.get(self.i64_aux);
                self.b.const_i64(u64::from(MAP_KIND_SHIFT));
                self.b.byte(0x87); // i64.shr_s
                self.tag_small();
                self.b.byte(0x05);
                self.b.get(self.i32_temp);
                self.b.load(I64, (MAP_ROOT_SIZE * size_of::<u64>()) as u32);
                self.b.byte(0x0b);
            }
            Max | Min => {
                self.get(args[0]);
                self.get(args[1]);
                self.get(args[0]);
                self.get(args[1]);
                self.b.byte(if bif == Min { 0x53 } else { 0x55 }); // i64.lt_s / i64.gt_s
                self.b.byte(0x1b); // select
            }
            Not => {
                self.get(args[0]);
                self.b
                    .const_i64(encode_atom(ATOM_TRUE) ^ encode_atom(ATOM_FALSE));
                self.b.byte(0x85);
            }
            SelfPid => self.b.ctx_load(I64, CTX_OFF_PID),
            Inline(MathSqrt) => unreachable!(),
        }
        if module.is_some() || matches!(bif, Inline(Element | Bsl | Bsr | ByteSize | BitSize)) {
            self.charge_bif();
        }
        true
    }

    fn small_divisor(&mut self, lhs: ValId, rhs: ValId, div: bool) {
        self.both_small(lhs, rhs);
        self.get(rhs);
        self.b.const_i64(encode_small(0).unwrap());
        self.b.raw(&[0x52, 0x71]); // i64.ne; i32.and
        if div {
            // The only two-small quotient outside the small range is MIN_SMALL div -1.
            self.get(rhs);
            self.b.const_i64(encode_small(-1).unwrap());
            self.b.raw(&[0x52, 0x71]);
        }
    }

    fn emit_small_divrem(&mut self, lhs: ValId, rhs: ValId, rem: bool) {
        self.int_value(lhs);
        self.int_value(rhs);
        self.b.byte(if rem { 0x81 } else { 0x7f });
        self.tag_small();
    }

    fn bif_nif_uncovered(&mut self, module: u32) {
        let (word, bit) = module_bit(module);
        self.b.ctx_load(I32, NIF_MODULES_PTR);
        self.b.load(I64, word * 8);
        self.b.const_i64(1 << bit);
        self.b.raw(&[0x83, 0x50]); // i64.and; i64.eqz
    }

    fn call_bif_helper(&mut self, helper: Helper, symbol: &str, key: u32, args: &[ValId]) {
        let call = self.helper(helper, symbol, &[I32, I32, I64, I64, I64]);
        self.b.get(CTX);
        self.b.const_i32(key);
        for i in 0..beamc_core::abi_names::direct_bif::MAX_ARITY {
            if let Some(&arg) = args.get(i) {
                self.get(arg);
            } else {
                self.b.const_i64(0);
            }
        }
        self.b.call(call);
    }

    pub(super) fn direct_bif(&mut self, key: u32, module: u32, function: u32, args: &[ValId]) {
        use BifFast::*;
        let atoms = &self.global.low.atom_table;
        let (m, f, arity) = (
            atoms[module as usize].as_str(),
            atoms[function as usize].as_str(),
            args.len() as u8,
        );
        let fast = match (m, f, arity) {
            ("erlang", "self", 0) => Some(SelfPid),
            ("erlang", "max", 2) => Some(Max),
            ("erlang", "min", 2) => Some(Min),
            ("erlang", "not", 1) => Some(Not),
            ("erlang", "abs", 1) => Some(Abs),
            ("erlang", "map_size", 1) | ("maps", "size", 1) => Some(MapSize),
            ("erlang", "element", 2) => Some(Inline(InlineBif::Element)),
            ("erlang", "hd", 1) => Some(Inline(InlineBif::Hd)),
            ("erlang", "tl", 1) => Some(Inline(InlineBif::Tl)),
            ("erlang", "tuple_size", 1) => Some(Inline(InlineBif::TupleSize)),
            ("erlang", "byte_size", 1) => Some(Inline(InlineBif::ByteSize)),
            ("erlang", "bit_size", 1) => Some(Inline(InlineBif::BitSize)),
            _ => None,
        };
        let inline = fast.is_some_and(|bif| self.inline_bif_fast(bif, args, Some(module)));
        let leaf = !inline && beamc_wasm_abi::BifLeaf::from_mfa(m, f, arity).is_some();
        if leaf {
            self.bif_nif_uncovered(module);
            self.b.raw(&[0x04, I64 as u8]); // if (result i64)
            self.call_bif_helper(Helper::BifLeaf, beamc_wasm_abi::SYM_BIF_LEAF, key, args);
            self.b.byte(0x05);
            self.b.const_i64(0);
            self.b.byte(0x0b);
            self.b.tee(self.i64_temp);
            self.b.raw(&[0x50, 0x45, 0x04, I64 as u8]); // i64.eqz; i32.eqz; if (result i64)
            self.charge_bif();
            self.b.get(self.i64_temp);
        }
        if inline || leaf {
            self.b.byte(0x05);
        }
        self.save_site();
        self.call_bif_helper(
            Helper::CallBif,
            beamc_wasm_abi::SYM_CALL_BIF_DIRECT,
            key,
            args,
        );
        self.after_helper();
        self.b.get(self.result_local);
        if inline || leaf {
            self.b.byte(0x0b);
        }
    }

    fn float_from_term(
        &mut self,
        dst: ValId,
        op: &PrimOp,
        src: ValId,
        fail: Option<BlockId>,
    ) -> Result<Check, CompileError> {
        let convert_integer = matches!(op, PrimOp::FloatFromTerm);
        if !convert_integer {
            let is_float = self.plan.graph.unboxes_known_float[dst.0 as usize];
            if is_float || fail.is_none() {
                if !is_float {
                    self.header_test(src, HDR_SUBTAG_MASK, &[HDR_FLOAT]);
                    self.b.byte(0x45); // i32.eqz
                    self.check_badarith()?;
                }
                self.ptr(src);
                self.b.load(F64, 8);
                self.put(dst);
                return Ok(Check::None);
            }
        }
        if convert_integer {
            self.tag_is(src, TAG_SMALL_MASK, TAG_SMALL);
            self.b.raw(&[0x04, I32 as u8]); // if (result i32)
            self.int_value(src);
            self.b.byte(0xb9); // f64.convert_i64_s
            self.put(dst);
            self.b.const_i32(0);
            self.b.byte(0x05);
        }
        self.header_test(src, HDR_SUBTAG_MASK, &[HDR_FLOAT]);
        self.b.raw(&[0x04, I32 as u8]); // if (result i32)
        self.ptr(src);
        self.b.load(F64, 8);
        self.put(dst);
        self.b.const_i32(0);
        self.b.byte(0x05);
        if !convert_integer && prim_branch_only(self.f, fail) {
            self.b.const_i32(1);
        } else {
            self.generic_primitive(&[dst], op, &[src], fail);
            // The result already lives in a typed local. Later helpers may scan
            // the x bank as tagged terms.
            self.b.get(CTX);
            self.b.const_i64(TERM_NIL);
            self.b.store(I64, CTX_OFF_X_REGS as u32);
        }
        self.b.byte(0x0b);
        if convert_integer {
            self.b.byte(0x0b);
        }
        Ok(Check::Fail(fail))
    }

    fn call_primitive(&mut self, op: &PrimOp, nargs: u64) {
        let desc = self.global.prims.intern(op);
        let call = self.helper(Helper::Prim, SYM_PRIM, &[I32, I64, I64]);
        self.save_site();
        self.b.get(CTX);
        self.b.const_i64(u64::from(desc));
        self.b.const_i64(nargs);
        self.b.call(call);
        self.after_helper();
    }

    fn call_inline_bif(&mut self, mod_atom: u32, fun_atom: u32, nargs: u64) {
        let call = self.helper(Helper::InlineBif, SYM_INLINE_BIF, &[I32, I64, I64, I64]);
        self.save_site();
        self.b.get(CTX);
        self.b.const_i64(encode_atom(mod_atom));
        self.b.const_i64(encode_atom(fun_atom));
        self.b.const_i64(nargs);
        self.b.call(call);
        self.after_helper();
    }

    fn generic_primitive(
        &mut self,
        dsts: &[ValId],
        op: &PrimOp,
        args: &[ValId],
        fail: Option<BlockId>,
    ) -> Check {
        self.xargs(args);
        let mut nargs = args.len() as u64;
        if matches!(
            op,
            PrimOp::MapGetElements
                | PrimOp::BsStartMatch
                | PrimOp::BsGet { .. }
                | PrimOp::BsSkip { .. }
        ) && prim_branch_only(self.f, fail)
        {
            nargs |= PRIM_BRANCH_ONLY;
        }
        self.call_primitive(op, nargs);
        if dsts.len() == 1 && self.val(dsts[0]) == ssa::ValType::Bool {
            self.b.get(self.result_local);
            self.b.byte(0xa7);
            self.put(dsts[0]);
            return Check::None;
        }
        for (i, &dst) in dsts.iter().enumerate() {
            self.b.read_x(i, ty(self.val(dst)));
            self.put(dst);
        }
        self.b.get(self.result_local);
        self.b.byte(0x50); // i64.eqz
        Check::Fail(fail)
    }
}

/// A guard failure is only an internal edge; a catch or try must see the exception fields.
pub(super) fn prim_branch_only(f: &SsaFunction, fail: Option<BlockId>) -> bool {
    let Some(mut target) = fail else { return false };
    for _ in 0..f.blocks.len() {
        let block = &f.blocks[target.0 as usize];
        if block.instrs.iter().any(|instr| {
            matches!(
                instr,
                SsaInstr::Prim {
                    op: PrimOp::GetException | PrimOp::CatchValue,
                    ..
                }
            )
        }) {
            return false;
        }
        let SsaTerm::Jump { target: next, .. } = block.term else {
            return true;
        };
        if !block.instrs.iter().all(|instr| {
            matches!(
                instr,
                SsaInstr::Line { .. } | SsaInstr::RedsCheck { .. } | SsaInstr::HeapCheck { .. }
            )
        }) {
            return true;
        }
        target = next;
    }
    true
}

fn bounded_leaf(f: &SsaFunction, consts: &[Option<u64>], instr: &SsaInstr) -> bool {
    match instr {
        SsaInstr::ConstSmall { .. }
        | SsaInstr::ConstAtom { .. }
        | SsaInstr::ConstNil { .. }
        | SsaInstr::ConstFloatBits { .. }
        | SsaInstr::ConstLiteral { .. }
        | SsaInstr::BoxI64 { .. }
        | SsaInstr::UnboxI64 { .. }
        | SsaInstr::MakeTuple { .. }
        | SsaInstr::TupleGet { .. }
        | SsaInstr::MakeCons { .. }
        | SsaInstr::ConsHead { .. }
        | SsaInstr::ConsTail { .. }
        | SsaInstr::RedsCheck { .. }
        | SsaInstr::HeapCheck { .. }
        | SsaInstr::Line { .. } => true,
        SsaInstr::Add { lhs, .. }
        | SsaInstr::Sub { lhs, .. }
        | SsaInstr::Mul { lhs, .. }
        | SsaInstr::IntDiv { lhs, .. }
        | SsaInstr::IntRem { lhs, .. } => lower_rt::val_type(f, *lhs) == ssa::ValType::I64,
        SsaInstr::CmpEq { lhs, .. } => {
            lower_rt::val_type(f, *lhs) != ssa::ValType::Term
                || lower_rt::term_eq_is_pure(f, consts, instr)
        }
        SsaInstr::CmpLt { lhs, .. } => lower_rt::val_type(f, *lhs) != ssa::ValType::Term,
        SsaInstr::Prim { op, args, .. } => match op {
            PrimOp::FloatUnbox | PrimOp::FloatFromTerm | PrimOp::FloatArith(_) => true,
            _ => lower_rt::prim_class(consts, op, args) == lower_rt::PrimClass::Pure,
        },
        SsaInstr::CallDirect { .. }
        | SsaInstr::CallBif { .. }
        | SsaInstr::CallApply { .. }
        | SsaInstr::CallFun { .. }
        | SsaInstr::MakeFun { .. }
        | SsaInstr::Send { .. }
        | SsaInstr::RecvPeek { .. }
        | SsaInstr::RecvWait { .. }
        | SsaInstr::RecvRemove => false,
    }
}

/// Mirror native C4: omit only a unit entry check on a forward-only, bounded-work leaf.
pub(super) fn elide_entry_reds(f: &SsaFunction, consts: &[Option<u64>]) -> bool {
    if !matches!(
        f.blocks.first().and_then(|block| block.instrs.first()),
        Some(SsaInstr::RedsCheck { cost: 1 })
    ) {
        return false;
    }
    let mut successors = Vec::new();
    f.blocks.iter().enumerate().all(|(index, block)| {
        if matches!(
            block.term,
            SsaTerm::TailCallDirect { .. }
                | SsaTerm::TailCallApply { .. }
                | SsaTerm::TailCallFun { .. }
                | SsaTerm::TailCallBif { .. }
        ) {
            return false;
        }
        successors.clear();
        lower_rt::term_succs(&block.term, &mut successors);
        successors.iter().all(|target| target.0 as usize > index)
            && block.instrs.iter().all(|instr| {
                lower_rt::instr_side_exit(instr).is_none_or(|target| target.0 as usize > index)
                    && bounded_leaf(f, consts, instr)
            })
    })
}

fn local_nothrow(f: &SsaFunction, instr: &SsaInstr) -> bool {
    match instr {
        SsaInstr::ConstSmall { .. }
        | SsaInstr::ConstAtom { .. }
        | SsaInstr::ConstNil { .. }
        | SsaInstr::ConstFloatBits { .. }
        | SsaInstr::ConstLiteral { .. }
        | SsaInstr::BoxI64 { .. }
        | SsaInstr::UnboxI64 { .. }
        | SsaInstr::RedsCheck { .. }
        | SsaInstr::HeapCheck { .. }
        | SsaInstr::Line { .. }
        | SsaInstr::MakeTuple { .. }
        | SsaInstr::MakeCons { .. }
        | SsaInstr::Prim {
            op: PrimOp::IntBitOp(_),
            fail: None,
            ..
        } => true,
        SsaInstr::Add { dst, .. } | SsaInstr::Sub { dst, .. } | SsaInstr::Mul { dst, .. } => {
            lower_rt::val_type(f, *dst) == ssa::ValType::I64
        }
        SsaInstr::CmpEq { lhs, .. } | SsaInstr::CmpLt { lhs, .. } => {
            lower_rt::val_type(f, *lhs) == ssa::ValType::I64
        }
        _ => false,
    }
}

/// Admit one straight-line block with no calls, stack slots, allocation or
/// effective safepoints. A regular Wasm call can therefore add only one frame.
pub(super) fn direct_leaf(low: &LowFunction) -> bool {
    let f = &low.ssa;
    let [block] = f.blocks.as_slice() else {
        return false;
    };
    if !matches!(block.term, SsaTerm::Return(_)) || block.instrs.len() > 32 {
        return false;
    }
    let consts = lower_rt::const_table(f);
    let elide_reds = elide_entry_reds(f, &consts);
    // Only safepoint positions matter. Rematerialized constants change the
    // roots of a safepoint, not where it is.
    low.safepoints
        .iter()
        .all(|sp| elide_reds && sp.block == 0 && sp.instr == 0)
        && block
            .instrs
            .iter()
            .enumerate()
            .all(|(index, instr)| match instr {
                SsaInstr::RedsCheck { .. } => index == 0 && elide_reds,
                SsaInstr::MakeTuple { .. } | SsaInstr::HeapCheck { .. } => false,
                _ => {
                    lower_rt::alloc_words(f, instr) == 0
                        && lower_rt::instr_side_exit(instr).is_none()
                        && (local_nothrow(f, instr)
                            || matches!(
                                instr,
                                SsaInstr::TupleGet { .. }
                                    | SsaInstr::ConsHead { .. }
                                    | SsaInstr::ConsTail { .. }
                                    | SsaInstr::Prim {
                                        op: PrimOp::TypeTest(_),
                                        ..
                                    }
                            ))
                }
            })
}

/// Propagate local exceptions and possible stack-growth failures to callers.
pub(super) fn nothrow(low: &LowProgram, frames: impl ExactSizeIterator<Item = u32>) -> Vec<bool> {
    let count = low.functions.len();
    assert_eq!(frames.len(), count);
    let indexes: BTreeMap<_, _> = low
        .functions
        .iter()
        .enumerate()
        .map(|(i, function)| (function.ssa.id.0, i))
        .collect();
    let mut callers = vec![Vec::new(); count];
    let mut unsafe_functions = Vec::new();
    for (i, (low, frame)) in low.functions.iter().zip(frames).enumerate() {
        let f = &low.ssa;
        let mut local = frame == 0;
        for block in &f.blocks {
            for instr in &block.instrs {
                if let SsaInstr::CallDirect { callee, .. } = instr {
                    if let Some(&callee) = indexes.get(&callee.0) {
                        callers[callee].push(i);
                    } else {
                        local = false;
                    }
                } else {
                    local &= local_nothrow(f, instr);
                }
            }
            match block.term {
                SsaTerm::Return(_)
                | SsaTerm::Jump { .. }
                | SsaTerm::Branch { .. }
                | SsaTerm::Unreachable => {}
                SsaTerm::TailCallDirect { callee, .. } => {
                    if let Some(&callee) = indexes.get(&callee.0) {
                        callers[callee].push(i);
                    } else {
                        local = false;
                    }
                }
                _ => local = false,
            }
        }
        if !local {
            unsafe_functions.push(i);
        }
    }

    let mut nothrow = vec![true; count];
    while let Some(index) = unsafe_functions.pop() {
        if nothrow[index] {
            nothrow[index] = false;
            unsafe_functions.extend(&callers[index]);
        }
    }
    nothrow
}

#[cfg(test)]
mod tests {
    use super::*;
    use beamc_core::ssa::{CallConv, SsaBlock};

    /// `f(A, B) -> A =:= B` (or `=/=`) on two terms of unknown type, compiled
    /// in both tiers. The word tests of `exact_equality` run before the
    /// runtime call, which only the branch for two boxed terms or two lists
    /// reaches.
    #[test]
    fn exact_equality_tests_the_words_before_calling_the_runtime() {
        let mut atoms: Vec<_> = ssa::WELL_KNOWN_ATOM_NAMES
            .iter()
            .map(|name| (*name).into())
            .collect();
        let module = atoms.len() as u32;
        atoms.extend(["exact".into(), "f".into()]);
        for op in [CmpOp::EqExact, CmpOp::NeExact] {
            let f = LowFunction {
                ssa: SsaFunction {
                    id: FuncId(0),
                    mod_atom: module,
                    fun_atom: module + 1,
                    arity: 2,
                    conv: CallConv::Boxed,
                    param_types: vec![ssa::ValType::Term; 2],
                    ret_types: vec![ssa::ValType::Term],
                    val_types: vec![ssa::ValType::Term; 3],
                    blocks: vec![SsaBlock {
                        id: BlockId(0),
                        params: vec![ValId(0), ValId(1)],
                        instrs: vec![SsaInstr::Prim {
                            dsts: vec![ValId(2)],
                            op: PrimOp::Cmp(op),
                            args: vec![ValId(0), ValId(1)],
                            fail: None,
                        }],
                        term: SsaTerm::Return(vec![ValId(2)]),
                    }],
                },
                safepoints: vec![],
            };
            let program = LowProgram {
                atom_table: atoms.clone(),
                functions: vec![f],
                exports: vec![],
                literals: vec![],
                on_load: vec![],
                records: vec![],
            };
            // The whole inline sequence, up to the runtime call. `None` matches
            // the local index of a `local.get`.
            let get = |n: usize| [Some(0x20), None].repeat(n);
            let mut sequence = get(2);
            // i64.eq; if (result i32); i32.const 1; else
            sequence.extend([0x51, 0x04, I32 as u8, 0x41, 0x01, 0x05].map(Some));
            sequence.extend(get(2));
            // i64.xor; i64.const 3; i64.and; i64.eqz
            sequence.extend([0x85, 0x42, TAG_PRIMARY_MASK as u8, 0x83, 0x50].map(Some));
            sequence.extend(get(1));
            // i64.const 3; i64.and; i64.const 3; i64.ne; i32.and; if (result i32)
            let not_immediate = [
                0x42,
                TAG_PRIMARY_MASK as u8,
                0x83,
                0x42,
                TAG_PRIMARY_IMMED as u8,
                0x52,
                0x71,
                0x04,
                I32 as u8,
            ];
            sequence.extend(not_immediate.map(Some));
            // ctx, lhs, rhs; call
            sequence.extend(get(3));
            sequence.push(Some(0x10));
            // i32.wrap_i64; else; i32.const 0; end; end
            let after_call = [0xa7, 0x05, 0x41, 0x00, 0x0b, 0x0b];
            for (name, tier) in [("direct", Tier::Direct), ("cps", Tier::CpsOnly)] {
                let object = super::super::compile(
                    &program,
                    vec![],
                    &CompileOptions {
                        tier,
                        ..CompileOptions::default()
                    },
                )
                .unwrap();
                let starts: Vec<usize> = object
                    .windows(sequence.len())
                    .enumerate()
                    .filter(|(_, w)| {
                        sequence
                            .iter()
                            .zip(*w)
                            .all(|(p, b)| p.is_none_or(|p| p == *b))
                    })
                    .map(|(at, _)| at)
                    .collect();
                // The module has one comparison, so the sequence occurs once.
                assert_eq!(starts.len(), 1, "{op:?} {name}: {starts:?}");
                // Skip the LEB128 function index of the call.
                let mut at = starts[0] + sequence.len();
                while object[at] & 0x80 != 0 {
                    at += 1;
                }
                at += 1;
                assert_eq!(
                    object[at..at + after_call.len()],
                    after_call,
                    "{op:?} {name}"
                );
            }
        }
    }
}
