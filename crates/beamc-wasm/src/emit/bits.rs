//! Frame-resident binary match contexts. Offsets stay in their web slots
//! across region transfers, and the collector rebases each live context.

use beamc_core::{
    abi::{
        encode_atom, ATOM_FALSE, ATOM_TRUE, SMALL_SHIFT, SYM_BS_MATCH, SYM_BS_START_MATCH,
        SYM_PRIM, TAG_SMALL, TAG_SMALL_MASK, TERM_THE_NON_VALUE,
    },
    lower_rt::{bs_const_bits, bs_match_code, BSM_GET_TAIL, BS_WEB_NONE},
    mach::prim_branch_only,
    ssa::{
        BlockId, BsKind, PrimOp, ValId, ValType, BS_FLAG_LITTLE, BS_FLAG_NATIVE, BS_FLAG_SIGNED,
    },
    CompileError,
};
use beamc_wasm_abi::{Helper, MATCH_STATE_BASE, MATCH_STATE_END, MATCH_STATE_POSITION};

use super::{error, Check, Emitter, CTX, I32, I64, SP};

impl Emitter<'_, '_> {
    pub(super) fn binary_web(
        &mut self,
        op: &PrimOp,
        dsts: &[ValId],
        args: &[ValId],
        fail: Option<BlockId>,
    ) -> Result<Check, CompileError> {
        if *op == PrimOp::BsStartMatch {
            return Ok(self.binary_start(dsts[0], args[0], fail));
        }
        let web = self.plan.webs.of(args[0]);
        let slot = self.plan.bs_slots[web as usize];
        match op {
            PrimOp::BsGetPosition => {
                self.b.get(SP);
                self.b.load(I64, slot + MATCH_STATE_POSITION);
                self.b.const_i64(u64::from(SMALL_SHIFT));
                self.b.i64_shl();
                self.b.const_i64(TAG_SMALL);
                self.b.i64_or();
                self.put(dsts[0]);
                Ok(Check::None)
            }
            PrimOp::BsSetPosition => {
                self.b.get(SP);
                self.get(args[1]);
                self.b.const_i64(u64::from(SMALL_SHIFT));
                self.b.i64_shr_s();
                self.b.store(I64, slot + MATCH_STATE_POSITION);
                Ok(Check::None)
            }
            PrimOp::BsEnsureAtLeast { bits, unit } => {
                self.binary_remaining(slot);
                self.b.tee(self.i64_temp);
                self.b.const_i64(*bits);
                self.b.i64_ge_u();
                if *unit > 1 {
                    self.b.get(self.i64_temp);
                    self.b.const_i64(*bits);
                    self.b.i64_sub();
                    self.b.const_i64(u64::from(unit - 1));
                    self.b.i64_and();
                    self.b.i64_eqz();
                    self.b.i32_and();
                }
                self.binary_test_result(dsts[0]);
                Ok(Check::None)
            }
            PrimOp::BsEnsureExactly { bits } | PrimOp::BsTestTail { bits } => {
                self.binary_remaining(slot);
                self.b.const_i64(*bits);
                self.b.i64_eq();
                self.binary_test_result(dsts[0]);
                Ok(Check::None)
            }
            PrimOp::BsTestUnit { unit } => {
                self.binary_remaining(slot);
                self.b.const_i64(u64::from(unit - 1));
                self.b.i64_and();
                self.b.i64_eqz();
                self.binary_test_result(dsts[0]);
                Ok(Check::None)
            }
            PrimOp::BsGetTail => {
                self.binary_get(slot, BSM_GET_TAIL, MatchSize::Fixed(0), 0, dsts[0]);
                Ok(Check::Fail(fail))
            }
            PrimOp::BsGet { kind, unit, flags } => {
                let code = bs_match_code(op);
                if code == u32::MAX {
                    return Err(error("invalid binary match operation in inline web"));
                }
                let size = if matches!(kind, BsKind::Utf8 | BsKind::Utf16 | BsKind::Utf32) {
                    MatchSize::Fixed(0)
                } else {
                    self.binary_match_size(op, args, *unit)
                };
                if let MatchSize::Variable { value, unit } = size {
                    self.variable_size_failure(slot, value, unit);
                    self.b.if_result(I32);
                    self.b.const_i32(1);
                    self.b.else_();
                }
                if let (BsKind::Integer, MatchSize::Fixed(bits @ (8 | 16 | 32))) = (kind, size) {
                    if flags & !(BS_FLAG_LITTLE | BS_FLAG_SIGNED | BS_FLAG_NATIVE) == 0 {
                        self.binary_integer_fast(slot, bits, *flags, dsts[0]);
                        self.b.else_(); // else: unaligned or too few bits
                        self.binary_get(slot, code, size, *flags, dsts[0]);
                        self.b.end();
                        return Ok(Check::Fail(fail));
                    }
                }
                self.binary_get(slot, code, size, *flags, dsts[0]);
                if matches!(size, MatchSize::Variable { .. }) {
                    self.b.end();
                }
                Ok(Check::Fail(fail))
            }
            PrimOp::BsSkip { unit, .. } => {
                let size = self.binary_match_size(op, args, *unit);
                match size {
                    MatchSize::Fixed(0) => return Ok(Check::None),
                    MatchSize::Fixed(bits) => {
                        self.binary_remaining(slot);
                        self.b.const_i64(bits);
                        self.b.i64_lt_u();
                        self.binary_position_past_end(slot);
                        self.b.i32_or();
                    }
                    MatchSize::Variable { value, unit } => {
                        self.variable_size_failure(slot, value, unit);
                    }
                }
                self.b.if_result(I32);
                self.b.const_i32(1);
                self.b.else_();
                self.b.get(SP);
                self.b.get(SP);
                self.b.load(I64, slot + MATCH_STATE_POSITION);
                self.emit_match_size(size);
                self.b.i64_add();
                self.b.store(I64, slot + MATCH_STATE_POSITION);
                self.b.const_i32(0);
                self.b.end();
                Ok(Check::Fail(fail))
            }
            _ => Err(error("unexpected primitive in inline binary-match web")),
        }
    }

    fn binary_start(&mut self, dst: ValId, bin: ValId, fail: Option<BlockId>) -> Check {
        if self.plan.webs.of(bin) != BS_WEB_NONE {
            debug_assert_eq!(self.plan.webs.of(bin), self.plan.webs.of(dst));
            return Check::None;
        }
        let slot = self.plan.bs_slots[self.plan.webs.of(dst) as usize];
        let raises = !prim_branch_only(self.f, fail);
        if raises {
            // The fallback needs the original term even if it is dead in SSA.
            // X0 keeps it visible to the collector until the fallback returns.
            let x = self.b.x_address(0);
            self.get(bin);
            self.b.store(I64, x);
        }
        self.save_site();
        let start = self.helper(Helper::BsStartMatch, SYM_BS_START_MATCH, &[I32, I32, I64]);
        self.b.get(CTX);
        self.binary_address(slot);
        self.get(bin);
        self.b.call(start);
        self.after_helper();
        self.b.get(self.result_local);
        self.b.const_i64(encode_atom(ATOM_TRUE));
        self.b.i64_ne();

        if raises {
            // Both start helpers accept bitstrings and runtime match contexts.
            // On rejection, the generic primitive materializes badmatch.
            self.b.if_result(I32);
            let desc = self.global.prims.intern(&PrimOp::BsStartMatch);
            let prim = self.helper(Helper::Prim, SYM_PRIM, &[I32, I64, I64]);
            self.save_site();
            self.b.get(CTX);
            self.b.const_i64(u64::from(desc));
            self.b.const_i64(1);
            self.b.call(prim);
            self.after_helper();
            self.b.const_i32(1);
            self.b.else_();
            self.b.const_i32(0);
            self.b.end();
        }
        Check::Fail(fail)
    }

    fn binary_address(&mut self, slot: u32) {
        self.b.get(SP);
        self.b.const_i32(slot);
        self.b.i32_add();
    }

    fn binary_remaining(&mut self, slot: u32) {
        self.b.get(SP);
        self.b.load(I64, slot + MATCH_STATE_END);
        self.b.get(SP);
        self.b.load(I64, slot + MATCH_STATE_POSITION);
        self.b.i64_sub();
    }

    fn binary_position_past_end(&mut self, slot: u32) {
        self.b.get(SP);
        self.b.load(I64, slot + MATCH_STATE_POSITION);
        self.b.get(SP);
        self.b.load(I64, slot + MATCH_STATE_END);
        self.b.i64_gt_u();
    }

    fn binary_test_result(&mut self, destination: ValId) {
        if self.val(destination) == ValType::Term {
            self.b.set(self.i32_temp);
            self.b.const_i64(encode_atom(ATOM_TRUE));
            self.b.const_i64(encode_atom(ATOM_FALSE));
            self.b.get(self.i32_temp);
            self.b.select();
        }
        self.put(destination);
    }

    fn binary_match_size(&self, op: &PrimOp, args: &[ValId], unit: u32) -> MatchSize {
        let bits = bs_const_bits(self.constant, op, args);
        if bits != u64::MAX {
            MatchSize::Fixed(bits)
        } else {
            debug_assert!(unit.is_power_of_two());
            MatchSize::Variable {
                value: args[1],
                unit,
            }
        }
    }

    fn variable_size_failure(&mut self, slot: u32, value: ValId, unit: u32) {
        self.get(value);
        self.b.const_i64(TAG_SMALL_MASK);
        self.b.i64_and();
        self.b.const_i64(TAG_SMALL);
        self.b.i64_ne();

        // Reject negative sizes and oversized products before multiplying.
        self.get(value);
        self.b.const_i64(u64::from(SMALL_SHIFT));
        self.b.i64_shr_s();
        self.b.tee(self.i64_temp);
        self.binary_remaining(slot);
        self.b.const_i64(u64::from(unit.trailing_zeros()));
        self.b.i64_shr_u();
        self.b.i64_gt_u();
        self.b.i32_or();
        self.binary_position_past_end(slot);
        self.b.i32_or();
    }

    fn emit_match_size(&mut self, size: MatchSize) {
        match size {
            MatchSize::Fixed(bits) => self.b.const_i64(bits),
            MatchSize::Variable { unit, .. } => {
                self.b.get(self.i64_temp);
                self.b.const_i64(u64::from(unit.trailing_zeros()));
                self.b.i64_shl();
            }
        }
    }

    fn binary_integer_fast(&mut self, slot: u32, bits: u64, flags: u32, dst: ValId) {
        self.b.get(SP);
        self.b.load(I64, slot + MATCH_STATE_POSITION);
        self.b.tee(self.i64_temp);
        self.b.const_i64(7);
        self.b.i64_and();
        self.b.i64_eqz();
        self.b.get(SP);
        self.b.load(I64, slot + MATCH_STATE_END);
        self.b.get(self.i64_temp);
        self.b.const_i64(bits);
        self.b.i64_add();
        self.b.tee(self.i64_aux);
        self.b.i64_ge_u();
        self.b.i32_and();
        self.b.get(self.i64_aux);
        self.b.get(self.i64_temp);
        self.b.i64_ge_u(); // i64.ge_u, reject unsigned addition wrap
        self.b.i32_and();
        self.b.if_result(I32);

        self.b.get(SP);
        self.b.load(I32, slot + MATCH_STATE_BASE);
        self.b.get(self.i64_temp);
        self.b.const_i64(3);
        self.b.i64_shr_u();
        self.b.i32_wrap_i64();
        self.b.i32_add();

        let bytes = (bits / 8) as u8;
        let signed = flags & BS_FLAG_SIGNED != 0;
        if bytes == 1 || flags & (BS_FLAG_LITTLE | BS_FLAG_NATIVE) != 0 {
            self.b.i64_load_narrow(bytes, signed, 0);
        } else {
            self.b.tee(self.i32_temp);
            self.b.i64_load8_u(0);
            for offset in 1..bytes {
                self.b.const_i64(8);
                self.b.i64_shl();
                self.b.get(self.i32_temp);
                self.b.i64_load8_u(u32::from(offset));
                self.b.i64_or();
            }
            if signed {
                if bytes == 2 {
                    self.b.i64_extend16_s();
                } else {
                    self.b.i64_extend32_s();
                }
            }
        }
        self.tag_small();
        self.put(dst);
        self.b.get(SP);
        self.b.get(self.i64_aux);
        self.b.store(I64, slot + MATCH_STATE_POSITION);
        self.b.const_i32(0); // success
    }

    fn binary_get(&mut self, slot: u32, op: u32, size: MatchSize, flags: u32, destination: ValId) {
        self.save_site();
        let tail = op == BSM_GET_TAIL;
        if tail {
            // The helper advances to the end. Keep the previous position on
            // the Wasm operand stack while it computes the suffix.
            self.b.get(SP);
            self.b.get(SP);
            self.b.load(I64, slot + MATCH_STATE_POSITION);
        }
        let get = self.helper(Helper::BsMatch, SYM_BS_MATCH, &[I32, I32, I32, I64, I32]);
        self.b.get(CTX);
        self.binary_address(slot);
        self.b.const_i32(op);
        self.emit_match_size(size);
        self.b.const_i32(flags);
        self.b.call(get);
        self.after_helper();
        if tail {
            self.b.store(I64, slot + MATCH_STATE_POSITION);
        }
        self.b.get(self.result_local);
        self.put(destination);
        self.b.get(self.result_local);
        self.b.const_i64(TERM_THE_NON_VALUE);
        self.b.i64_eq();
    }
}

#[derive(Clone, Copy)]
enum MatchSize {
    Fixed(u64),
    Variable { value: ValId, unit: u32 },
}
