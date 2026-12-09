//! Frame-resident binary match contexts. Offsets stay in their web slots
//! across region transfers, and the collector rebases each live context.

use beamc_core::{
    abi::{
        encode_atom, ATOM_FALSE, ATOM_TRUE, SMALL_SHIFT, SYM_BS_MATCH, SYM_BS_START_MATCH,
        SYM_PRIM, TAG_SMALL, TAG_SMALL_MASK, TERM_THE_NON_VALUE,
    },
    lower_rt::{bs_const_bits, bs_match_code, BSM_GET_TAIL, BS_WEB_NONE},
    ssa::{BlockId, BsKind, PrimOp, ValId, ValType},
    CompileError,
};
use beamc_wasm_abi::{Helper, MATCH_STATE_END, MATCH_STATE_POSITION};

use super::{error, ops::prim_branch_only, Check, Emitter, CTX, I32, I64, SP};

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
                self.b.byte(0x86); // i64.shl
                self.b.const_i64(TAG_SMALL);
                self.b.byte(0x84); // i64.or
                self.put(dsts[0]);
                Ok(Check::None)
            }
            PrimOp::BsSetPosition => {
                self.b.get(SP);
                self.get(args[1]);
                self.b.const_i64(u64::from(SMALL_SHIFT));
                self.b.byte(0x87); // i64.shr_s
                self.b.store(I64, slot + MATCH_STATE_POSITION);
                Ok(Check::None)
            }
            PrimOp::BsEnsureAtLeast { bits, unit } => {
                self.binary_remaining(slot);
                self.b.tee(self.i64_temp);
                self.b.const_i64(*bits);
                self.b.byte(0x5a); // i64.ge_u
                if *unit > 1 {
                    self.b.get(self.i64_temp);
                    self.b.const_i64(*bits);
                    self.b.byte(0x7d); // i64.sub
                    self.b.const_i64(u64::from(unit - 1));
                    self.b.byte(0x83); // i64.and
                    self.b.byte(0x50); // i64.eqz
                    self.b.byte(0x71); // i32.and
                }
                self.binary_test_result(dsts[0]);
                Ok(Check::None)
            }
            PrimOp::BsEnsureExactly { bits } | PrimOp::BsTestTail { bits } => {
                self.binary_remaining(slot);
                self.b.const_i64(*bits);
                self.b.byte(0x51); // i64.eq
                self.binary_test_result(dsts[0]);
                Ok(Check::None)
            }
            PrimOp::BsTestUnit { unit } => {
                self.binary_remaining(slot);
                self.b.const_i64(u64::from(unit - 1));
                self.b.byte(0x83); // i64.and
                self.b.byte(0x50); // i64.eqz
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
                    self.b.raw(&[0x04, I32 as u8]); // if (result i32)
                    self.b.const_i32(1);
                    self.b.byte(0x05); // else
                }
                self.binary_get(slot, code, size, *flags, dsts[0]);
                if matches!(size, MatchSize::Variable { .. }) {
                    self.b.byte(0x0b); // end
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
                        self.b.byte(0x54); // i64.lt_u
                        self.binary_position_past_end(slot);
                        self.b.byte(0x72); // i32.or
                    }
                    MatchSize::Variable { value, unit } => {
                        self.variable_size_failure(slot, value, unit);
                    }
                }
                self.b.raw(&[0x04, I32 as u8]); // if (result i32)
                self.b.const_i32(1);
                self.b.byte(0x05); // else
                self.b.get(SP);
                self.b.get(SP);
                self.b.load(I64, slot + MATCH_STATE_POSITION);
                self.emit_match_size(size);
                self.b.byte(0x7c); // i64.add
                self.b.store(I64, slot + MATCH_STATE_POSITION);
                self.b.const_i32(0);
                self.b.byte(0x0b); // end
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
        self.b.byte(0x52); // i64.ne

        if raises {
            // Both start helpers accept bitstrings and runtime match contexts.
            // On rejection, the generic primitive materializes badmatch.
            self.b.raw(&[0x04, I32 as u8]); // if (result i32)
            let desc = self.global.prims.intern(&PrimOp::BsStartMatch);
            let prim = self.helper(Helper::Prim, SYM_PRIM, &[I32, I64, I64]);
            self.save_site();
            self.b.get(CTX);
            self.b.const_i64(u64::from(desc));
            self.b.const_i64(1);
            self.b.call(prim);
            self.after_helper();
            self.b.const_i32(1);
            self.b.byte(0x05); // else
            self.b.const_i32(0);
            self.b.byte(0x0b); // end
        }
        Check::Fail(fail)
    }

    fn binary_address(&mut self, slot: u32) {
        self.b.get(SP);
        self.b.const_i32(slot);
        self.b.byte(0x6a); // i32.add
    }

    fn binary_remaining(&mut self, slot: u32) {
        self.b.get(SP);
        self.b.load(I64, slot + MATCH_STATE_END);
        self.b.get(SP);
        self.b.load(I64, slot + MATCH_STATE_POSITION);
        self.b.byte(0x7d); // i64.sub
    }

    fn binary_position_past_end(&mut self, slot: u32) {
        self.b.get(SP);
        self.b.load(I64, slot + MATCH_STATE_POSITION);
        self.b.get(SP);
        self.b.load(I64, slot + MATCH_STATE_END);
        self.b.byte(0x56); // i64.gt_u
    }

    fn binary_test_result(&mut self, destination: ValId) {
        if self.val(destination) == ValType::Term {
            self.b.set(self.i32_temp);
            self.b.const_i64(encode_atom(ATOM_TRUE));
            self.b.const_i64(encode_atom(ATOM_FALSE));
            self.b.get(self.i32_temp);
            self.b.byte(0x1b); // select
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
        self.b.byte(0x83); // i64.and
        self.b.const_i64(TAG_SMALL);
        self.b.byte(0x52); // i64.ne

        // Reject negative sizes and oversized products before multiplying.
        self.get(value);
        self.b.const_i64(u64::from(SMALL_SHIFT));
        self.b.byte(0x87); // i64.shr_s
        self.b.tee(self.i64_temp);
        self.binary_remaining(slot);
        self.b.const_i64(u64::from(unit.trailing_zeros()));
        self.b.byte(0x88); // i64.shr_u
        self.b.byte(0x56); // i64.gt_u
        self.b.byte(0x72); // i32.or
        self.binary_position_past_end(slot);
        self.b.byte(0x72); // i32.or
    }

    fn emit_match_size(&mut self, size: MatchSize) {
        match size {
            MatchSize::Fixed(bits) => self.b.const_i64(bits),
            MatchSize::Variable { unit, .. } => {
                self.b.get(self.i64_temp);
                self.b.const_i64(u64::from(unit.trailing_zeros()));
                self.b.byte(0x86); // i64.shl
            }
        }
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
        self.b.byte(0x51); // i64.eq
    }
}

#[derive(Clone, Copy)]
enum MatchSize {
    Fixed(u64),
    Variable { value: ValId, unit: u32 },
}
