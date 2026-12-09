#include "fixture_abi.h"

.text
.tabletype __indirect_function_table, funcref
.section .text.beamc_xret,"",@
.globl beamc_xret
.type beamc_xret,@function
beamc_xret:
    .functype beamc_xret (i32, i32) -> (i32)
    local.get 0
    local.get 1
    local.get 0
    i64.load CTX_OFF_X_REGS
    local.get 1
    i32.load 0
    return_call_indirect __indirect_function_table, (i32, i32, i64) -> (i32)
    end_function

// C's musttail requires equal C signatures. Wasm permits a tail transfer
// from an x-entry to a region with an additional argument.
.section .text.fixture_enter_region,"",@
.globl fixture_enter_region
.type fixture_enter_region,@function
fixture_enter_region:
    .functype fixture_enter_region (i32, i32) -> (i32)
    local.get 0
    local.get 1
    local.get 0
    i64.load CTX_OFF_X_REGS
    local.get 0
    i32.load CTX_OFF_X1
    local.get 0
    i64.const TERM_NIL_ASM
    i64.store CTX_OFF_X_REGS
    local.get 0
    i64.const TERM_NIL_ASM
    i64.store CTX_OFF_X1
    return_call_indirect __indirect_function_table, (i32, i32, i64) -> (i32)
    end_function
