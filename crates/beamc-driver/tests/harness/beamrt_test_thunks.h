#ifndef BEAMRT_TEST_THUNKS_H
#define BEAMRT_TEST_THUNKS_H

/* Test-only stack adapters. The harnesses implement the C helpers and measure
 * calls, assert precise StackMap entries and simulate heap and reduction limits. */
_Static_assert(offsetof(ProcessCtx, heap_top) == 0x00, "abi");
_Static_assert(offsetof(ProcessCtx, sched_os_sp) == 0x18, "abi");
_Static_assert(offsetof(ProcessCtx, reds_left) == 0x20, "abi");
_Static_assert(offsetof(ProcessCtx, saved_pc) == 0x50, "abi");
_Static_assert(offsetof(ProcessCtx, saved_sp) == 0x58, "abi");

#if defined(__x86_64__) && defined(__linux__)
/* Model the compiled thunk ABI while leaving the C helper counters and GC
 * assertions in place. The static assertions above pin these offsets. */
#define BEAMRT_TEST_THUNK(helper) \
    __asm__(".text\n" \
            ".globl " #helper "_thunk\n" \
            #helper "_thunk:\n" \
            "popq %r11\n" \
            "movq %r11, 0x50(%r15)\n" \
            "movq %rsp, 0x58(%r15)\n" \
            "movq %r13, 0x00(%r15)\n" \
            "movq %r14, 0x20(%r15)\n" \
            "movq 0x18(%r15), %rsp\n" \
            "andq $-16, %rsp\n" \
            "movq %r15, %rdi\n" \
            "call " #helper "\n" \
            "jmp .Lbeamrt_test_return\n");

__asm__(".text\n"
        ".Lbeamrt_test_return:\n"
        "movq 0x58(%r15), %rsp\n"
        "movq 0x00(%r15), %r13\n"
        "movq 0x20(%r15), %r14\n"
        "pushq 0x50(%r15)\n"
        "ret\n"
        "ud2\n");

/* The harness installs a 16-byte aligned OS stack top. Preserve every
 * argument register because the prologue resumes before assigning them. */
__asm__(".text\n"
        ".globl beamrt_grow_stack_thunk\n"
        "beamrt_grow_stack_thunk:\n"
        "popq %r11\n"
        "movq %rsp, 0x58(%r15)\n"
        "movq 0x18(%r15), %rsp\n"
        "pushq %rdi\n"
        "pushq %rsi\n"
        "pushq %rdx\n"
        "pushq %rcx\n"
        "pushq %r8\n"
        "pushq %r9\n"
        "pushq %r11\n"
        "subq $8, %rsp\n"
        "movq %r15, %rdi\n"
        "movq %r10, %rsi\n"
        "call beamrt_grow_stack\n"
        "addq $8, %rsp\n"
        "popq %r11\n"
        "popq %r9\n"
        "popq %r8\n"
        "popq %rcx\n"
        "popq %rdx\n"
        "popq %rsi\n"
        "popq %rdi\n"
        "movq 0x58(%r15), %rsp\n"
        "pushq %r11\n"
        "ret\n"
        "ud2\n");

__asm__(".text\n"
        ".globl beamrt_apply_mfa_packed_thunk\n"
        "beamrt_apply_mfa_packed_thunk:\n"
        "movq %rsi, %rcx\n"
        "shrq $32, %rcx\n"
        "movl %esi, %edx\n"
        "shrl $16, %edx\n"
        "shlq $6, %rdx\n"
        "orq $0x0B, %rdx\n"
        "movzwl %si, %esi\n"
        "shlq $6, %rsi\n"
        "orq $0x0B, %rsi\n"
        "jmp beamrt_apply_mfa_thunk\n");
#elif defined(__aarch64__)
#if defined(__APPLE__)
#define BEAMRT_TEST_SYMBOL(name) "_" #name
#else
#define BEAMRT_TEST_SYMBOL(name) #name
#endif
#define BEAMRT_TEST_THUNK(helper) \
    __asm__(".text\n" \
            ".p2align 2\n" \
            ".globl " BEAMRT_TEST_SYMBOL(helper) "_thunk\n" \
            BEAMRT_TEST_SYMBOL(helper) "_thunk:\n" \
            "str x30, [x28, #0x50]\n" \
            "mov x9, sp\n" \
            "str x9, [x28, #0x58]\n" \
            "str x26, [x28, #0x00]\n" \
            "str x27, [x28, #0x20]\n" \
            "ldr x9, [x28, #0x18]\n" \
            "mov sp, x9\n" \
            "mov x0, x28\n" \
            "bl " BEAMRT_TEST_SYMBOL(helper) "\n" \
            "b Lbeamrt_test_return\n");

__asm__(".text\n"
        "Lbeamrt_test_return:\n"
        "ldr x9, [x28, #0x58]\n"
        "mov sp, x9\n"
        "ldr x26, [x28, #0x00]\n"
        "ldr x27, [x28, #0x20]\n"
        "ldr x30, [x28, #0x50]\n"
        "ret\n"
        "brk #0\n");

__asm__(".text\n"
        ".globl " BEAMRT_TEST_SYMBOL(beamrt_grow_stack_thunk) "\n"
        BEAMRT_TEST_SYMBOL(beamrt_grow_stack_thunk) ":\n"
        "mov x11, sp\n"
        "str x11, [x28, #0x58]\n"
        "ldr x11, [x28, #0x18]\n"
        "mov sp, x11\n"
        "stp x0, x1, [sp, #-80]!\n"
        "stp x2, x3, [sp, #16]\n"
        "stp x4, x5, [sp, #32]\n"
        "stp x6, x7, [sp, #48]\n"
        "stp x30, x10, [sp, #64]\n"
        "mov x0, x28\n"
        "mov x1, x9\n"
        "bl " BEAMRT_TEST_SYMBOL(beamrt_grow_stack) "\n"
        "ldp x17, x30, [sp, #64]\n"
        "ldp x6, x7, [sp, #48]\n"
        "ldp x4, x5, [sp, #32]\n"
        "ldp x2, x3, [sp, #16]\n"
        "ldp x0, x1, [sp], #80\n"
        "ldr x11, [x28, #0x58]\n"
        "mov sp, x11\n"
        "br x17\n"
        "brk #0\n");

__asm__(".text\n"
        ".p2align 2\n"
        ".globl " BEAMRT_TEST_SYMBOL(beamrt_apply_mfa_packed_thunk) "\n"
        BEAMRT_TEST_SYMBOL(beamrt_apply_mfa_packed_thunk) ":\n"
        "lsr x3, x1, #32\n"
        "ubfx x2, x1, #16, #16\n"
        "and x1, x1, #0xFFFF\n"
        "mov x9, #0x0B\n"
        "add x2, x9, x2, lsl #6\n"
        "add x1, x9, x1, lsl #6\n"
        "b " BEAMRT_TEST_SYMBOL(beamrt_apply_mfa_thunk) "\n");
#endif

#ifdef BEAMRT_TEST_THUNK
BEAMRT_TEST_THUNK(beamrt_yield)
BEAMRT_TEST_THUNK(beamrt_gc_alloc)
BEAMRT_TEST_THUNK(beamrt_raise)
BEAMRT_TEST_THUNK(beamrt_bif_add)
BEAMRT_TEST_THUNK(beamrt_bif_sub)
BEAMRT_TEST_THUNK(beamrt_bif_mul)
BEAMRT_TEST_THUNK(beamrt_bif_int_div)
BEAMRT_TEST_THUNK(beamrt_bif_rem)
BEAMRT_TEST_THUNK(beamrt_bif_cmp)
BEAMRT_TEST_THUNK(beamrt_apply_mfa)
BEAMRT_TEST_THUNK(beamrt_apply_fun)
BEAMRT_TEST_THUNK(beamrt_make_fun)
BEAMRT_TEST_THUNK(beamrt_prim)
BEAMRT_TEST_THUNK(beamrt_send)
BEAMRT_TEST_THUNK(beamrt_recv_peek)
BEAMRT_TEST_THUNK(beamrt_recv_next)
BEAMRT_TEST_THUNK(beamrt_recv_wait)
BEAMRT_TEST_THUNK(beamrt_recv_remove)
#endif

#endif
