/* Stand-in for the `beamrt` C ABI used by the beamc end-to-end harnesses. Include once. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef uint64_t Eterm;

typedef struct ProcessCtx {
    uint64_t *heap_top;
    uint64_t *heap_limit;
    uint64_t *stack_limit;
    uint8_t *sched_os_sp;
    int64_t reds_left;
    uint64_t pid;
    uint64_t exc_class;
    uint64_t exc_reason;
    uint64_t exc_trace;
    uint8_t *catch_sp;
    uintptr_t saved_pc;
    uintptr_t saved_sp;
    uint8_t *scheduler_ptr;
    uint64_t x_regs[16];
    uint64_t *x_extra; /* x16..x255 (F2) */
} ProcessCtx;

_Static_assert(offsetof(ProcessCtx, heap_limit) == 0x08, "abi");
_Static_assert(offsetof(ProcessCtx, stack_limit) == 0x10, "abi");
_Static_assert(offsetof(ProcessCtx, sched_os_sp) == 0x18, "abi");
_Static_assert(offsetof(ProcessCtx, reds_left) == 0x20, "abi");
_Static_assert(offsetof(ProcessCtx, exc_class) == 0x30, "abi");
_Static_assert(offsetof(ProcessCtx, exc_reason) == 0x38, "abi");
_Static_assert(offsetof(ProcessCtx, saved_pc) == 0x50, "abi");
_Static_assert(offsetof(ProcessCtx, saved_sp) == 0x58, "abi");
_Static_assert(offsetof(ProcessCtx, x_regs) == 0x68, "abi");
_Static_assert(offsetof(ProcessCtx, x_extra) == 0xE8, "abi");
_Static_assert(sizeof(ProcessCtx) == 0xF0, "abi");

#define NONV ((Eterm)0x13)
#define NIL ((Eterm)0x1B)
#define SMALL(v) ((((uint64_t)(int64_t)(v)) << 4) | 0xF)
#define UNSMALL(t) (((int64_t)(t)) >> 4)
#define ISSMALL(t) ((((t)) & 0xF) == 0xF)
#define ATOM(i) ((((uint64_t)(i)) << 6) | 0xB)
#define SMALL_MIN (-(1LL << 59))
#define SMALL_MAX ((1LL << 59) - 1)

static long yields, gcs, grows, bifs, raises, applies, sends, sm_found, sm_missing, roots_ok, roots_bad;
static ProcessCtx ctx;
static uint8_t *os_stack;

extern const uint8_t beamc_code_start[];
extern const uint8_t beamc_stackmap_table[];
extern const uint8_t beamc_pcln_table[];
extern const uint8_t beamc_export_table[];

static uint32_t rd32(const uint8_t *p) { uint32_t v; memcpy(&v, p, 4); return v; }
static uint16_t rd16(const uint8_t *p) { uint16_t v; memcpy(&v, p, 2); return v; }

void beamrt_yield(ProcessCtx *c) {
    yields++;
    c->reds_left = 4000;
}

/* "GC": validate the StackMap entry for the safepoint pc, check every root slot holds a valid
 * tagged term (list pointer or NIL in the tests that allocate), then hand out a fresh chunk. */
void beamrt_gc_alloc(ProcessCtx *c, uint64_t words) {
    gcs++;
    uint32_t pc = (uint32_t)(c->saved_pc - (uintptr_t)beamc_code_start);
    uint32_t n = rd32(beamc_stackmap_table);
    const uint8_t *ents = beamc_stackmap_table + 8;
    const uint8_t *roots = ents + 16 * (size_t)n;
    int found = 0;
    for (uint32_t i = 0; i < n; i++) {
        if (rd32(ents + 16 * i) != pc) continue;
        found = 1;
        uint16_t nr = rd16(ents + 16 * i + 6);
        uint32_t first = rd32(ents + 16 * i + 8);
        for (uint32_t r = 0; r < nr; r++) {
            const uint8_t *rt = roots + 4 * (size_t)(first + r);
            int16_t slot = (int16_t)rd16(rt + 2);
            if (rt[0] != 1 /* StackSlot */) { roots_bad++; continue; }
            Eterm v;
            memcpy(&v, (const uint8_t *)c->saved_sp + slot, 8);
            if ((v & 3) == 1 || v == NIL || (v & 3) == 2 || ISSMALL(v)) roots_ok++;
            else roots_bad++;
        }
    }
    if (found) sm_found++; else sm_missing++;
    size_t sz = (size_t)words + 64;
    uint64_t *chunk = malloc(sz * 8);
    c->heap_top = chunk;
    c->heap_limit = chunk + sz;
}

void beamrt_grow_stack(ProcessCtx *c, uint64_t bytes) {
    (void)bytes;
    grows++;
    c->stack_limit = 0;
}

void beamrt_raise(ProcessCtx *c, uint64_t cls, Eterm reason) {
    raises++;
    c->exc_class = cls;
    c->exc_reason = reason;
}

static Eterm badarith(ProcessCtx *c) {
    c->exc_class = 2;
    c->exc_reason = ATOM(6);
    return NONV;
}

static Eterm arith(ProcessCtx *c, Eterm a, Eterm b, int op) {
    bifs++;
    if (!ISSMALL(a) || !ISSMALL(b)) return badarith(c);
    __int128 x = UNSMALL(a), y = UNSMALL(b), r;
    switch (op) {
    case 0: r = x + y; break;
    case 1: r = x - y; break;
    case 2: r = x * y; break;
    case 3: if (y == 0) return badarith(c); r = x / y; break;
    default: if (y == 0) return badarith(c); r = x % y; break;
    }
    if (r < SMALL_MIN || r > SMALL_MAX) return badarith(c); /* no bignums in the stub runtime */
    return SMALL((int64_t)r);
}

Eterm beamrt_bif_add(ProcessCtx *c, Eterm a, Eterm b) { return arith(c, a, b, 0); }
Eterm beamrt_bif_sub(ProcessCtx *c, Eterm a, Eterm b) { return arith(c, a, b, 1); }
Eterm beamrt_bif_mul(ProcessCtx *c, Eterm a, Eterm b) { return arith(c, a, b, 2); }
Eterm beamrt_bif_int_div(ProcessCtx *c, Eterm a, Eterm b) { return arith(c, a, b, 3); }
Eterm beamrt_bif_rem(ProcessCtx *c, Eterm a, Eterm b) { return arith(c, a, b, 4); }

int64_t beamrt_bif_cmp(ProcessCtx *c, Eterm a, Eterm b, uint64_t exact) {
    (void)c;
    (void)exact;
    bifs++;
    int64_t x = (int64_t)a, y = (int64_t)b;
    return x < y ? -1 : (x > y ? 1 : 0);
}

extern void beamc_xret(void);

/* Dynamic-call resolver: erlang:plus3/3 is "executed" here (result in x_regs[0]) and the
 * generated `beamc_xret` stub returns it; anything else raises undef. */
uintptr_t beamrt_apply_mfa(ProcessCtx *c, Eterm m, Eterm f, uint64_t arity) {
    applies++;
    if (m != ATOM(24) || f != ATOM(25) || arity != 3) {
        c->exc_class = 2;
        c->exc_reason = ATOM(11); /* undef */
        return 0;
    }
    int64_t s = 0;
    for (uint64_t i = 0; i < arity; i++) s += UNSMALL(c->x_regs[i]);
    c->x_regs[0] = SMALL(s);
    return (uintptr_t)&beamc_xret;
}

uintptr_t beamrt_apply_fun(ProcessCtx *c, Eterm fun, uint64_t arity) {
    (void)fun; (void)arity;
    c->exc_class = 2;
    c->exc_reason = ATOM(13); /* badfun */
    return 0;
}

Eterm beamrt_make_fun(ProcessCtx *c, uintptr_t xentry, uint64_t user_arity, uint64_t nfree) {
    (void)xentry; (void)user_arity; (void)nfree;
    c->exc_class = 2;
    c->exc_reason = ATOM(17); /* system_limit: closures need the real runtime */
    return NONV;
}

/* Generic primitive helper: decodes the descriptor opcode from `beamc_prim_table`. */
extern const uint8_t beamc_prim_table[];
static long prims;
uint64_t beamrt_prim(ProcessCtx *c, uint64_t desc, uint64_t nargs) {
    (void)nargs;
    prims++;
    uint32_t opcode = rd32(beamc_prim_table + 8 + 16 * desc);
    switch (opcode) {
    case 18: /* GetException */
        c->x_regs[0] = c->exc_class == 1 ? ATOM(22) : (c->exc_class == 3 ? ATOM(21) : ATOM(3));
        c->x_regs[1] = c->exc_reason;
        c->x_regs[2] = NIL;
        c->exc_class = 0;
        return 1;
    case 19: /* CatchValue (throw: the reason itself) */
        c->x_regs[0] = c->exc_reason;
        c->exc_class = 0;
        return 1;
    default:
        c->exc_class = 2;
        c->exc_reason = ATOM(5); /* badarg */
        return 0;
    }
}

static Eterm mbox[64];
static int mscan, mtail;
Eterm beamrt_send(ProcessCtx *c, Eterm pid, Eterm msg, uint64_t move_unique) {
    (void)c; (void)pid; (void)move_unique;
    sends++;
    mbox[mtail++] = msg;
    return msg;
}
Eterm beamrt_recv_peek(ProcessCtx *c) { (void)c; return mscan < mtail ? mbox[mscan] : NONV; }
uint64_t beamrt_recv_next(ProcessCtx *c) {
    (void)c;
    if (mscan < mtail) mscan++;
    return 0;
}
uint64_t beamrt_recv_wait(ProcessCtx *c, Eterm timeout) { (void)c; (void)timeout; return 1; }
void beamrt_recv_remove(ProcessCtx *c) {
    (void)c;
    if (mscan < mtail) {
        --mtail;
        memmove(&mbox[mscan], &mbox[mscan + 1], (size_t)(mtail - mscan) * sizeof mbox[0]);
    }
    mscan = 0;
}

#include "beamrt_test_thunks.h"
#undef BEAMRT_TEST_THUNK
#undef BEAMRT_TEST_SYMBOL

static void reset(size_t heap_words) {
    memset(&ctx, 0, sizeof ctx);
    uint64_t *heap = malloc(heap_words * 8);
    ctx.heap_top = heap;
    ctx.heap_limit = heap + heap_words;
    ctx.reds_left = 4000;
    ctx.sched_os_sp = os_stack + (1 << 20);
    ctx.stack_limit = 0;
    yields = gcs = grows = bifs = raises = applies = sends = 0;
    sm_found = sm_missing = roots_ok = roots_bad = 0;
    mscan = mtail = 0;
    prims = 0;
}

