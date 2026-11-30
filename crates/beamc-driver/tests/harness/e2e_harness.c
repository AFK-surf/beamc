/* End-to-end harness for beamc-generated native code (Linux x86-64 / Linux AArch64 / macOS arm64).
 *
 * Provides a minimal stand-in for the `beamrt` C ABI (yield, gc_alloc, grow_stack, raise,
 * BIF slow paths, apply, mailbox) that records what the compiled code asked for, then calls the
 * exported `beamc_cabi__bt__*` entry wrappers and prints `key=value` lines that the Rust test
 * (crates/beamc-driver/tests/backend_tests.rs) asserts on.
 */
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
_Static_assert(sizeof(ProcessCtx) == 0xE8, "abi");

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

int64_t beamrt_bif_cmp(ProcessCtx *c, Eterm a, Eterm b) {
    (void)c;
    bifs++;
    int64_t x = (int64_t)a, y = (int64_t)b;
    return x < y ? -1 : (x > y ? 1 : 0);
}

/* erlang:plus3/3 stand-in: sum of the smalls passed in x_regs. */
Eterm beamrt_apply_mfa(ProcessCtx *c, Eterm m, Eterm f, uint64_t arity) {
    applies++;
    if (m != ATOM(24) || f != ATOM(25) || arity != 3) return badarith(c);
    int64_t s = 0;
    for (uint64_t i = 0; i < arity; i++) s += UNSMALL(c->x_regs[i]);
    return SMALL(s);
}

static Eterm mbox[64];
static int mhead, mtail;
Eterm beamrt_send(ProcessCtx *c, Eterm pid, Eterm msg, uint64_t move_unique) {
    (void)c; (void)pid; (void)move_unique;
    sends++;
    mbox[mtail++] = msg;
    return msg;
}
Eterm beamrt_recv_peek(ProcessCtx *c) { (void)c; return mhead < mtail ? mbox[mhead] : NONV; }
uint64_t beamrt_recv_wait(ProcessCtx *c, Eterm timeout) { (void)c; (void)timeout; return 1; }
void beamrt_recv_remove(ProcessCtx *c) { (void)c; if (mhead < mtail) mhead++; }

/* Compiled entry points (C ABI wrappers generated by beamc). */
extern Eterm beamc_cabi__bt__add__2(ProcessCtx *, Eterm, Eterm);
extern Eterm beamc_cabi__bt__fib__1(ProcessCtx *, Eterm);
extern Eterm beamc_cabi__bt__sumloop__2(ProcessCtx *, Eterm, Eterm);
extern Eterm beamc_cabi__bt__sumloopterm__2(ProcessCtx *, Eterm, Eterm);
extern Eterm beamc_cabi__bt__makepair__2(ProcessCtx *, Eterm, Eterm);
extern Eterm beamc_cabi__bt__pairsum__2(ProcessCtx *, Eterm, Eterm);
extern int64_t beamc_cabi__bt__divmod__2(ProcessCtx *, int64_t, int64_t);
extern Eterm beamc_cabi__bt__divmodt__2(ProcessCtx *, Eterm, Eterm);
extern Eterm beamc_cabi__bt__raiser__1(ProcessCtx *, Eterm);
extern Eterm beamc_cabi__bt__catcher__1(ProcessCtx *, Eterm);
extern Eterm beamc_cabi__bt__callsum8__1(ProcessCtx *, Eterm);
extern Eterm beamc_cabi__bt__buildlist__1(ProcessCtx *, Eterm);
extern Eterm beamc_cabi__bt__listsum__1(ProcessCtx *, Eterm);
extern Eterm beamc_cabi__bt__safediv__2(ProcessCtx *, Eterm, Eterm);
extern Eterm beamc_cabi__bt__apply3__1(ProcessCtx *, Eterm);
extern Eterm beamc_cabi__bt__drain__1(ProcessCtx *, Eterm);
extern Eterm beamc_cabi__bt__mul__2(ProcessCtx *, Eterm, Eterm);
extern Eterm beamc_cabi__bt__bigbox__1(ProcessCtx *, int64_t);
extern Eterm beamc_cabi__bt__lt__2(ProcessCtx *, Eterm, Eterm);
extern Eterm beamc_cabi__bt__eq__2(ProcessCtx *, Eterm, Eterm);
extern Eterm beamc_cabi__bt__facttail__2(ProcessCtx *, Eterm, Eterm);
extern Eterm beamc_cabi__bt__spin__1(ProcessCtx *, Eterm);
extern Eterm beamc_cabi__bt__sendrecv__1(ProcessCtx *, Eterm);
extern Eterm beamc_cabi__bt__countlt__3(ProcessCtx *, Eterm, Eterm, Eterm);
extern Eterm beamc_cabi__bt__eqloop__3(ProcessCtx *, Eterm, Eterm, Eterm);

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
    mhead = mtail = 0;
}

#define OUT(k, v) printf("%s=%lld\n", (k), (long long)(v))
#define OUTX(k, v) printf("%s=0x%llx\n", (k), (unsigned long long)(v))

static double now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

__attribute__((noinline)) static int64_t c_fib(int64_t n) { return n < 2 ? n : c_fib(n - 1) + c_fib(n - 2); }
__attribute__((noinline)) static int64_t c_sum(int64_t n) {
    int64_t s = 0;
    for (volatile int64_t i = n; i > 0; i--) s += i;
    return s;
}

int main(void) {
    os_stack = aligned_alloc(16, 1 << 20);
    Eterm r;

    reset(1 << 16);
    r = beamc_cabi__bt__add__2(&ctx, SMALL(40), SMALL(2));
    OUT("add", UNSMALL(r));
    OUT("add_bifs", bifs);
    r = beamc_cabi__bt__add__2(&ctx, SMALL(SMALL_MAX), SMALL(1));
    OUT("add_overflow_is_nonvalue", r == NONV);
    OUT("add_overflow_exc", ctx.exc_class);
    OUT("add_overflow_bifs", bifs);

    reset(1 << 16);
    r = beamc_cabi__bt__fib__1(&ctx, SMALL(30));
    OUT("fib30", UNSMALL(r));
    OUT("fib30_yields", yields);

    reset(1 << 16);
    r = beamc_cabi__bt__sumloop__2(&ctx, SMALL(1000000), SMALL(0));
    OUT("sumloop", UNSMALL(r));
    OUT("sumloop_yields", yields);

    reset(1 << 16);
    r = beamc_cabi__bt__sumloopterm__2(&ctx, SMALL(1000000), SMALL(0));
    OUT("sumloopterm", UNSMALL(r));
    OUT("sumloopterm_yields", yields);
    OUT("sumloopterm_bifs", bifs);

    reset(1 << 16);
    r = beamc_cabi__bt__makepair__2(&ctx, SMALL(1), SMALL(2));
    OUT("pair_tag", r & 3);
    OUTX("pair_header", ((uint64_t *)(r - 2))[0]);
    OUT("pair_e0", UNSMALL(((uint64_t *)(r - 2))[1]));
    OUT("pair_e1", UNSMALL(((uint64_t *)(r - 2))[2]));
    OUT("pair_heap_words", ctx.heap_top - (uint64_t *)(r - 2));
    r = beamc_cabi__bt__pairsum__2(&ctx, SMALL(20), SMALL(22));
    OUT("pairsum", UNSMALL(r));

    reset(1 << 16);
    int64_t q = beamc_cabi__bt__divmod__2(&ctx, 17, 5);
    OUT("divmod_q", q);
    OUT("divmod_r", (int64_t)ctx.x_regs[1]);
    q = beamc_cabi__bt__divmod__2(&ctx, -17, 5);
    OUT("divmod_neg_q", q);
    OUT("divmod_neg_r", (int64_t)ctx.x_regs[1]);
    q = beamc_cabi__bt__divmod__2(&ctx, 1, 0);
    OUT("divmod_zero_exc", ctx.exc_class);
    ctx.exc_class = 0;
    r = beamc_cabi__bt__divmodt__2(&ctx, SMALL(100), SMALL(7));
    OUT("divmodt_q", UNSMALL(((uint64_t *)(r - 2))[1]));
    OUT("divmodt_r", UNSMALL(((uint64_t *)(r - 2))[2]));
    r = beamc_cabi__bt__divmodt__2(&ctx, SMALL(1), SMALL(0));
    OUT("divmodt_zero_nonvalue", r == NONV);
    OUT("divmodt_zero_exc", ctx.exc_class);
    OUTX("divmodt_zero_reason", ctx.exc_reason);

    reset(1 << 16);
    r = beamc_cabi__bt__raiser__1(&ctx, SMALL(9));
    OUT("raiser_nonvalue", r == NONV);
    OUT("raiser_class", ctx.exc_class);
    OUT("raiser_reason", UNSMALL(ctx.exc_reason));
    reset(1 << 16);
    r = beamc_cabi__bt__catcher__1(&ctx, SMALL(9));
    OUTX("catcher", r);
    OUT("catcher_exc_cleared", ctx.exc_class == 0);

    reset(1 << 16);
    r = beamc_cabi__bt__callsum8__1(&ctx, SMALL(100));
    OUT("callsum8", UNSMALL(r));

    reset(64);
    r = beamc_cabi__bt__buildlist__1(&ctx, SMALL(1000));
    OUT("buildlist_tag", r & 3);
    OUT("buildlist_gcs", gcs);
    OUT("buildlist_sm_found", sm_found);
    OUT("buildlist_sm_missing", sm_missing);
    OUT("buildlist_roots_ok", roots_ok);
    OUT("buildlist_roots_bad", roots_bad);
    r = beamc_cabi__bt__listsum__1(&ctx, r);
    OUT("listsum", UNSMALL(r));

    reset(1 << 16);
    r = beamc_cabi__bt__safediv__2(&ctx, SMALL(7), SMALL(2));
    OUT("safediv", UNSMALL(r));
    r = beamc_cabi__bt__safediv__2(&ctx, SMALL(7), SMALL(0));
    OUTX("safediv_zero", r);
    OUT("safediv_zero_exc_cleared", ctx.exc_class == 0);

    reset(1 << 16);
    r = beamc_cabi__bt__apply3__1(&ctx, SMALL(5));
    OUT("apply3", UNSMALL(r));
    OUT("apply3_applies", applies);

    reset(1 << 16);
    mbox[mtail++] = SMALL(1);
    mbox[mtail++] = SMALL(2);
    mbox[mtail++] = SMALL(3);
    r = beamc_cabi__bt__drain__1(&ctx, SMALL(0));
    OUT("drain", UNSMALL(r));
    OUT("drain_left", mtail - mhead);
    r = beamc_cabi__bt__sendrecv__1(&ctx, SMALL(77));
    OUT("sendrecv", UNSMALL(r));
    OUT("sendrecv_sends", sends);

    reset(1 << 16);
    r = beamc_cabi__bt__mul__2(&ctx, SMALL(6), SMALL(7));
    OUT("mul", UNSMALL(r));
    OUT("mul_bifs", bifs);
    r = beamc_cabi__bt__mul__2(&ctx, SMALL(-(1LL << 40)), SMALL(1LL << 40));
    OUT("mul_overflow_exc", ctx.exc_class);
    OUT("mul_overflow_bifs", bifs);

    reset(1 << 16);
    r = beamc_cabi__bt__bigbox__1(&ctx, -5);
    OUT("bigbox_small", UNSMALL(r));
    r = beamc_cabi__bt__bigbox__1(&ctx, (int64_t)1 << 62);
    OUT("bigbox_tag", r & 3);
    OUTX("bigbox_header", ((uint64_t *)(r - 2))[0]);
    OUTX("bigbox_mag", ((uint64_t *)(r - 2))[1]);
    r = beamc_cabi__bt__bigbox__1(&ctx, INT64_MIN);
    OUTX("bigbox_min_header", ((uint64_t *)(r - 2))[0]);
    OUTX("bigbox_min_mag", ((uint64_t *)(r - 2))[1]);

    reset(1 << 16);
    OUTX("lt_small", beamc_cabi__bt__lt__2(&ctx, SMALL(3), SMALL(2)));
    OUT("lt_small_bifs", bifs);
    OUTX("lt_atoms", beamc_cabi__bt__lt__2(&ctx, ATOM(1), ATOM(2)));
    OUT("lt_atoms_bifs", bifs);
    OUTX("eq_same", beamc_cabi__bt__eq__2(&ctx, SMALL(5), SMALL(5)));
    OUTX("eq_diff", beamc_cabi__bt__eq__2(&ctx, ATOM(3), SMALL(3)));

    reset(1 << 16);
    r = beamc_cabi__bt__facttail__2(&ctx, SMALL(15), SMALL(1));
    OUT("facttail", UNSMALL(r));
    reset(1 << 16);
    r = beamc_cabi__bt__spin__1(&ctx, SMALL(1000000));
    OUTX("spin", r);
    OUT("spin_yields", yields);

    reset(1 << 16);
    ctx.stack_limit = (uint64_t *)UINTPTR_MAX;
    r = beamc_cabi__bt__add__2(&ctx, SMALL(3), SMALL(4));
    OUT("growstack_add", UNSMALL(r));
    OUT("growstack_grows", grows);

    reset(1 << 16);
    r = beamc_cabi__bt__countlt__3(&ctx, SMALL(10000), ATOM(1), ATOM(2));
    OUT("countlt_true", UNSMALL(r));
    OUT("countlt_true_bifs", bifs);
    r = beamc_cabi__bt__countlt__3(&ctx, SMALL(10000), ATOM(2), ATOM(1));
    OUT("countlt_false", UNSMALL(r));
    reset(1 << 16);
    r = beamc_cabi__bt__countlt__3(&ctx, SMALL(10000), SMALL(-3), SMALL(4));
    OUT("countlt_small", UNSMALL(r));
    OUT("countlt_small_bifs", bifs);
    reset(1 << 16);
    Eterm p1 = beamc_cabi__bt__makepair__2(&ctx, SMALL(1), SMALL(2));
    Eterm p2 = beamc_cabi__bt__makepair__2(&ctx, SMALL(1), SMALL(2));
    r = beamc_cabi__bt__eqloop__3(&ctx, SMALL(10000), p1, p1);
    OUT("eqloop_same", UNSMALL(r));
    OUT("eqloop_same_bifs", bifs);
    r = beamc_cabi__bt__eqloop__3(&ctx, SMALL(10000), p1, p2);
    OUT("eqloop_diff", UNSMALL(r));
    OUT("eqloop_diff_bifs", bifs);

    OUT("export_count", rd32(beamc_export_table));
    OUT("pcln_count", rd32(beamc_pcln_table));
    OUT("stackmap_count", rd32(beamc_stackmap_table));

    /* Performance (best of 5). */
    double best = 1e30, cbest = 1e30, sbest = 1e30, csbest = 1e30;
    for (int it = 0; it < 5; it++) {
        reset(1 << 16);
        double t0 = now_ns();
        r = beamc_cabi__bt__fib__1(&ctx, SMALL(30));
        double t1 = now_ns();
        if (t1 - t0 < best) best = t1 - t0;
        t0 = now_ns();
        volatile int64_t cf = c_fib(30);
        (void)cf;
        t1 = now_ns();
        if (t1 - t0 < cbest) cbest = t1 - t0;
        reset(1 << 16);
        t0 = now_ns();
        r = beamc_cabi__bt__sumloop__2(&ctx, SMALL(100000000), SMALL(0));
        t1 = now_ns();
        if (t1 - t0 < sbest) sbest = t1 - t0;
        t0 = now_ns();
        volatile int64_t cs = c_sum(100000000);
        (void)cs;
        t1 = now_ns();
        if (t1 - t0 < csbest) csbest = t1 - t0;
    }
    OUT("perf_fib30_us", (long long)(best / 1000));
    OUT("perf_c_fib30_us", (long long)(cbest / 1000));
    OUT("perf_sumloop_1e8_us", (long long)(sbest / 1000));
    OUT("perf_c_sumloop_1e8_us", (long long)(csbest / 1000));
    OUT("perf_sumloop_1e8_value_ok", UNSMALL(r) == 5000000050000000LL);
    printf("done=1\n");
    return 0;
}
