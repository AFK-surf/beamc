/* End-to-end harness for the REAL OTP 29 fixture `tests/fixtures/arith.beam`, compiled from
 * `.beam` bytes by beamc (V1 -> V7) and linked as a native object. Prints `key=value` lines. */
#include "beamrt_stub.h"

extern Eterm beamc_cabi__arith__add__2(ProcessCtx *, Eterm, Eterm);
extern Eterm beamc_cabi__arith__fib__1(ProcessCtx *, Eterm);
extern Eterm beamc_cabi__arith__sum_5floop__2(ProcessCtx *, Eterm, Eterm);
extern Eterm beamc_cabi__arith__fact__1(ProcessCtx *, Eterm);

#define OUT(k, v) printf("%s=%lld\n", (k), (long long)(v))
#define OUTX(k, v) printf("%s=0x%llx\n", (k), (unsigned long long)(v))

static double now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

int main(void) {
    os_stack = aligned_alloc(16, 1 << 20);
    Eterm r;

    reset(1 << 16);
    r = beamc_cabi__arith__add__2(&ctx, SMALL(2), SMALL(40));
    OUT("add", UNSMALL(r));
    OUT("add_neg", UNSMALL(beamc_cabi__arith__add__2(&ctx, SMALL(-7), SMALL(3))));
    r = beamc_cabi__arith__add__2(&ctx, ATOM(1), SMALL(1));
    OUT("add_badarith_nonvalue", r == NONV);
    OUT("add_badarith_class", ctx.exc_class);
    OUTX("add_badarith_reason", ctx.exc_reason);

    reset(1 << 16);
    OUT("fib0", UNSMALL(beamc_cabi__arith__fib__1(&ctx, SMALL(0))));
    OUT("fib1", UNSMALL(beamc_cabi__arith__fib__1(&ctx, SMALL(1))));
    OUT("fib10", UNSMALL(beamc_cabi__arith__fib__1(&ctx, SMALL(10))));
    r = beamc_cabi__arith__fib__1(&ctx, SMALL(30));
    OUT("fib30", UNSMALL(r));
    OUT("fib30_yields", yields);
    OUT("fib30_bifs", bifs);
    r = beamc_cabi__arith__fib__1(&ctx, SMALL(-1));
    OUT("fib_neg_nonvalue", r == NONV);
    OUT("fib_neg_class", ctx.exc_class);
    OUTX("fib_neg_reason", ctx.exc_reason);
    ctx.exc_class = 0;
    r = beamc_cabi__arith__fib__1(&ctx, ATOM(2));
    OUT("fib_atom_class", ctx.exc_class);
    OUTX("fib_atom_reason", ctx.exc_reason);

    reset(1 << 16);
    r = beamc_cabi__arith__sum_5floop__2(&ctx, SMALL(1000000), SMALL(0));
    OUT("sum_loop", UNSMALL(r));
    OUT("sum_loop_yields", yields);
    OUT("sum_loop_bifs", bifs);

    reset(1 << 16);
    OUT("fact0", UNSMALL(beamc_cabi__arith__fact__1(&ctx, SMALL(0))));
    OUT("fact15", UNSMALL(beamc_cabi__arith__fact__1(&ctx, SMALL(15))));
    OUT("fact19", UNSMALL(beamc_cabi__arith__fact__1(&ctx, SMALL(19))));
    OUT("fact_bifs", bifs);
    /* 20! = 2432902008176640000 overflows 60-bit small, fits in signed i64: speculative I64
     * loop computes it natively and BoxI64 allocates an exact 1-limb positive bignum on heap. */
    r = beamc_cabi__arith__fact__1(&ctx, SMALL(20));
    OUT("fact20_bifs", bifs);
    OUT("fact20_is_boxed", (r & 3ULL) == 2ULL);
    if ((r & 3ULL) == 2ULL) {
        const uint64_t *hp = (const uint64_t *)(uintptr_t)(r & ~3ULL);
        OUTX("fact20_hdr", hp[0]);
        OUT("fact20_limb", hp[1]);
    }
    /* 21! overflows signed 64-bit i64: speculative Mul deopts and hits generic multiply BIF. */
    bifs = 0;
    ctx.exc_class = 0;
    r = beamc_cabi__arith__fact__1(&ctx, SMALL(21));
    OUT("fact21_bifs", bifs);
    OUT("fact21_nonvalue_without_bignum_rt", r == NONV);

    double best = 1e30, sbest = 1e30;
    for (int it = 0; it < 5; it++) {
        reset(1 << 16);
        double t0 = now_ns();
        r = beamc_cabi__arith__fib__1(&ctx, SMALL(30));
        double t1 = now_ns();
        if (t1 - t0 < best) best = t1 - t0;
        reset(1 << 16);
        t0 = now_ns();
        r = beamc_cabi__arith__sum_5floop__2(&ctx, SMALL(100000000), SMALL(0));
        t1 = now_ns();
        if (t1 - t0 < sbest) sbest = t1 - t0;
    }
    OUT("perf_fib30_us", (long long)(best / 1000));
    OUT("perf_sum_loop_1e8_us", (long long)(sbest / 1000));
    OUT("perf_sum_loop_1e8_ok", UNSMALL(r) == 5000000050000000LL);
    printf("done=1\n");
    return 0;
}
