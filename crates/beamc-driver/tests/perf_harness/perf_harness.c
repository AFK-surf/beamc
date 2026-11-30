/* Timing harness for the REAL OTP 29 `beamc_bench.beam` kernels compiled by beamc (V1 -> V7 with
 * the beamc-oracle witness) and linked as a native object. Self-contained stand-in for the
 * `beamrt` C ABI (same frozen `ProcessCtx` layout as `beamc_core::abi`), with a bump-pointer
 * nursery whose "GC" validates the StackMap of the safepoint and recycles the nursery only when
 * no root points into it, a 4000-reduction time slice per yield and the binary-matching
 * primitives the kernels need.
 *
 * usage: perf_harness <kernel> <repeats>   (prints `key=value` lines)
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

_Static_assert(offsetof(ProcessCtx, reds_left) == 0x20, "abi");
_Static_assert(offsetof(ProcessCtx, saved_pc) == 0x50, "abi");
_Static_assert(offsetof(ProcessCtx, x_regs) == 0x68, "abi");
_Static_assert(sizeof(ProcessCtx) == 0xE8, "abi");

#define NONV ((Eterm)0x13)
#define NIL ((Eterm)0x1B)
#define SMALL(v) ((((uint64_t)(int64_t)(v)) << 4) | 0xF)
#define UNSMALL(t) (((int64_t)(t)) >> 4)
#define ISSMALL(t) ((((t)) & 0xF) == 0xF)
#define ATOM(i) ((((uint64_t)(i)) << 6) | 0xB)
#define ATOM_FALSE ATOM(0)
#define ATOM_TRUE ATOM(1)
#define SMALL_MIN (-(1LL << 59))
#define SMALL_MAX ((1LL << 59) - 1)
#define HDR(sub, arity) ((((uint64_t)(arity)) << 6) | ((sub) << 2))
#define HDR_REFC_BIN 0x08
#define HDR_HEAP_BIN 0x09
#define HDR_SUB_BIN 0x0A
#define CONTEXT_REDS 4000

static long yields, gcs, bifs, raises, prims, bs_starts, root_ptrs;
static ProcessCtx ctx;
static uint8_t *os_stack;

extern const uint8_t beamc_code_start[];
extern const uint8_t beamc_stackmap_table[];
extern const uint8_t beamc_prim_table[];

static uint32_t rd32(const uint8_t *p) { uint32_t v; memcpy(&v, p, 4); return v; }
static uint16_t rd16(const uint8_t *p) { uint16_t v; memcpy(&v, p, 2); return v; }
static uint64_t rd64(const uint8_t *p) { uint64_t v; memcpy(&v, p, 8); return v; }

static void die(const char *m) { fprintf(stderr, "perf_harness: %s\n", m); exit(3); }

void beamrt_yield(ProcessCtx *c) {
    yields++;
    c->reds_left = CONTEXT_REDS;
}

/* Two alternating nurseries. A "GC" switches to the other one after checking (via the StackMap
 * of the safepoint) that no live root points into it, so recycling never frees a live object. */
#define NURSERY_WORDS (1u << 20)
static uint64_t *nursery[2];
static int cur_nursery;

static int in_nursery(int n, Eterm v) {
    if ((v & 3) != 1 && (v & 3) != 2) return 0;
    uint64_t *p = (uint64_t *)(uintptr_t)(v & ~3ULL);
    return p >= nursery[n] && p < nursery[n] + NURSERY_WORDS;
}

void beamrt_gc_alloc(ProcessCtx *c, uint64_t words) {
    gcs++;
    if (words + 64 > NURSERY_WORDS) die("allocation larger than the nursery");
    int other = cur_nursery ^ 1;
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
            if (rt[0] != 1) die("register root at a GC safepoint");
            Eterm v;
            memcpy(&v, (const uint8_t *)c->saved_sp + slot, 8);
            if (rt[1] == 2) v = ((uint64_t *)((uint8_t *)c->saved_sp + slot))[0]; /* match state bin */
            if ((v & 3) == 1 || (v & 3) == 2) root_ptrs++;
            if (in_nursery(other, v)) die("live root in the nursery being recycled");
        }
    }
    if (!found) die("GC safepoint without a StackMap entry");
    cur_nursery = other;
    c->heap_top = nursery[other];
    c->heap_limit = nursery[other] + NURSERY_WORDS;
}

void beamrt_grow_stack(ProcessCtx *c, uint64_t bytes) {
    (void)c; (void)bytes;
    die("stack overflow (grow_stack)");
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
    if (r < SMALL_MIN || r > SMALL_MAX) return badarith(c); /* the kernels never need bignums */
    return SMALL((int64_t)r);
}

Eterm beamrt_bif_add(ProcessCtx *c, Eterm a, Eterm b) { return arith(c, a, b, 0); }
Eterm beamrt_bif_sub(ProcessCtx *c, Eterm a, Eterm b) { return arith(c, a, b, 1); }
Eterm beamrt_bif_mul(ProcessCtx *c, Eterm a, Eterm b) { return arith(c, a, b, 2); }
Eterm beamrt_bif_int_div(ProcessCtx *c, Eterm a, Eterm b) { return arith(c, a, b, 3); }
Eterm beamrt_bif_rem(ProcessCtx *c, Eterm a, Eterm b) { return arith(c, a, b, 4); }

int64_t beamrt_bif_cmp(ProcessCtx *c, Eterm a, Eterm b, uint64_t exact) {
    (void)c; (void)exact;
    bifs++;
    if (!ISSMALL(a) || !ISSMALL(b)) die("non-small comparison");
    int64_t x = UNSMALL(a), y = UNSMALL(b);
    return x < y ? -1 : (x > y ? 1 : 0);
}

static Eterm unsupported(ProcessCtx *c) {
    c->exc_class = 2;
    c->exc_reason = ATOM(5);
    return 0;
}
uintptr_t beamrt_apply_mfa(ProcessCtx *c, Eterm m, Eterm f, uint64_t a) { (void)m; (void)f; (void)a; return unsupported(c); }
uintptr_t beamrt_apply_fun(ProcessCtx *c, Eterm f, uint64_t a) { (void)f; (void)a; return unsupported(c); }
Eterm beamrt_make_fun(ProcessCtx *c, uintptr_t x, uint64_t a, uint64_t n) { (void)x; (void)a; (void)n; unsupported(c); return NONV; }
Eterm beamrt_send(ProcessCtx *c, Eterm p, Eterm m, uint64_t u) { (void)p; (void)u; unsupported(c); (void)m; return NONV; }
Eterm beamrt_recv_peek(ProcessCtx *c) { (void)c; return NONV; }
uint64_t beamrt_recv_wait(ProcessCtx *c, Eterm t) { (void)c; (void)t; return 1; }
void beamrt_recv_remove(ProcessCtx *c) { (void)c; }

/* ---- binaries (layouts of `beamrt::term`) ---- */
typedef struct RcBin { uint64_t refc, len, cap; uint8_t *data; } RcBin;

typedef struct BsMatchState { uint64_t bin; const uint8_t *base; uint64_t offset, end; } BsMatchState;

static void bin_parts(Eterm t, const uint8_t **base, uint64_t *off, uint64_t *bits, int *ok) {
    const uint64_t *p = (const uint64_t *)(uintptr_t)(t & ~3ULL);
    *ok = 0;
    if ((t & 3) != 2) return;
    uint64_t sub = (p[0] >> 2) & 0xF;
    if (sub == HDR_HEAP_BIN) { *base = (const uint8_t *)(p + 2); *off = 0; *bits = p[1] * 8; *ok = 1; }
    else if (sub == HDR_REFC_BIN) { *base = ((RcBin *)(uintptr_t)p[2])->data; *off = 0; *bits = p[1] * 8; *ok = 1; }
    else if (sub == HDR_SUB_BIN) {
        bin_parts(p[3], base, off, bits, ok);
        *off += p[2];
        *bits = p[1];
    }
}

/* `beamrt_bs_start_match(ctx, ms, bin)` exactly as exported by beamrt: true/false atom. */
uint64_t beamrt_bs_start_match(ProcessCtx *c, BsMatchState *ms, Eterm bin) {
    (void)c;
    bs_starts++;
    const uint8_t *base; uint64_t off, bits; int ok;
    bin_parts(bin, &base, &off, &bits, &ok);
    if (!ok) return ATOM_FALSE;
    ms->bin = bin; ms->base = base; ms->offset = off; ms->end = off + bits;
    return ATOM_TRUE;
}

/* Generic-primitive match contexts: boxed objects `{hdr, BsMatchState}` in a static pool. */
typedef struct GenCtx { uint64_t hdr; BsMatchState ms; } GenCtx;
static GenCtx gen_pool[4096];
static int gen_next;
static GenCtx *as_gen(Eterm t) {
    GenCtx *g = (GenCtx *)(uintptr_t)(t & ~3ULL);
    if ((t & 3) == 2 && g >= gen_pool && g < gen_pool + 4096) return g;
    return NULL;
}

static uint64_t get_bits(const uint8_t *base, uint64_t off, uint32_t bits, int little) {
    uint64_t v = 0;
    if ((off & 7) || (bits & 7)) die("unaligned bitstring get");
    const uint8_t *p = base + off / 8;
    uint32_t n = bits / 8;
    for (uint32_t i = 0; i < n; i++) v |= (uint64_t)p[little ? i : n - 1 - i] << (8 * i);
    return v;
}

uint64_t beamrt_prim(ProcessCtx *c, uint64_t desc, uint64_t nargs) {
    (void)nargs;
    prims++;
    uint32_t count = rd32(beamc_prim_table);
    const uint8_t *ent = beamc_prim_table + 8 + 16 * desc;
    uint32_t opcode = rd32(ent);
    const uint8_t *pl = beamc_prim_table + 8 + 16 * (size_t)count + rd32(ent + 4);
    GenCtx *g;
    switch (opcode) {
    case 35: { /* BsStartMatch */
        if ((g = as_gen(c->x_regs[0])) != NULL) return 1;
        if (gen_next >= 4096) gen_next = 0;
        g = &gen_pool[gen_next++];
        g->hdr = HDR(0x0F, 4);
        if (beamrt_bs_start_match(c, &g->ms, c->x_regs[0]) != ATOM_TRUE) return 0;
        c->x_regs[0] = (Eterm)(uintptr_t)g | 2;
        return 1;
    }
    case 36: g = as_gen(c->x_regs[0]); c->x_regs[0] = SMALL(g->ms.offset); return 1;
    case 37: g = as_gen(c->x_regs[0]); g->ms.offset = UNSMALL(c->x_regs[1]); return 1;
    case 41: { /* BsEnsureAtLeast {bits, unit} -> bool */
        g = as_gen(c->x_regs[0]);
        uint64_t bits = rd64(pl), unit = rd32(pl + 8), rem = g->ms.end - g->ms.offset;
        return rem >= bits && (unit <= 1 || rem % unit == 0);
    }
    case 42: g = as_gen(c->x_regs[0]); return g->ms.end - g->ms.offset == rd64(pl);
    case 45: { /* BsGet {Integer, unit, flags} [ctx, size] */
        g = as_gen(c->x_regs[0]);
        uint32_t kind = rd32(pl), unit = rd32(pl + 4), flags = rd32(pl + 8);
        if (kind != 0 || !ISSMALL(c->x_regs[1])) die("unsupported bs_get");
        uint32_t bits = (uint32_t)UNSMALL(c->x_regs[1]) * unit;
        if (bits > 56 || g->ms.end - g->ms.offset < bits) die("bs_get out of range");
        uint64_t v = get_bits(g->ms.base, g->ms.offset, bits, flags & 2);
        if ((flags & 4) && bits && (v >> (bits - 1)) & 1) v |= ~0ULL << bits;
        g->ms.offset += bits;
        c->x_regs[0] = SMALL((int64_t)v);
        return 1;
    }
    default:
        fprintf(stderr, "perf_harness: unsupported primitive opcode %u\n", opcode);
        exit(3);
    }
}

/* ---- kernels ---- */
extern Eterm beamc_cabi__beamc_5fbench__fib__1(ProcessCtx *, Eterm);
extern Eterm beamc_cabi__beamc_5fbench__sum_5floop__2(ProcessCtx *, Eterm, Eterm);
extern Eterm beamc_cabi__beamc_5fbench__bin_5fu32_5fsum__2(ProcessCtx *, Eterm, Eterm);
extern Eterm beamc_cabi__beamc_5fbench__tuple_5fpipeline__2(ProcessCtx *, Eterm, Eterm);

static double now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

static void reset(void) {
    memset(&ctx, 0, sizeof ctx);
    cur_nursery = 0;
    ctx.heap_top = nursery[0];
    ctx.heap_limit = nursery[0] + NURSERY_WORDS;
    ctx.reds_left = CONTEXT_REDS;
    ctx.sched_os_sp = os_stack + (1 << 20);
    ctx.stack_limit = 0;
    yields = gcs = bifs = raises = prims = bs_starts = root_ptrs = 0;
}

static Eterm big_bin;

static Eterm make_bin(uint64_t size) {
    uint8_t *data = aligned_alloc(64, size);
    for (uint64_t off = 0; off < size; off += 256)
        for (int i = 0; i < 256; i++) data[off + i] = (uint8_t)((i * 31 + 7) & 255);
    RcBin *rc = malloc(sizeof *rc);
    rc->refc = 1; rc->len = rc->cap = size; rc->data = data;
    uint64_t *obj = malloc(3 * 8);
    obj[0] = HDR(HDR_REFC_BIN, 2);
    obj[1] = size;
    obj[2] = (uint64_t)(uintptr_t)rc;
    return (Eterm)(uintptr_t)obj | 2;
}

static Eterm run_kernel(const char *k) {
    if (!strcmp(k, "fib")) return beamc_cabi__beamc_5fbench__fib__1(&ctx, SMALL(38));
    if (!strcmp(k, "sum_loop")) return beamc_cabi__beamc_5fbench__sum_5floop__2(&ctx, SMALL(100000000), SMALL(0));
    if (!strcmp(k, "bin_u32_sum")) return beamc_cabi__beamc_5fbench__bin_5fu32_5fsum__2(&ctx, big_bin, SMALL(0));
    if (!strcmp(k, "tuple_record_pipeline")) return beamc_cabi__beamc_5fbench__tuple_5fpipeline__2(&ctx, SMALL(10000000), SMALL(0));
    die("unknown kernel");
    return 0;
}

static int cmp_d(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return x < y ? -1 : (x > y);
}

int main(int argc, char **argv) {
    if (argc < 3) die("usage: perf_harness <kernel> <repeats>");
    const char *k = argv[1];
    int reps = atoi(argv[2]);
    if (reps < 1 || reps > 1000) die("bad repeats");
    os_stack = aligned_alloc(16, 1 << 20);
    nursery[0] = malloc(NURSERY_WORDS * 8);
    nursery[1] = malloc(NURSERY_WORDS * 8);
    if (!strcmp(k, "bin_u32_sum")) big_bin = make_bin(64u << 20);
    double *t = malloc(sizeof(double) * reps);
    Eterm r = 0;
    reset();
    r = run_kernel(k); /* warm-up */
    for (int i = 0; i < reps; i++) {
        reset();
        double t0 = now_ns();
        r = run_kernel(k);
        t[i] = now_ns() - t0;
    }
    qsort(t, reps, sizeof(double), cmp_d);
    printf("kernel=%s\n", k);
    printf("median_ns=%lld\n", (long long)t[reps / 2]);
    printf("min_ns=%lld\n", (long long)t[0]);
    printf("is_small=%d\n", (int)ISSMALL(r));
    printf("result=%lld\n", (long long)UNSMALL(r));
    printf("exc_class=%llu\n", (unsigned long long)ctx.exc_class);
    printf("yields=%ld\n", yields);
    printf("gcs=%ld\n", gcs);
    printf("bifs=%ld\n", bifs);
    printf("prims=%ld\n", prims);
    printf("bs_starts=%ld\n", bs_starts);
    printf("root_ptrs=%ld\n", root_ptrs);
    printf("done=1\n");
    return 0;
}
