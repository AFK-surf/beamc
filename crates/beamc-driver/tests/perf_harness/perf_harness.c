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

#include "../harness/beamrt_test_thunks.h"

#ifdef BEAMRT_TEST_THUNK
BEAMRT_TEST_THUNK(beamrt_bs_start_match)
BEAMRT_TEST_THUNK(beamrt_bs_match)
#undef BEAMRT_TEST_THUNK
#undef BEAMRT_TEST_SYMBOL
#endif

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
static long bs_matches;
static ProcessCtx ctx;
static uint8_t *os_stack;

extern const uint8_t beamc_code_start[];
extern const uint8_t beamc_stackmap_table[];
extern const uint8_t beamc_prim_table[];

static uint32_t rd32(const uint8_t *p) { uint32_t v; memcpy(&v, p, 4); return v; }
static uint16_t rd16(const uint8_t *p) { uint16_t v; memcpy(&v, p, 2); return v; }
static uint64_t rd64(const uint8_t *p) { uint64_t v; memcpy(&v, p, 8); return v; }

static void die(const char *m) { fprintf(stderr, "perf_harness: %s\n", m); exit(3); }

static long ms_roots;
static void bin_parts(Eterm t, const uint8_t **base, uint64_t *off, uint64_t *bits, int *ok);

/* Yield: also checks every `BinaryMatchBase` root of the StackMap at this safepoint (a live
 * inline match context): its `bin` is a binary whose data pointer is the recorded `base`. */
void beamrt_yield(ProcessCtx *c) {
    yields++;
    c->reds_left = CONTEXT_REDS;
    uint32_t pc = (uint32_t)(c->saved_pc - (uintptr_t)beamc_code_start);
    uint32_t n = rd32(beamc_stackmap_table);
    const uint8_t *ents = beamc_stackmap_table + 8;
    const uint8_t *roots = ents + 16 * (size_t)n;
    int found = 0;
    /* The table is sorted by pc (checked once): binary search like `beamrt::gc::stack_map_for`,
     * so the per-yield cost does not grow with the program (a linear scan of the ~1000 entries
     * of this program used to dominate the time of the yielding kernels). */
    static int checked;
    if (!checked) {
        for (uint32_t i = 1; i < n; i++)
            if (rd32(ents + 16 * (i - 1)) > rd32(ents + 16 * i)) die("StackMap not sorted by pc");
        checked = 1;
    }
    uint32_t lo = 0, hi = n;
    while (lo < hi) {
        uint32_t mid = lo + (hi - lo) / 2;
        if (rd32(ents + 16 * mid) < pc) lo = mid + 1; else hi = mid;
    }
    for (uint32_t i = lo; i < n; i++) {
        if (rd32(ents + 16 * i) != pc) break;
        found = 1;
        uint16_t nr = rd16(ents + 16 * i + 6);
        uint32_t first = rd32(ents + 16 * i + 8);
        for (uint32_t r = 0; r < nr; r++) {
            const uint8_t *rt = roots + 4 * (size_t)(first + r);
            if (rt[1] != 2) continue;
            const uint64_t *ms = (const uint64_t *)((const uint8_t *)c->saved_sp + (int16_t)rd16(rt + 2));
            const uint8_t *base; uint64_t off, bits; int ok;
            bin_parts(ms[0], &base, &off, &bits, &ok);
            if (!ok || (uint64_t)(uintptr_t)base != ms[1] || ms[3] != off + bits) die("bad match-state root at yield");
            ms_roots++;
        }
    }
    if (!found) die("yield without a StackMap entry");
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
uint64_t beamrt_recv_next(ProcessCtx *c) { (void)c; return 0; }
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

/* `beamrt_bs_match(ctx, ms, op, size_bits, flags)` as exported by beamrt (subset: byte-aligned
 * integers, skip). Returns the term, or THE_NON_VALUE when the segment does not match. */
static uint64_t get_bits(const uint8_t *base, uint64_t off, uint32_t bits, int little);
uint64_t beamrt_bs_match(ProcessCtx *c, BsMatchState *ms, uint32_t op, uint64_t size, uint32_t flags) {
    (void)c;
    bs_matches++;
    uint64_t rem = ms->end - ms->offset;
    switch (op) {
    case 0: { /* GET_INTEGER */
        if (size > rem) return NONV;
        if (size > 56) die("bs_match: wide integer");
        uint64_t v = get_bits(ms->base, ms->offset, (uint32_t)size, flags & 2);
        if ((flags & 4) && size && (v >> (size - 1)) & 1) v |= ~0ULL << size;
        ms->offset += size;
        return SMALL((int64_t)v);
    }
    case 6: /* SKIP */
        if (size > rem) return NONV;
        ms->offset += size;
        return ATOM_TRUE;
    case 8: { /* GET_TAIL: the remaining bits as a sub-binary */
        Eterm orig = ms->bin;
        const uint64_t *op = (const uint64_t *)(uintptr_t)(orig & ~3ULL);
        if (((op[0] >> 2) & 0xF) == HDR_SUB_BIN) orig = op[3];
        if (c->heap_top + 4 > c->heap_limit) die("heap full in bs_match get_tail");
        uint64_t *hp = c->heap_top;
        c->heap_top += 4;
        hp[0] = HDR(HDR_SUB_BIN, 3);
        hp[1] = rem;
        hp[2] = ms->offset;
        hp[3] = orig;
        ms->offset = ms->end;
        return (Eterm)(uintptr_t)hp | 2;
    }
    default:
        fprintf(stderr, "perf_harness: unsupported bs_match op %u\n", op);
        exit(3);
    }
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
    /* Erlang bit order: most significant bit first; little endian swaps whole bytes. */
    uint64_t v = 0;
    for (uint32_t i = 0; i < bits; i++) {
        uint64_t o = off + i;
        v = (v << 1) | ((base[o >> 3] >> (7 - (o & 7))) & 1);
    }
    if (little && bits % 8 == 0) {
        uint64_t w = 0;
        for (uint32_t i = 0; i < bits / 8; i++) w |= ((v >> (8 * i)) & 0xFF) << (8 * (bits / 8 - 1 - i));
        v = w;
    }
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
    case 38: { /* BsGetTail: the remaining bits as a sub-binary of the original binary */
        g = as_gen(c->x_regs[0]);
        if (!g) die("bs_get_tail on a non-context");
        Eterm orig = g->ms.bin;
        const uint64_t *op = (const uint64_t *)(uintptr_t)(orig & ~3ULL);
        if (((op[0] >> 2) & 0xF) == HDR_SUB_BIN) orig = op[3];
        if (c->heap_top + 4 > c->heap_limit) die("heap full in bs_get_tail");
        uint64_t *hp = c->heap_top;
        c->heap_top += 4;
        hp[0] = HDR(HDR_SUB_BIN, 3);
        hp[1] = g->ms.end - g->ms.offset;
        hp[2] = g->ms.offset;
        hp[3] = orig;
        g->ms.offset = g->ms.end;
        c->x_regs[0] = (Eterm)(uintptr_t)hp | 2;
        return 1;
    }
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
    yields = gcs = bifs = raises = prims = bs_starts = root_ptrs = bs_matches = ms_roots = 0;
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

/* ---- bs_selftest: bs_kernels.erl against a C reference ---- */
extern Eterm beamc_cabi__bs_5fkernels__u8__2(ProcessCtx *, Eterm, Eterm);
extern Eterm beamc_cabi__bs_5fkernels__s8__2(ProcessCtx *, Eterm, Eterm);
extern Eterm beamc_cabi__bs_5fkernels__u16be__2(ProcessCtx *, Eterm, Eterm);
extern Eterm beamc_cabi__bs_5fkernels__s16be__2(ProcessCtx *, Eterm, Eterm);
extern Eterm beamc_cabi__bs_5fkernels__u16le__2(ProcessCtx *, Eterm, Eterm);
extern Eterm beamc_cabi__bs_5fkernels__u32be__2(ProcessCtx *, Eterm, Eterm);
extern Eterm beamc_cabi__bs_5fkernels__s32le__2(ProcessCtx *, Eterm, Eterm);
extern Eterm beamc_cabi__bs_5fkernels__u24__2(ProcessCtx *, Eterm, Eterm);
extern Eterm beamc_cabi__bs_5fkernels__bits3__2(ProcessCtx *, Eterm, Eterm);
extern Eterm beamc_cabi__bs_5fkernels__skip16__2(ProcessCtx *, Eterm, Eterm);

typedef Eterm (*BsFn)(ProcessCtx *, Eterm, Eterm);
typedef struct { const char *name; BsFn fn; uint32_t bits; int little, sign, skip; } BsK;

static Eterm make_sub(Eterm orig, uint64_t bit_off, uint64_t bit_size) {
    uint64_t *p = malloc(4 * 8);
    p[0] = HDR(HDR_SUB_BIN, 3); p[1] = bit_size; p[2] = bit_off; p[3] = orig;
    return (Eterm)(uintptr_t)p | 2;
}

static Eterm make_refc(uint64_t size, uint32_t seed) {
    uint8_t *data = malloc(size + 8);
    for (uint64_t i = 0; i < size; i++) data[i] = (uint8_t)((i * 37 + seed) & 255);
    RcBin *rc = malloc(sizeof *rc);
    rc->refc = 1; rc->len = rc->cap = size; rc->data = data;
    uint64_t *obj = malloc(3 * 8);
    obj[0] = HDR(HDR_REFC_BIN, 2); obj[1] = size; obj[2] = (uint64_t)(uintptr_t)rc;
    return (Eterm)(uintptr_t)obj | 2;
}

/* Reference: sum of the segments of `k` over the whole bitstring; `*clause` is set when it
 * does not divide evenly (the Erlang function raises function_clause). */
static int64_t bs_ref_c(const BsK *k, Eterm bin, int *clause) {
    const uint8_t *base; uint64_t off, bits; int ok;
    bin_parts(bin, &base, &off, &bits, &ok);
    uint32_t step = k->bits + (k->skip ? 16 : 0);
    *clause = bits % step != 0;
    if (*clause) return 0;
    int64_t acc = 0;
    for (uint64_t o = off + (k->skip ? 16 : 0); o < off + bits; o += step) {
        uint64_t v = get_bits(base, o, k->bits, k->little);
        if (k->sign && (v >> (k->bits - 1)) & 1) v |= ~0ULL << k->bits;
        acc += (int64_t)v;
    }
    return acc;
}

static int64_t bs_ref(const BsK *k, Eterm bin) {
    int clause;
    return bs_ref_c(k, bin, &clause);
}

static int bs_selftest(void) {
    static const BsK ks[] = {
        {"u8", beamc_cabi__bs_5fkernels__u8__2, 8, 0, 0, 0},
        {"s8", beamc_cabi__bs_5fkernels__s8__2, 8, 0, 1, 0},
        {"u16be", beamc_cabi__bs_5fkernels__u16be__2, 16, 0, 0, 0},
        {"s16be", beamc_cabi__bs_5fkernels__s16be__2, 16, 0, 1, 0},
        {"u16le", beamc_cabi__bs_5fkernels__u16le__2, 16, 1, 0, 0},
        {"u32be", beamc_cabi__bs_5fkernels__u32be__2, 32, 0, 0, 0},
        {"s32le", beamc_cabi__bs_5fkernels__s32le__2, 32, 1, 1, 0},
        {"u24", beamc_cabi__bs_5fkernels__u24__2, 24, 0, 0, 0},
        {"bits3", beamc_cabi__bs_5fkernels__bits3__2, 3, 0, 0, 0},
        {"skip16", beamc_cabi__bs_5fkernels__skip16__2, 8, 0, 0, 1},
    };
    /* 4104 bytes: divisible by 1, 2, 3, 4 (and by 3 bytes for skip16). */
    Eterm refc = make_refc(4104, 11);
    Eterm big = make_refc(4104 + 64, 29);
    Eterm odd = make_refc(4103, 5);
    struct { const char *name; Eterm bin; } inputs[] = {
        {"refc", refc},
        {"sub_aligned", make_sub(big, 5 * 8, 4104 * 8)},
        {"sub_unaligned", make_sub(big, 3, 4104 * 8)},
        {"odd", odd},
        {"bits_3000", make_sub(big, 7, 3000)},
    };
    int failures = 0;
    for (size_t i = 0; i < sizeof ks / sizeof ks[0]; i++) {
        for (size_t j = 0; j < sizeof inputs / sizeof inputs[0]; j++) {
            reset();
            int clause;
            int64_t want = bs_ref_c(&ks[i], inputs[j].bin, &clause);
            Eterm r = ks[i].fn(&ctx, inputs[j].bin, SMALL(0));
            int ok;
            if (clause) ok = r == NONV && ctx.exc_class == 2 && ctx.exc_reason == ATOM(8);
            else ok = ISSMALL(r) && UNSMALL(r) == want && ctx.exc_class == 0;
            if (!ok) {
                failures++;
                printf("bs_fail=%s/%s want=%lld got=0x%llx exc=%llu\n", ks[i].name, inputs[j].name,
                       (long long)want, (unsigned long long)r, (unsigned long long)ctx.exc_class);
            }
        }
    }
    /* A runtime match context (generic primitives) entering an inline match: resumed at its
     * position through bs_start_match -> get_tail -> bs_start_match. */
    reset();
    GenCtx *g = &gen_pool[0];
    g->hdr = HDR(0x0F, 4);
    beamrt_bs_start_match(&ctx, &g->ms, refc);
    g->ms.offset = 16;
    Eterm r = beamc_cabi__bs_5fkernels__u8__2(&ctx, (Eterm)(uintptr_t)g | 2, SMALL(0));
    int64_t want = bs_ref(&ks[0], refc) - (int64_t)get_bits(((RcBin *)(uintptr_t)((uint64_t *)(uintptr_t)(refc & ~3ULL))[2])->data, 0, 8, 0)
                   - (int64_t)get_bits(((RcBin *)(uintptr_t)((uint64_t *)(uintptr_t)(refc & ~3ULL))[2])->data, 8, 8, 0);
    if (!(ISSMALL(r) && UNSMALL(r) == want)) {
        failures++;
        printf("bs_fail=runtime_ctx want=%lld got=0x%llx\n", (long long)want, (unsigned long long)r);
    }
    /* Yields with a live inline context report its match state as a StackMap root. */
    reset();
    ctx.reds_left = 7;
    r = beamc_cabi__bs_5fkernels__u32be__2(&ctx, refc, SMALL(0));
    if (!(ISSMALL(r) && UNSMALL(r) == bs_ref(&ks[5], refc)) || yields == 0 || ms_roots == 0) {
        failures++;
        printf("bs_fail=yield_roots yields=%ld ms_roots=%ld\n", yields, ms_roots);
    }
    printf("bs_cases=%zu\n", sizeof ks / sizeof ks[0] * (sizeof inputs / sizeof inputs[0]) + 2);
    printf("bs_failures=%d\n", failures);
    printf("done=1\n");
    return failures != 0;
}

static int cmp_d(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return x < y ? -1 : (x > y);
}

int main(int argc, char **argv) {
    if (argc >= 2 && !strcmp(argv[1], "bs_selftest")) {
        os_stack = aligned_alloc(16, 1 << 20);
        nursery[0] = malloc(NURSERY_WORDS * 8);
        nursery[1] = malloc(NURSERY_WORDS * 8);
        return bs_selftest();
    }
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
    printf("bs_matches=%ld\n", bs_matches);
    printf("ms_roots=%ld\n", ms_roots);
    printf("done=1\n");
    return 0;
}
