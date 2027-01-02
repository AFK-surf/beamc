// Compiled with Wasm tail calls enabled. The only process state surviving a
// suspension lives in ProcessCtx, in the linear-memory BEAM frames or the runtime.
typedef __UINT32_TYPE__ u32;
typedef __UINT64_TYPE__ u64;
typedef __INT64_TYPE__ i64;
typedef __UINTPTR_TYPE__ uptr;
typedef u64 Term;
typedef unsigned char byte;
typedef struct { u32 count, extra; } TableHeader;
typedef struct { u32 offset, len; } AtomTableEntry;
#include "fixture_abi.h"

typedef struct { _Alignas(8) byte abi[CTX_SIZE_BYTES]; } Context;
typedef int (*Entry)(Context *, u32);
typedef int (*Continuation)(Context *, u32, Term);
typedef struct {
    Continuation mark;
    int (*resume)(Context *, u32, const u64 *);
    u32 slots, first_root, root_count;
} ReturnDesc;
typedef struct { Continuation continuation; u32 site; } Frame;
typedef struct { Frame frame; u32 prev_sp, reserved; } Link;
typedef struct { u32 offset, kind; } RootDesc;
typedef struct {
    u32 frame_bytes, flags, first_root, root_count, mod, fun, arity, line;
} SiteDesc;
typedef struct { u32 mod, fun, arity, code, cabi, xentry; } Export;
typedef struct { u32 mod, xentry; } OnLoad;

_Static_assert(sizeof(TableHeader) == TABLE_HEADER_SIZE, "table header");
_Static_assert(sizeof(AtomTableEntry) == ATOM_ENTRY_SIZE, "atom row");
_Static_assert(sizeof(Frame) == FRAME_HEADER_SIZE, "frame header");
_Static_assert(sizeof(Link) == CHUNK_LINK_SIZE, "chunk link");
_Static_assert(__builtin_offsetof(Link, prev_sp) == CHUNK_LINK_PREV_SP, "chunk link previous sp");
_Static_assert(sizeof(ReturnDesc) == RETURN_DESC_SIZE, "return row");
_Static_assert(sizeof(RootDesc) == ROOT_DESC_SIZE, "root row");
_Static_assert(sizeof(SiteDesc) == SITE_DESC_SIZE, "site row");
_Static_assert(sizeof(Export) == EXPORT_ENTRY_SIZE, "export row");
_Static_assert(sizeof(OnLoad) == ON_LOAD_ENTRY_SIZE, "on-load row");

// A Wasm relocation initializes the low word of an eight-byte address slot.
typedef struct {
    const void *address;
    u32 high;
} Address;
typedef struct {
    u64 magic, text_len;
    Address code_start, atoms, exports, records, sites, roots, on_load, prim, literals;
    u64 xret, entry, entry_arity;
    Address bif_families;
} Program;
_Static_assert(__builtin_offsetof(Program, bif_families) == 14 * sizeof(u64), "descriptor extension");

extern int beamrt_entry_main(int, const char *const *, const Program *);
extern int beamrt_wasm_set_stress(u32);
extern u64 beamrt_ensure_x_extra(Context *);
extern u32 beamrt_wasm_stack_grow(Context *, u32, u32, Continuation);
extern u64 *(*const beamrt_wasm_return_mark)(Context *, u32);
extern u32 beamrt_wasm_stack_shrink(Context *, u32);
extern Term beamrt_gc_alloc(Context *, u64);
extern Term beamrt_yield(Context *);
extern Term beamrt_apply_mfa(Context *, Term, Term, u64);
extern i64 beamrt_bif_lookup(Term, Term, u32);
extern Term beamrt_call_bif(Context *, u64, const Term *);
extern Term beamrt_send(Context *, Term, Term, u64);
extern Term beamrt_recv_peek(Context *);
extern Term beamrt_recv_next(Context *);
extern Term beamrt_recv_remove(Context *);
extern Term beamrt_recv_wait(Context *, Term);
extern Term beamrt_raise(Context *, u64, Term);
extern Term beamrt_build_stacktrace(Context *);
extern Term beamrt_bs_start_match(Context *, void *, Term);
extern int beamc_xret(Context *, u32);
extern int fixture_enter_region(Context *, u32);
extern int enif_snprintf(char *, __SIZE_TYPE__, const char *, ...);

#define ATOM(id) ((((u64)A_##id) << IMMED2_SHIFT) | TAG_ATOM)
#define SMALL(n) (((u64)(n) << SMALL_SHIFT) | TAG_SMALL)
#define MUSTTAIL __attribute__((musttail))
#define NOINLINE __attribute__((noinline))
#define COUNT(array) (sizeof(array) / sizeof((array)[0]))
#define RETURN_TERM(ctx, sp, val) do { \
    xregs(ctx)[0] = (val); \
    MUSTTAIL return beamc_xret(ctx, sp); \
} while (0)
#define ENTER_REGION(ctx, sp, region, val) do { \
    xregs(ctx)[0] = (val); \
    xregs(ctx)[1] = (uptr)(region); \
    MUSTTAIL return fixture_enter_region(ctx, sp); \
} while (0)

enum Site {
    S_CALLER = 1, S_TAIL_LOOP, S_REDS, S_NORMAL_WAIT, S_CHILD_WAIT, S_PARENT_WAIT,
    S_PORT_WAIT, S_GC_OUTER, S_GC_INNER, S_TAIL_BIF_OUTER, S_TAIL_RESOLVER,
    S_TAIL_DIRECT, S_DEEP, S_HIBERNATE, S_KILL, S_SHUTDOWN, S_IO, S_GC_OUTER_INIT, S_DEEP_ENTER, S_ROOT_TRAP,
};

enum Size {
    SMALL_FRAME = 16,
    GC_OUTER_FRAME = 56,
    LARGE_FRAME = 4096,
    DEEP_FRAME = 64,
};

static int scenario = 6;
static u32 phase, failure_line, boot_calls, tail_calls, deep_links;
static Term owner, port_id, victim, sleeping, overflow_child;
static u32 tail_limit, tail_parent_sp, tagged_before, raw_before, match_before;

#define CHECK(test) do { \
    if (!(test)) { \
        failure_line = __LINE__; \
        __builtin_trap(); \
    } \
} while (0)

static u64 *word(Context *ctx, u32 offset) {
    return (u64 *)(ctx->abi + offset);
}

static i64 *reds(Context *ctx) {
    return (i64 *)word(ctx, CTX_OFF_REDS_LEFT);
}

static Term *xregs(Context *ctx) {
    return word(ctx, CTX_OFF_X_REGS);
}

static Frame *frame(u32 sp) {
    return (Frame *)(uptr)sp;
}

static void publish(Context *ctx, u32 sp, u32 site) {
    *word(ctx, CTX_OFF_SAVED_PC) = site;
    *word(ctx, CTX_OFF_SAVED_SP) = sp;
}

static void save(Context *ctx, u32 sp, u32 site, Continuation continuation) {
    *frame(sp) = (Frame){ continuation, site };
    publish(ctx, sp, site);
}

static int forward_term(Context *ctx, u32 sp, Term value) {
    MUSTTAIL return frame(sp)->continuation(ctx, sp, value);
}

static int cross_link(Context *ctx, u32 sp, Term value) {
    Link *link = (Link *)(uptr)sp;
    CHECK(link->frame.site == SITE_CHUNK_LINK && link->reserved == 0);
    u32 previous = link->prev_sp;
    sp = beamrt_wasm_stack_shrink(ctx, sp);
    CHECK(sp == previous);
    MUSTTAIL return forward_term(ctx, sp, value);
}

static u32 push(Context *ctx, u32 sp, u32 size) {
    u32 limit = (u32)*word(ctx, CTX_OFF_STACK_LIMIT);
    if (sp >= limit && size <= sp - limit) {
        return sp - size;
    }
    publish(ctx, sp, frame(sp)->site);
    u32 grown = beamrt_wasm_stack_grow(ctx, sp, size, cross_link);
    CHECK(grown != 0);
    CHECK(frame(grown + size)->site == SITE_CHUNK_LINK);
    return grown;
}

static u32 after_pop(Context *ctx, u32 sp) {
    if (frame(sp)->site == SITE_CHUNK_LINK) {
        return beamrt_wasm_stack_shrink(ctx, sp);
    }
    return sp;
}

static u64 *alloc_words(Context *ctx, u32 count) {
    u64 *start = (u64 *)(uptr)*word(ctx, CTX_OFF_HEAP_TOP);
    *word(ctx, CTX_OFF_HEAP_TOP) = (uptr)(start + count);
    return start;
}

static void reserve(Context *ctx, u32 count) {
    CHECK(beamrt_gc_alloc(ctx, count) != BLOCK);
}

static Term cons(Context *ctx, Term head, Term tail) {
    u64 *storage = alloc_words(ctx, 2);
    storage[0] = head;
    storage[1] = tail;
    return (uptr)storage | TAG_PRIMARY_LIST;
}

static Term tuple(Context *ctx, const Term *items, u32 count) {
    u64 *storage = alloc_words(ctx, count + 1);
    storage[0] = (u64)count << HDR_ARITY_SHIFT;
    for (u32 i = 0; i < count; ++i) {
        storage[i + 1] = items[i];
    }
    return (uptr)storage | TAG_PRIMARY_BOXED;
}

static Term binary(Context *ctx, const byte *bytes, u32 count) {
    u32 data_words = (count + 7) / 8;
    u64 *storage = alloc_words(ctx, HEAP_BIN_DATA + data_words);
    storage[0] = HDR_HEAP_BIN | ((u64)(data_words + 1) << HDR_ARITY_SHIFT);
    storage[1] = 8 * count;
    byte *output = (byte *)(storage + HEAP_BIN_DATA);
    for (u32 i = 0; i < 8 * data_words; ++i) {
        output[i] = i < count ? bytes[i] : 0;
    }
    return (uptr)storage | TAG_PRIMARY_BOXED;
}

static const u64 *boxed(Term value, u64 subtag) {
    CHECK((value & TAG_PRIMARY_MASK) == TAG_PRIMARY_BOXED);
    const u64 *storage = (const u64 *)(uptr)(value - TAG_PRIMARY_BOXED);
    CHECK((storage[0] & HDR_SUBTAG_MASK) == subtag);
    return storage;
}

static const Term *elements(Term value, u32 count) {
    const u64 *storage = boxed(value, HDR_TUPLE);
    CHECK((storage[0] >> HDR_ARITY_SHIFT) == count);
    return storage + 1;
}

static const Term *cell(Term value) {
    CHECK((value & TAG_PRIMARY_MASK) == TAG_PRIMARY_LIST);
    return (const Term *)(uptr)(value - TAG_PRIMARY_LIST);
}

static void expect_binary(Term value, const char *bytes, u32 count) {
    const u64 *storage = boxed(value, HDR_HEAP_BIN);
    CHECK(storage[1] == 8 * count);
    const byte *data = (const byte *)(storage + HEAP_BIN_DATA);
    for (u32 i = 0; i < count; ++i) {
        CHECK(data[i] == (byte)bytes[i]);
    }
}

// Immediate BIFs used to prepare a fixture operation. Check the resolver
// handed back the fixture xret before consuming the result register.
static Term bif(Context *ctx, u32 function, const Term *args, u32 count) {
    for (u32 i = 0; i < count; ++i) {
        xregs(ctx)[i] = args[i];
    }
    CHECK(beamrt_apply_mfa(ctx, ATOM(ERLANG), ((u64)function << IMMED2_SHIFT) | TAG_ATOM, count)
          == (uptr)beamc_xret);
    return xregs(ctx)[0];
}

static Term spawn(Context *ctx, Term function, Term args, Term options) {
    const Term mfa[] = { ATOM(FIXTURE), function, args, options };
    Term child = options == TERM_NIL ? bif(ctx, A_SPAWN, mfa, 3) : bif(ctx, A_SPAWN_OPT, mfa, 4);
    CHECK((child & TAG_IMMED2_MASK) == TAG_PID);
    return child;
}

static int done(Context *ctx, u32 sp, Term value) {
    CHECK(value == ATOM(OK));
    phase = 100;
    MUSTTAIL return forward_term(ctx, sp, value);
}

static int called_twice(Context *ctx, u32 sp, Term value) {
    CHECK(value == SMALL(100000) && tail_calls == 100000);
    CHECK(*word(ctx, CTX_OFF_STACK_LIMIT) == tail_limit);
    MUSTTAIL return done(ctx, sp + SMALL_FRAME, ATOM(OK));
}

static int tail_a(Context *, u32, Term);
static int tail_b(Context *, u32, Term);

static int tail_resume(Context *ctx, u32 sp, Term value) {
    CHECK(value == 0);
    Term remaining = *(const Term *)(uptr)(sp + FRAME_HEADER_SIZE);
    // The compiler adds the already charged reduction back before rechecking.
    ++*reds(ctx);
    MUSTTAIL return tail_a(ctx, after_pop(ctx, sp + SMALL_FRAME), remaining);
}

static NOINLINE int tail_a(Context *ctx, u32 sp, Term remaining) {
    if (!remaining) {
        MUSTTAIL return forward_term(ctx, sp, SMALL(tail_calls));
    }
    if (--*reds(ctx) <= 0) {
        u32 saved = push(ctx, sp, SMALL_FRAME);
        save(ctx, saved, S_TAIL_LOOP, tail_resume);
        *(Term *)(uptr)(saved + FRAME_HEADER_SIZE) = remaining;
        CHECK(beamrt_yield(ctx) == BLOCK);
        return EXEC_SUSPENDED;
    }
    ++tail_calls;
    MUSTTAIL return tail_b(ctx, sp, remaining - 1);
}

static NOINLINE int tail_b(Context *ctx, u32 sp, Term remaining) {
    // This prologue is leaf and its caller accounts for each loop iteration.
    MUSTTAIL return tail_a(ctx, sp, remaining);
}

static int scenario_tail(Context *ctx, u32 sp) {
    CHECK(*word(ctx, CTX_OFF_X_EXTRA) == 0);
    Term *extra = (Term *)(uptr)beamrt_ensure_x_extra(ctx);
    CHECK(*word(ctx, CTX_OFF_X_EXTRA) == (uptr)extra);
    CHECK(extra[0] == TERM_NIL && extra[CTX_X_EXTRA_COUNT - 1] == TERM_NIL);
    extra[CTX_X_EXTRA_COUNT - 1] = SMALL(44);
    CHECK(beamrt_ensure_x_extra(ctx) == (uptr)extra);
    CHECK(extra[CTX_X_EXTRA_COUNT - 1] == SMALL(44));
    char buffer[32];
    const char expected[] = "ok:-7:00000123456789ab:1.25";
    int reported = enif_snprintf(buffer, sizeof(buffer), "%T:%d:%016llx:%.2f",
                                ATOM(OK), -7, 0x123456789abULL, 1.25);
    CHECK(reported == sizeof(expected) - 1);
    for (u32 i = 0; i < COUNT(expected); ++i) {
        CHECK(buffer[i] == expected[i]);
    }
    sp = push(ctx, sp, SMALL_FRAME);
    save(ctx, sp, S_CALLER, called_twice);
    tail_limit = (u32)*word(ctx, CTX_OFF_STACK_LIMIT);
    ENTER_REGION(ctx, sp, tail_a, 100000);
}

static int high_worker(Context *ctx, u32 sp) {
    CHECK(phase == 1);
    phase = 2;
    RETURN_TERM(ctx, sp, ATOM(OK));
}

static int normal_timer(Context *ctx, u32 sp, Term value) {
    CHECK(value == 1);
    CHECK(phase == 3);
    MUSTTAIL return done(ctx, sp + SMALL_FRAME, ATOM(OK));
}

static int normal_resume(Context *ctx, u32 sp, Term value) {
    CHECK(value == 0 && phase == 2 && *reds(ctx) == 1);
    ++*reds(ctx);
    CHECK(--*reds(ctx) > 0);
    phase = 3;
    save(ctx, sp, S_NORMAL_WAIT, normal_timer);
    CHECK(beamrt_recv_wait(ctx, SMALL(50)) == BLOCK);
    return EXEC_SUSPENDED;
}

static int scenario_priority(Context *ctx, u32 sp) {
    sp = push(ctx, sp, SMALL_FRAME);
    save(ctx, sp, S_REDS, normal_resume);
    reserve(ctx, 5);
    Term priority = tuple(ctx, (Term[]){ ATOM(PRIORITY), ATOM(HIGH) }, 2);
    spawn(ctx, ATOM(HIGH_WORKER), TERM_NIL, cons(ctx, priority, TERM_NIL));
    phase = 1;
    --*reds(ctx);
    CHECK(beamrt_yield(ctx) == BLOCK);
    return EXEC_SUSPENDED;
}

static int worker_mail(Context *ctx, u32 sp, Term result) {
    CHECK(result == 0);
    Term parent = owner;
    CHECK(parent != 0);
    for (;;) {
        Term message = beamrt_recv_peek(ctx);
        if (message == TERM_THE_NON_VALUE) {
            save(ctx, sp, S_CHILD_WAIT, worker_mail);
            Term waited = beamrt_recv_wait(ctx, SMALL(50));
            if (waited == BLOCK) {
                return EXEC_SUSPENDED;
            }
            CHECK(waited == 0);
        } else if (message == ATOM(READY)) {
            CHECK(beamrt_recv_remove(ctx) == ATOM(READY));
            CHECK(beamrt_recv_peek(ctx) == ATOM(JUNK));
            CHECK(beamrt_send(ctx, parent, ATOM(ACK), 0) == ATOM(ACK));
            MUSTTAIL return forward_term(ctx, sp + SMALL_FRAME, ATOM(OK));
        } else {
            CHECK(message == ATOM(JUNK));
            beamrt_recv_next(ctx);
        }
    }
}

static int message_worker(Context *ctx, u32 sp) {
    CHECK(xregs(ctx)[0] == owner);
    sp = push(ctx, sp, SMALL_FRAME);
    save(ctx, sp, S_CHILD_WAIT, worker_mail);
    ENTER_REGION(ctx, sp, worker_mail, 0);
}

static int host_reply(Context *ctx, u32 sp, Term result) {
    CHECK(result == 0 && phase == 5);
    Term message = beamrt_recv_peek(ctx);
    CHECK(message != TERM_THE_NON_VALUE);
    const Term *envelope = elements(message, 2);
    CHECK(envelope[0] == port_id);
    const Term *inner = elements(envelope[1], 2);
    CHECK(inner[0] == ATOM(DATA));
    expect_binary(inner[1], "host reply", 10);
    CHECK(beamrt_recv_remove(ctx) == message);
    // The host hears port_closed after the command it already accepted.
    CHECK(bif(ctx, A_PORT_CLOSE, (Term[]){ port_id }, 1) == ATOM(TRUE));
    MUSTTAIL return done(ctx, sp + SMALL_FRAME, ATOM(OK));
}

static int external_mail(Context *ctx, u32 sp, Term result) {
    CHECK(result == 0 && phase == 4);
    Term message = beamrt_recv_peek(ctx);
    expect_binary(message, "external", 8);
    CHECK(beamrt_recv_remove(ctx) == message);
    message = beamrt_recv_peek(ctx);
    expect_binary(message, "named", 5);
    CHECK(beamrt_recv_remove(ctx) == message);

    save(ctx, sp, S_PORT_WAIT, host_reply);
    reserve(ctx, 3);
    Term name = tuple(ctx, (Term[]){ ATOM(HOST), ATOM(FIXTURE) }, 2);
    port_id = bif(ctx, A_OPEN_PORT, (Term[]){ name, TERM_NIL }, 2);
    CHECK((port_id & TAG_IMMED2_MASK) == TAG_PORT);
    reserve(ctx, 4);
    const byte bytes[] = "host command";
    Term command = binary(ctx, bytes, COUNT(bytes) - 1);
    CHECK(bif(ctx, A_PORT_COMMAND, (Term[]){ port_id, command }, 2) == ATOM(TRUE));
    phase = 5;
    CHECK(beamrt_recv_wait(ctx, ATOM(INFINITY)) == BLOCK);
    return EXEC_SUSPENDED;
}

static int parent_mail(Context *ctx, u32 sp, Term result) {
    CHECK(result == 0);
    for (;;) {
        Term message = beamrt_recv_peek(ctx);
        if (message == TERM_THE_NON_VALUE) {
            save(ctx, sp, S_PARENT_WAIT, parent_mail);
            Term waited = beamrt_recv_wait(ctx, SMALL(50));
            if (waited == BLOCK) {
                return EXEC_SUSPENDED;
            }
            CHECK(waited == 0);
        } else if (message == ATOM(ACK)) {
            CHECK(beamrt_recv_remove(ctx) == ATOM(ACK));
            CHECK(beamrt_recv_peek(ctx) == ATOM(JUNK));
            CHECK(beamrt_recv_remove(ctx) == ATOM(JUNK));
            phase = 4;
            save(ctx, sp, S_PARENT_WAIT, external_mail);
            CHECK(beamrt_recv_wait(ctx, ATOM(INFINITY)) == BLOCK);
            return EXEC_SUSPENDED;
        } else {
            CHECK(message == ATOM(JUNK));
            beamrt_recv_next(ctx);
        }
    }
}

static int scenario_messages(Context *ctx, u32 sp) {
    owner = *word(ctx, CTX_OFF_PID);
    sp = push(ctx, sp, SMALL_FRAME);
    save(ctx, sp, S_PARENT_WAIT, parent_mail);
    reserve(ctx, 2);
    Term child = spawn(ctx, ATOM(MESSAGE_WORKER), cons(ctx, owner, TERM_NIL), TERM_NIL);
    CHECK(bif(ctx, A_REGISTER, (Term[]){ ATOM(FIXTURE), owner }, 2) == ATOM(TRUE));
    CHECK(beamrt_send(ctx, owner, ATOM(JUNK), 0) == ATOM(JUNK));
    CHECK(beamrt_send(ctx, child, ATOM(JUNK), 0) == ATOM(JUNK));
    CHECK(beamrt_send(ctx, child, ATOM(READY), 0) == ATOM(READY));
    ENTER_REGION(ctx, sp, parent_mail, 0);
}

typedef struct {
    Term bin;
    u64 base, offset, end;
} MatchState;

typedef struct {
    Frame frame;
    Term tagged, raw;
    MatchState match;
} GcOuter;
_Static_assert(sizeof(GcOuter) == GC_OUTER_FRAME, "GC roots fit in frame");

static void expect_trace_frame(Term term, Term function, int line) {
    const Term *parts = elements(term, 4);
    CHECK(parts[0] == ATOM(FIXTURE) && parts[1] == function && parts[2] == SMALL(0));
    const Term *location = cell(parts[3]);
    const Term *pair = elements(location[0], 2);
    CHECK(pair[0] == ATOM(LINE) && pair[1] == SMALL(line));
    CHECK(location[1] == TERM_NIL);
}

static int gc_inner(Context *ctx, u32 sp, Term value) {
    CHECK(value == ATOM(OK));
    sp = push(ctx, sp, LARGE_FRAME);
    CHECK(frame(sp + LARGE_FRAME)->site == SITE_CHUNK_LINK);
    save(ctx, sp, S_GC_INNER, 0);
    // Zero words fit. The pressure flag must still force a copying collection.
    reserve(ctx, 0);
    CHECK(beamrt_raise(ctx, EXC_ERROR, ATOM(BADARG)) == TERM_THE_NON_VALUE);
    Term trace = beamrt_build_stacktrace(ctx);
    const Term *young = cell(trace);
    const Term *old = cell(young[1]);
    expect_trace_frame(young[0], ATOM(GC_INNER), 401);
    expect_trace_frame(old[0], ATOM(GC_OUTER), 402);
    CHECK(old[1] == TERM_NIL);
    *word(ctx, CTX_OFF_EXC_CLASS) = 0;
    *word(ctx, CTX_OFF_EXC_REASON) = TERM_NIL;
    *word(ctx, CTX_OFF_EXC_TRACE) = TERM_NIL;
    MUSTTAIL return forward_term(ctx, sp + LARGE_FRAME, ATOM(OK));
}

static int tail_bif_start(Context *, u32, Term);

static int root_trap_down(Context *ctx, u32 sp, Term result) {
    CHECK(result == 0);
    const Term *notification = elements(beamrt_recv_peek(ctx), 5);
    CHECK(notification[0] == ATOM(DOWN) && notification[2] == ATOM(PROCESS));
    CHECK(notification[3] == victim && notification[4] == ATOM(NORMAL));
    beamrt_recv_remove(ctx);
    MUSTTAIL return done(ctx, sp + SMALL_FRAME, ATOM(OK));
}

static int spawn_trapping_bif(Context *ctx, u32 sp, Term value) {
    CHECK(value == ATOM(OK));
    sp = push(ctx, sp, SMALL_FRAME);
    save(ctx, sp, S_ROOT_TRAP, root_trap_down);
    reserve(ctx, 2 * 128 + 4);
    Term list = TERM_NIL;
    for (u32 i = 0; i < 128; ++i) {
        list = cons(ctx, SMALL(i), list);
    }
    Term args = cons(ctx, list, TERM_NIL);
    Term opts = cons(ctx, ATOM(MONITOR), TERM_NIL);
    Term spawned = bif(ctx, A_SPAWN_OPT, (Term[]){ ATOM(ERLANG), ATOM(LENGTH), args, opts }, 4);
    victim = elements(spawned, 2)[0];
    CHECK((victim & TAG_IMMED2_MASK) == TAG_PID);
    CHECK(beamrt_recv_wait(ctx, SMALL(100)) == BLOCK);
    return EXEC_SUSPENDED;
}

static int tail_bif_done(Context *ctx, u32 sp, Term value) {
    CHECK(sp == tail_parent_sp && value == SMALL(128));
    // The resumed BIF entry and its final chunk each charge one reduction.
    CHECK(*reds(ctx) == -1);
    CHECK(*word(ctx, CTX_OFF_STACK_LIMIT) == tail_limit);
    sp = after_pop(ctx, sp + SMALL_FRAME);
    if (phase == 10) {
        phase = 11;
        MUSTTAIL return tail_bif_start(ctx, sp, ATOM(TRUE));
    }
    CHECK(phase == 11);
    MUSTTAIL return spawn_trapping_bif(ctx, sp, ATOM(OK));
}

static int unexpected_resume(Context *ctx, u32 sp, Term value) {
    (void)ctx;
    (void)sp;
    (void)value;
    CHECK(0);
    return EXEC_RETURNED;
}

static int tail_bif_start(Context *ctx, u32 sp, Term direct) {
    u32 parent = push(ctx, sp, SMALL_FRAME);
    tail_parent_sp = parent;
    tail_limit = (u32)*word(ctx, CTX_OFF_STACK_LIMIT);
    save(ctx, parent, S_TAIL_BIF_OUTER, tail_bif_done);

    sp = push(ctx, parent, LARGE_FRAME);
    CHECK(frame(sp + LARGE_FRAME)->site == SITE_CHUNK_LINK);
    save(ctx, sp, direct == ATOM(TRUE) ? S_TAIL_DIRECT : S_TAIL_RESOLVER, unexpected_resume);
    reserve(ctx, 2 * 128);
    Term list = TERM_NIL;
    for (u32 i = 0; i < 128; ++i) {
        list = cons(ctx, SMALL(i), list);
    }
    xregs(ctx)[0] = list;
    *reds(ctx) = 1;
    if (direct == ATOM(TRUE)) {
        i64 index = beamrt_bif_lookup(ATOM(ERLANG), ATOM(LENGTH), 1);
        CHECK(index >= 0);
        CHECK(beamrt_call_bif(ctx, (u64)index, xregs(ctx)) == BLOCK);
    } else {
        CHECK(beamrt_apply_mfa(ctx, ATOM(ERLANG), ATOM(LENGTH), 1) == BLOCK);
    }
    // The driver, rather than an ad hoc continuation, must pop the flagged frame.
    return EXEC_SUSPENDED;
}

static int gc_outer_resume(Context *ctx, u32 sp, Term value) {
    CHECK(value == ATOM(OK));
    const GcOuter *state = (const GcOuter *)(uptr)sp;
    CHECK((u32)state->tagged != tagged_before);
    CHECK((u32)state->raw != raw_before);
    CHECK((u32)state->match.base != match_before);
    CHECK(elements(state->tagged, 1)[0] == SMALL(17));
    CHECK(elements(state->raw | TAG_PRIMARY_BOXED, 1)[0] == SMALL(31));
    expect_binary(state->match.bin, "matching", 8);
    CHECK(state->match.offset == 8 && state->match.end == 64);
    CHECK(*(const byte *)(uptr)(state->match.base + state->match.offset / 8) == 'a');

    phase = 10;
    MUSTTAIL return tail_bif_start(ctx, after_pop(ctx, sp + GC_OUTER_FRAME), ATOM(FALSE));
}

static int scenario_gc(Context *ctx, u32 sp) {
    sp = push(ctx, sp, GC_OUTER_FRAME);
    save(ctx, sp, S_GC_OUTER_INIT, 0);
    reserve(ctx, 7);
    GcOuter *state = (GcOuter *)(uptr)sp;
    state->tagged = tuple(ctx, (Term[]){ SMALL(17) }, 1);
    state->raw = tuple(ctx, (Term[]){ SMALL(31) }, 1) - TAG_PRIMARY_BOXED;
    const byte sample[] = "matching";
    Term bin = binary(ctx, sample, COUNT(sample) - 1);
    CHECK(beamrt_bs_start_match(ctx, &state->match, bin) == ATOM(TRUE));
    state->match.offset = 8;
    tagged_before = (u32)state->tagged;
    raw_before = (u32)state->raw;
    match_before = (u32)state->match.base;

    save(ctx, sp, S_GC_OUTER, gc_outer_resume);
    ENTER_REGION(ctx, sp, gc_inner, ATOM(OK));
}

static int deep_down(Context *, u32, Term);

static int deep_resume(Context *ctx, u32 sp, Term value) {
    CHECK(value == 0);
    Term remaining = *(const Term *)(uptr)(sp + FRAME_HEADER_SIZE);
    ++*reds(ctx);
    MUSTTAIL return deep_down(ctx, after_pop(ctx, sp + SMALL_FRAME), remaining);
}

// The deep chain returns a raw i64 count, with no GC roots.
static u32 deep_restores;

static int mark_count(Context *ctx, u32 sp, Term count) {
    u64 *saved = beamrt_wasm_return_mark(ctx, sp);
    if (saved) {
        *saved = count;
        return EXEC_SUSPENDED;
    }
    MUSTTAIL return forward_term(ctx, sp, count);
}

static int restore_count(Context *ctx, u32 sp, const u64 *saved) {
    ++deep_restores;
    return forward_term(ctx, sp, *saved);
}

static int deep_up(Context *ctx, u32 sp, Term count) {
    MUSTTAIL return forward_term(ctx, sp + DEEP_FRAME, count + 1);
}

static NOINLINE int deep_down(Context *ctx, u32 sp, Term remaining) {
    if (!remaining) {
        // Force the first marked return to suspend with a live count.
        *reds(ctx) = 0;
        MUSTTAIL return forward_term(ctx, sp, 0);
    }
    if (--*reds(ctx) <= 0) {
        sp = push(ctx, sp, SMALL_FRAME);
        save(ctx, sp, S_DEEP_ENTER, deep_resume);
        *(Term *)(uptr)(sp + FRAME_HEADER_SIZE) = remaining;
        CHECK(beamrt_yield(ctx) == BLOCK);
        return EXEC_SUSPENDED;
    }
    sp = push(ctx, sp, DEEP_FRAME);
    if (frame(sp + DEEP_FRAME)->site == SITE_CHUNK_LINK) {
        ++deep_links;
    }
    save(ctx, sp, S_DEEP, deep_up);
    MUSTTAIL return deep_down(ctx, sp, remaining - 1);
}

static int die(Context *ctx, u32 sp) {
    if (xregs(ctx)[0] == ATOM(SYSTEM_LIMIT)) {
        publish(ctx, sp, SITE_ROOT);
        CHECK(beamrt_wasm_stack_grow(ctx, sp, 128U << 20, cross_link) == 0);
        CHECK(*word(ctx, CTX_OFF_EXC_CLASS) == 0);
        CHECK(frame(sp)->site == SITE_ROOT);
        return EXEC_SUSPENDED;
    }
    CHECK(xregs(ctx)[0] == owner);
    sp = push(ctx, sp, LARGE_FRAME);
    save(ctx, sp, S_KILL, unexpected_resume);
    CHECK(beamrt_send(ctx, owner, ATOM(VICTIM_READY), 0) == ATOM(VICTIM_READY));
    CHECK(beamrt_recv_wait(ctx, ATOM(INFINITY)) == BLOCK);
    return EXEC_SUSPENDED;
}

static int awake(Context *ctx, u32 sp) {
    CHECK(xregs(ctx)[0] == owner);
    CHECK(frame(sp)->site == SITE_ROOT);
    CHECK(sp - *word(ctx, CTX_OFF_STACK_LIMIT) < LARGE_FRAME);
    publish(ctx, sp, SITE_ROOT);
    CHECK(beamrt_recv_peek(ctx) == ATOM(READY));
    CHECK(beamrt_recv_remove(ctx) == ATOM(READY));
    CHECK(beamrt_send(ctx, owner, ATOM(AWAKE), 0) == ATOM(AWAKE));
    RETURN_TERM(ctx, sp, ATOM(OK));
}

static int hibernate_child(Context *ctx, u32 sp) {
    CHECK(xregs(ctx)[0] == owner);
    sp = push(ctx, sp, LARGE_FRAME);
    save(ctx, sp, S_HIBERNATE, unexpected_resume);
    reserve(ctx, 2);
    CHECK(beamrt_send(ctx, owner, ATOM(READY), 0) == ATOM(READY));
    xregs(ctx)[0] = ATOM(FIXTURE);
    xregs(ctx)[1] = ATOM(AWAKE);
    xregs(ctx)[2] = cons(ctx, owner, TERM_NIL);
    CHECK(beamrt_apply_mfa(ctx, ATOM(ERLANG), ATOM(HIBERNATE), 3) == BLOCK);
    return EXEC_SUSPENDED;
}

static int shutdown_mail(Context *ctx, u32 sp, Term value) {
    CHECK(value == 0);
    enum { SLEEP_READY = 1, VICTIM_READY = 2, WOKE = 4, DOWN = 8, OVERFLOW_DOWN = 16, TRIGGERED = 32 };
    for (;;) {
        Term message = beamrt_recv_peek(ctx);
        if (message == TERM_THE_NON_VALUE) {
            save(ctx, sp, S_SHUTDOWN, shutdown_mail);
            Term waited = beamrt_recv_wait(ctx, SMALL(100));
            if (waited == BLOCK) {
                return EXEC_SUSPENDED;
            }
            CHECK(waited == 0);
            continue;
        }
        CHECK(beamrt_recv_remove(ctx) == message);
        u32 previous = phase;
        if (message == ATOM(READY)) {
            phase |= SLEEP_READY;
        } else if (message == ATOM(VICTIM_READY)) {
            phase |= VICTIM_READY;
        } else if (message == ATOM(AWAKE)) {
            phase |= WOKE;
        } else {
            const Term *notification = elements(message, 5);
            CHECK(notification[0] == ATOM(DOWN) && notification[2] == ATOM(PROCESS));
            if (notification[3] == overflow_child) {
                CHECK(notification[4] == ATOM(SYSTEM_LIMIT));
                phase |= OVERFLOW_DOWN;
            } else {
                CHECK(notification[3] == victim && notification[4] == ATOM(KILLED));
                phase |= DOWN;
            }
        }
        CHECK(phase != previous);
        if ((phase & (SLEEP_READY | VICTIM_READY)) == (SLEEP_READY | VICTIM_READY)
            && !(phase & TRIGGERED)) {
            phase |= TRIGGERED;
            (void)bif(ctx, A_MONITOR, (Term[]){ ATOM(PROCESS), victim }, 2);
            CHECK(bif(ctx, A_EXIT, (Term[]){ victim, ATOM(KILL) }, 2) == ATOM(TRUE));
            CHECK(beamrt_send(ctx, sleeping, ATOM(READY), 0) == ATOM(READY));
        }
        if (phase == (SLEEP_READY | VICTIM_READY | TRIGGERED | WOKE | DOWN | OVERFLOW_DOWN)) {
            MUSTTAIL return done(ctx, sp + SMALL_FRAME, ATOM(OK));
        }
    }
}

static int deep_done(Context *ctx, u32 sp, Term count) {
    CHECK(count == 4096 && deep_links > 2 && deep_restores > 0);
    save(ctx, sp, S_SHUTDOWN, shutdown_mail);
    reserve(ctx, 2);
    overflow_child = spawn(ctx, ATOM(DIE), cons(ctx, ATOM(SYSTEM_LIMIT), TERM_NIL), TERM_NIL);
    (void)bif(ctx, A_MONITOR, (Term[]){ ATOM(PROCESS), overflow_child }, 2);
    reserve(ctx, 2);
    sleeping = spawn(ctx, ATOM(HIBERNATE_CHILD), cons(ctx, owner, TERM_NIL), TERM_NIL);
    reserve(ctx, 2);
    victim = spawn(ctx, ATOM(DIE), cons(ctx, owner, TERM_NIL), TERM_NIL);
    MUSTTAIL return shutdown_mail(ctx, sp, 0);
}

static int scenario_lifecycle(Context *ctx, u32 sp) {
    owner = *word(ctx, CTX_OFF_PID);

    // Force an empty chunk replacement before the deep non-tail recursion.
    u32 first = push(ctx, sp, LARGE_FRAME);
    u32 link_sp = first + LARGE_FRAME;
    Link *link = (Link *)(uptr)link_sp;
    CHECK(link->frame.site == SITE_CHUNK_LINK && link->prev_sp == sp);
    u32 second = push(ctx, link_sp, 65536);
    Link *replacement = (Link *)(uptr)(second + 65536);
    CHECK(replacement->frame.site == SITE_CHUNK_LINK);
    CHECK(replacement->frame.continuation == cross_link && replacement->prev_sp == sp);
    CHECK(beamrt_wasm_stack_shrink(ctx, second + 65536) == sp);

    sp = push(ctx, sp, SMALL_FRAME);
    save(ctx, sp, S_DEEP_ENTER, deep_done);
    ENTER_REGION(ctx, sp, deep_down, 4096);
}

static int on_load(Context *ctx, u32 sp) {
    CHECK(++boot_calls == 1);
    RETURN_TERM(ctx, sp, ATOM(OK));
}

static int format(Context *ctx, u32 sp) {
    publish(ctx, sp, SITE_ROOT);
    reserve(ctx, 4);
    const byte text[] = "wasm callback\n";
    RETURN_TERM(ctx, sp, binary(ctx, text, COUNT(text) - 1));
}

static int io_mail(Context *ctx, u32 sp, Term result) {
    CHECK(result == 0);
    for (;;) {
        Term message = beamrt_recv_peek(ctx);
        if (message == TERM_THE_NON_VALUE) {
            save(ctx, sp, S_IO, io_mail);
            Term waited = beamrt_recv_wait(ctx, SMALL(100));
            if (waited == BLOCK) {
                return EXEC_SUSPENDED;
            }
            CHECK(waited == 0);
            continue;
        }
        const Term *parts = elements(message, 3);
        CHECK(parts[0] == ATOM(IO_REPLY) && parts[1] == SMALL(phase) && parts[2] == ATOM(OK));
        CHECK(beamrt_recv_remove(ctx) == message);
        if (++phase == 2) {
            MUSTTAIL return done(ctx, sp + SMALL_FRAME, ATOM(OK));
        }
    }
}

static int scenario_io(Context *ctx, u32 sp) {
    owner = *word(ctx, CTX_OFF_PID);
    sp = push(ctx, sp, SMALL_FRAME);
    save(ctx, sp, S_IO, io_mail);

    Term leader = bif(ctx, A_GROUP_LEADER, 0, 0);
    CHECK((leader & TAG_IMMED2_MASK) == TAG_PID);
    reserve(ctx, 3 + 4 + 5 + 6 + 5);
    const byte text[] = "wasm io\n";
    Term chars = binary(ctx, text, COUNT(text) - 1);
    Term put = tuple(ctx, (Term[]){ ATOM(PUT_CHARS), ATOM(UNICODE), chars }, 3);
    Term request = tuple(ctx, (Term[]){ ATOM(IO_REQUEST), owner, SMALL(0), put }, 4);
    CHECK(beamrt_send(ctx, leader, request, 0) == request);

    put = tuple(ctx, (Term[]){ ATOM(PUT_CHARS), ATOM(UNICODE), ATOM(FIXTURE), ATOM(FORMAT), TERM_NIL }, 5);
    request = tuple(ctx, (Term[]){ ATOM(IO_REQUEST), owner, SMALL(1), put }, 4);
    CHECK(beamrt_send(ctx, leader, request, 0) == request);
    ENTER_REGION(ctx, sp, io_mail, 0);
}

static int entry(Context *ctx, u32 sp) {
    CHECK(boot_calls == 1 && frame(sp)->site == SITE_ROOT);
    switch (scenario) {
    case 1: MUSTTAIL return scenario_tail(ctx, sp);
    case 2: MUSTTAIL return scenario_priority(ctx, sp);
    case 3: MUSTTAIL return scenario_messages(ctx, sp);
    case 4: MUSTTAIL return scenario_gc(ctx, sp);
    case 5: MUSTTAIL return scenario_lifecycle(ctx, sp);
    case 6: MUSTTAIL return scenario_io(ctx, sp);
    default: CHECK(0); return EXEC_RETURNED;
    }
}

enum Ordinal {
    X_NONE, X_ENTRY, X_AWAKE, X_DIE, X_FORMAT, X_HIBERNATE_CHILD, X_HIGH_WORKER,
    X_MESSAGE_WORKER, X_ON_LOAD, X_XRET, X_COUNT,
};

const Entry beamc_xentry_table[X_COUNT] = {
    [X_ENTRY] = entry,
    [X_AWAKE] = awake,
    [X_DIE] = die,
    [X_FORMAT] = format,
    [X_HIBERNATE_CHILD] = hibernate_child,
    [X_HIGH_WORKER] = high_worker,
    [X_MESSAGE_WORKER] = message_worker,
    [X_ON_LOAD] = on_load,
    [X_XRET] = beamc_xret,
};

#define NR_SITE S_ROOT_TRAP
_Alignas(8) const struct {
    TableHeader header;
    SiteDesc rows[NR_SITE];
    u32 modules[1];
} beamc_site_table = {
    { NR_SITE, 1 },
    {
        [S_CALLER - 1] = { .frame_bytes = SMALL_FRAME },
        [S_TAIL_LOOP - 1] = { .frame_bytes = SMALL_FRAME },
        [S_REDS - 1] = { .frame_bytes = SMALL_FRAME },
        [S_NORMAL_WAIT - 1] = { .frame_bytes = SMALL_FRAME },
        [S_CHILD_WAIT - 1] = { .frame_bytes = SMALL_FRAME },
        [S_PARENT_WAIT - 1] = { .frame_bytes = SMALL_FRAME },
        [S_PORT_WAIT - 1] = { .frame_bytes = SMALL_FRAME },
        [S_GC_OUTER - 1] = { GC_OUTER_FRAME, 0, 0, 3, A_FIXTURE, A_GC_OUTER, 0, 402 },
        [S_GC_INNER - 1] = { LARGE_FRAME, 0, 0, 0, A_FIXTURE, A_GC_INNER, 0, 401 },
        [S_TAIL_BIF_OUTER - 1] = { .frame_bytes = SMALL_FRAME },
        [S_TAIL_RESOLVER - 1] = { .frame_bytes = LARGE_FRAME, .flags = SITE_TAIL_FLAG },
        [S_TAIL_DIRECT - 1] = { .frame_bytes = LARGE_FRAME, .flags = SITE_TAIL_FLAG },
        [S_DEEP - 1] = { .frame_bytes = DEEP_FRAME, .flags = SITE_COUNT_CALLER },
        [S_HIBERNATE - 1] = { .frame_bytes = LARGE_FRAME },
        [S_KILL - 1] = { .frame_bytes = LARGE_FRAME },
        [S_SHUTDOWN - 1] = { .frame_bytes = SMALL_FRAME },
        [S_IO - 1] = { .frame_bytes = SMALL_FRAME },
        [S_GC_OUTER_INIT - 1] = { .frame_bytes = GC_OUTER_FRAME },
        [S_DEEP_ENTER - 1] = { .frame_bytes = SMALL_FRAME, .flags = SITE_COUNT_CALLER },
        [S_ROOT_TRAP - 1] = { .frame_bytes = SMALL_FRAME },
    },
    { A_FIXTURE },
};

_Alignas(8) const struct {
    TableHeader header;
    RootDesc rows[3];
    ReturnDesc returns[1];
} beamc_root_table = {
    { 3, 1 },
    {
        { __builtin_offsetof(GcOuter, tagged), ROOT_TAGGED_TERM },
        { __builtin_offsetof(GcOuter, raw), ROOT_RAW_HEAP_PTR },
        { __builtin_offsetof(GcOuter, match), ROOT_BINARY_MATCH_BASE },
    },
    { { mark_count, restore_count, 1, 0, 0 } },
};

static const struct {
    TableHeader header;
    Export rows[6];
} exports = {
    { 6, CODE_OFFSET_TABLE },
    {
        { A_FIXTURE, A_AWAKE, 1, X_AWAKE, 0, X_AWAKE },
        { A_FIXTURE, A_DIE, 1, X_DIE, 0, X_DIE },
        { A_FIXTURE, A_FORMAT, 0, X_FORMAT, 0, X_FORMAT },
        { A_FIXTURE, A_HIBERNATE_CHILD, 1, X_HIBERNATE_CHILD, 0, X_HIBERNATE_CHILD },
        { A_FIXTURE, A_HIGH_WORKER, 0, X_HIGH_WORKER, 0, X_HIGH_WORKER },
        { A_FIXTURE, A_MESSAGE_WORKER, 1, X_MESSAGE_WORKER, 0, X_MESSAGE_WORKER },
    },
};

static const struct {
    TableHeader header;
    OnLoad row;
} on_loads = { { 1, ON_LOAD_MODULE_TABLE }, { A_FIXTURE, X_ON_LOAD } };

static const TableHeader empty;
static const u64 no_families;
const Program beamc_program_desc = {
    .magic = PROGRAM_DESC_MAGIC | PROGRAM_DESC_FLAG_BIF_FAMILIES,
    .text_len = X_COUNT,
    .code_start = { beamc_xentry_table, 0 },
    .atoms = { &atoms, 0 },
    .exports = { &exports, 0 },
    .records = { &empty, 0 },
    .sites = { &beamc_site_table, 0 },
    .roots = { &beamc_root_table, 0 },
    .on_load = { &on_loads, 0 },
    .literals = { &empty, 0 },
    .xret = X_XRET,
    .entry = X_ENTRY,
    .bif_families = { &no_families, 0 },
};

const Program *fixture_select(int selected) {
    scenario = selected;
    return &beamc_program_desc;
}

u32 fixture_phase(void) { return phase; }
u32 fixture_failure_line(void) { return failure_line; }
u32 fixture_tail_calls(void) { return tail_calls; }
u32 fixture_deep_links(void) { return deep_links; }
Term fixture_owner(void) { return owner; }
Term fixture_name(void) { return ATOM(FIXTURE); }
Term fixture_port(void) { return port_id; }

#ifdef __wasi__
int main(int argc, const char *const *argv) {
    if (argc != 2 || argv[1][0] < '1' || argv[1][0] > '6' || argv[1][1]) {
        return 2;
    }
    const Program *program = fixture_select(argv[1][0] - '0');
    if (scenario == 2 || scenario == 4) {
        u32 stress = scenario == 2 ? STRESS_REDS : STRESS_GC | STRESS_REDS;
        CHECK(beamrt_wasm_set_stress(stress) == 0);
    }
    int result = beamrt_entry_main(argc, argv, program);
    CHECK(result == 0 && phase == 100);
    return result;
}
#endif
