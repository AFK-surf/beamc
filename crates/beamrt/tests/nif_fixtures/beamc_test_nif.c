/*
 * Real C NIF library used by nif_ets_dist_tests.rs. It is compiled with `cc`
 * against crates/beamrt/include/erl_nif.h (and, when available, against the
 * stock OTP 29 header) and loaded through beamrt::nif::load_nif_dynamic, or
 * archived into a static `.a` and linked into a C host together with
 * libbeamrt.a.
 */
#include <erl_nif.h>
#include <string.h>
#include <unistd.h>

#ifndef NIF_MOD
#define NIF_MOD beamc_test_nif
#endif

static ErlNifResourceType *COUNTER_RT;
static ErlNifResourceType *PIPE_RT;
static volatile long DESTROYED = 0;
static volatile long STOPPED = 0;
static ERL_NIF_TERM ATOM_OK, ATOM_ERROR, ATOM_UNDEFINED;

typedef struct { long value; char tag[16]; } counter_t;
typedef struct { int rfd; int wfd; } pipe_res_t;
typedef struct { int loads; ERL_NIF_TERM load_info_copy; ErlNifEnv *keep_env; } priv_t;

static void counter_dtor(ErlNifEnv *env, void *obj) {
    (void)env; (void)obj;
    __atomic_add_fetch(&DESTROYED, 1, __ATOMIC_SEQ_CST);
}

static void pipe_dtor(ErlNifEnv *env, void *obj) {
    (void)env;
    pipe_res_t *p = (pipe_res_t *)obj;
    if (p->rfd >= 0) close(p->rfd);
    if (p->wfd >= 0) close(p->wfd);
}

static void pipe_stop(ErlNifEnv *env, void *obj, ErlNifEvent e, int is_direct_call) {
    (void)env; (void)obj; (void)e; (void)is_direct_call;
    __atomic_add_fetch(&STOPPED, 1, __ATOMIC_SEQ_CST);
}

static int load(ErlNifEnv *env, void **priv_data, ERL_NIF_TERM load_info) {
    ErlNifResourceFlags tried;
    COUNTER_RT = enif_open_resource_type(env, NULL, "counter", counter_dtor, ERL_NIF_RT_CREATE, &tried);
    ErlNifResourceTypeInit init = { pipe_dtor, pipe_stop, NULL, 3, NULL };
    PIPE_RT = enif_init_resource_type(env, "pipe", &init, ERL_NIF_RT_CREATE, &tried);
    if (!COUNTER_RT || !PIPE_RT) return 1;
    priv_t *p = enif_alloc(sizeof(priv_t));
    p->loads = 1;
    p->keep_env = enif_alloc_env();
    p->load_info_copy = enif_make_copy(p->keep_env, load_info);
    *priv_data = p;
    ATOM_OK = enif_make_atom(env, "ok");
    ATOM_ERROR = enif_make_atom(env, "error");
    ATOM_UNDEFINED = enif_make_atom(env, "undefined");
    return 0;
}

/* add(A, B) -> A + B (int64 arithmetic, bignum result allowed) */
static ERL_NIF_TERM add(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    ErlNifSInt64 a, b;
    (void)argc;
    if (!enif_get_int64(env, argv[0], &a) || !enif_get_int64(env, argv[1], &b))
        return enif_make_badarg(env);
    return enif_make_int64(env, a + b);
}

/* mul_double(F, I) -> F * I */
static ERL_NIF_TERM mul_double(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    double f; int i;
    (void)argc;
    if (!enif_get_double(env, argv[0], &f) || !enif_get_int(env, argv[1], &i))
        return enif_make_badarg(env);
    return enif_make_double(env, f * i);
}

/* swap({A, B}) -> {ok, B, A} */
static ERL_NIF_TERM swap(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    int arity; const ERL_NIF_TERM *elems;
    (void)argc;
    if (!enif_get_tuple(env, argv[0], &arity, &elems) || arity != 2)
        return enif_make_badarg(env);
    return enif_make_tuple3(env, ATOM_OK, elems[1], elems[0]);
}

/* list_sum([Int]) -> Sum ; also returns length via {Sum, Len} */
static ERL_NIF_TERM list_sum(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    ERL_NIF_TERM head, tail = argv[0];
    long sum = 0; unsigned len;
    (void)argc;
    if (!enif_get_list_length(env, tail, &len)) return enif_make_badarg(env);
    while (enif_get_list_cell(env, tail, &head, &tail)) {
        long v;
        if (!enif_get_long(env, head, &v)) return enif_make_badarg(env);
        sum += v;
    }
    return enif_make_tuple2(env, enif_make_long(env, sum), enif_make_uint(env, len));
}

/* reverse_bin(Bin) -> reversed copy (enif_make_new_binary) */
static ERL_NIF_TERM reverse_bin(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    ErlNifBinary in; ERL_NIF_TERM out; unsigned char *d; size_t i;
    (void)argc;
    if (!enif_inspect_binary(env, argv[0], &in)) return enif_make_badarg(env);
    d = enif_make_new_binary(env, in.size, &out);
    for (i = 0; i < in.size; i++) d[i] = in.data[in.size - 1 - i];
    return out;
}

/* big_bin(N, Byte) -> {Bin (enif_alloc_binary + realloc), SubBin(1..3)} */
static ERL_NIF_TERM big_bin(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    unsigned n, byte; ErlNifBinary b; ERL_NIF_TERM t;
    (void)argc;
    if (!enif_get_uint(env, argv[0], &n) || !enif_get_uint(env, argv[1], &byte) || n < 4)
        return enif_make_badarg(env);
    if (!enif_alloc_binary(n / 2, &b)) return enif_make_badarg(env);
    if (!enif_realloc_binary(&b, n)) return enif_make_badarg(env);
    memset(b.data, (int)byte, n);
    b.data[1] = 'a'; b.data[2] = 'b'; b.data[3] = 'c';
    t = enif_make_binary(env, &b);
    return enif_make_tuple2(env, t, enif_make_sub_binary(env, t, 1, 3));
}

/* iolist_size(IoList) -> byte_size via enif_inspect_iolist_as_binary */
static ERL_NIF_TERM iolist_bin(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    ErlNifBinary b;
    (void)argc;
    if (!enif_inspect_iolist_as_binary(env, argv[0], &b)) return enif_make_badarg(env);
    return enif_make_binary(env, &b);
}

/* map_ops(Map) -> {maps:put(beamc, 1, Map), Size, Keys} */
static ERL_NIF_TERM map_ops(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    ERL_NIF_TERM m2, k, v, keys = enif_make_list(env, 0);
    size_t size; ErlNifMapIterator it;
    (void)argc;
    if (!enif_make_map_put(env, argv[0], enif_make_atom(env, "beamc"), enif_make_int(env, 1), &m2))
        return enif_make_badarg(env);
    enif_get_map_size(env, m2, &size);
    if (!enif_map_iterator_create(env, m2, &it, ERL_NIF_MAP_ITERATOR_FIRST)) return enif_make_badarg(env);
    while (enif_map_iterator_get_pair(env, &it, &k, &v)) {
        keys = enif_make_list_cell(env, k, keys);
        enif_map_iterator_next(env, &it);
    }
    enif_map_iterator_destroy(env, &it);
    enif_make_reverse_list(env, keys, &keys);
    return enif_make_tuple3(env, m2, enif_make_uint64(env, size), keys);
}

/* atom_len(Atom) -> {Len, Text} */
static ERL_NIF_TERM atom_info(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    char buf[256]; unsigned len; ERL_NIF_TERM existing;
    (void)argc;
    if (!enif_get_atom_length(env, argv[0], &len, ERL_NIF_LATIN1)) return enif_make_badarg(env);
    if (!enif_get_atom(env, argv[0], buf, sizeof buf, ERL_NIF_LATIN1)) return enif_make_badarg(env);
    if (!enif_make_existing_atom(env, buf, &existing, ERL_NIF_LATIN1)) return enif_make_badarg(env);
    return enif_make_tuple3(env, enif_make_uint(env, len), enif_make_string(env, buf, ERL_NIF_LATIN1),
                            enif_make_int(env, enif_is_identical(existing, argv[0])));
}

/* new_counter(Init) -> Resource */
static ERL_NIF_TERM new_counter(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    long init; counter_t *c; ERL_NIF_TERM t;
    (void)argc;
    if (!enif_get_long(env, argv[0], &init)) return enif_make_badarg(env);
    c = enif_alloc_resource(COUNTER_RT, sizeof(counter_t));
    c->value = init;
    strcpy(c->tag, "beamc");
    t = enif_make_resource(env, c);
    enif_release_resource(c); /* the term now owns the only reference */
    return t;
}

/* counter_inc(Res, By) -> NewValue */
static ERL_NIF_TERM counter_inc(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    counter_t *c; long by;
    (void)argc;
    if (!enif_get_resource(env, argv[0], COUNTER_RT, (void **)&c) || !enif_get_long(env, argv[1], &by))
        return enif_make_badarg(env);
    c->value += by;
    return enif_make_long(env, c->value);
}

/* counter_bin(Res) -> resource binary over the tag bytes */
static ERL_NIF_TERM counter_bin(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    counter_t *c;
    (void)argc;
    if (!enif_get_resource(env, argv[0], COUNTER_RT, (void **)&c)) return enif_make_badarg(env);
    return enif_make_resource_binary(env, c, c->tag, strlen(c->tag));
}

static ERL_NIF_TERM destroyed(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    (void)argc; (void)argv;
    return enif_make_tuple2(env, enif_make_long(env, __atomic_load_n(&DESTROYED, __ATOMIC_SEQ_CST)),
                            enif_make_long(env, __atomic_load_n(&STOPPED, __ATOMIC_SEQ_CST)));
}

/* dirty_sum(N) -> {ThreadType, Sum}; registered as CPU- and IO-bound variants */
static ERL_NIF_TERM dirty_sum(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    unsigned long n, i, s = 0;
    (void)argc;
    if (!enif_get_ulong(env, argv[0], &n)) return enif_make_badarg(env);
    for (i = 1; i <= n; i++) s += i;
    return enif_make_tuple2(env, enif_make_int(env, enif_thread_type()), enif_make_ulong(env, s));
}

/* yielding_sum(N): sums 1..N in chunks with enif_schedule_nif + consume_timeslice,
   finishing on a dirty CPU scheduler. */
static ERL_NIF_TERM yielding_sum_cont(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]);
static ERL_NIF_TERM yielding_finish(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    (void)argc;
    return enif_make_tuple3(env, ATOM_OK, argv[1], enif_make_int(env, enif_thread_type()));
}
static ERL_NIF_TERM yielding_sum_cont(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    unsigned long n, i, acc; int steps = 0;
    ERL_NIF_TERM next[2];
    (void)argc;
    enif_get_ulong(env, argv[0], &n);
    enif_get_ulong(env, argv[1], &acc);
    for (i = 0; n > 0 && i < 1000; i++, n--) acc += n;
    steps++;
    (void)steps;
    next[0] = enif_make_ulong(env, n);
    next[1] = enif_make_ulong(env, acc);
    if (n == 0)
        return enif_schedule_nif(env, "yielding_finish", ERL_NIF_DIRTY_JOB_CPU_BOUND, yielding_finish, 2, next);
    (void)enif_consume_timeslice(env, 10);
    return enif_schedule_nif(env, "yielding_sum", 0, yielding_sum_cont, 2, next);
}
static ERL_NIF_TERM yielding_sum(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    ERL_NIF_TERM a[2];
    (void)argc;
    a[0] = argv[0];
    a[1] = enif_make_int(env, 0);
    return yielding_sum_cont(env, 2, a);
}

/* raise(Reason) -> raises error:Reason */
static ERL_NIF_TERM nif_raise(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    ERL_NIF_TERM r;
    (void)argc;
    r = enif_raise_exception(env, argv[0]);
    return enif_has_pending_exception(env, NULL) && enif_is_exception(env, r) ? r : enif_make_badarg(env);
}

/* send_copy(Pid, Msg) -> ok; sends {nif_says, Msg, self()} from a process-independent env */
static ERL_NIF_TERM send_copy(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    ErlNifPid to, me; ErlNifEnv *menv; ERL_NIF_TERM msg;
    (void)argc;
    if (!enif_get_local_pid(env, argv[0], &to)) return enif_make_badarg(env);
    if (!enif_self(env, &me)) return enif_make_badarg(env);
    menv = enif_alloc_env();
    msg = enif_make_tuple3(menv, enif_make_atom(menv, "nif_says"), enif_make_copy(menv, argv[1]),
                           enif_make_pid(menv, &me));
    if (!enif_send(env, &to, menv, msg)) { enif_free_env(menv); return ATOM_ERROR; }
    enif_free_env(menv);
    return ATOM_OK;
}

/* etf(Term) -> {Bin, Decoded} via enif_term_to_binary / enif_binary_to_term */
static ERL_NIF_TERM etf(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    ErlNifBinary b; ERL_NIF_TERM back, bt;
    (void)argc;
    if (!enif_term_to_binary(env, argv[0], &b)) return enif_make_badarg(env);
    if (enif_binary_to_term(env, b.data, b.size, &back, 0) != b.size) return enif_make_badarg(env);
    bt = enif_make_binary(env, &b);
    return enif_make_tuple2(env, bt, back);
}

/* fmt(Term) -> binary from enif_snprintf("%T|%d|%s|%5.2f|%lx") */
static ERL_NIF_TERM fmt(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    char buf[512]; int n; ERL_NIF_TERM out; unsigned char *d;
    (void)argc;
    n = enif_snprintf(buf, sizeof buf, "%T|%d|%s|%5.2f|%lx", argv[0], -42, "str", 3.14159, 255UL);
    d = enif_make_new_binary(env, (size_t)n, &out);
    memcpy(d, buf, (size_t)n);
    return out;
}

/* thread_sum(N): enif_thread_create + mutex + cond + join */
typedef struct { ErlNifMutex *m; ErlNifCond *c; unsigned long n, result; int done; } tjob_t;
static void *thread_main(void *arg) {
    tjob_t *j = (tjob_t *)arg; unsigned long i, s = 0;
    for (i = 1; i <= j->n; i++) s += i;
    enif_mutex_lock(j->m);
    j->result = s; j->done = 1;
    enif_cond_signal(j->c);
    enif_mutex_unlock(j->m);
    return (void *)0x5a;
}
static ERL_NIF_TERM thread_sum(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    tjob_t j; ErlNifTid tid; void *ret = NULL; ErlNifRWLock *rw;
    (void)argc;
    if (!enif_get_ulong(env, argv[0], &j.n)) return enif_make_badarg(env);
    j.m = enif_mutex_create("tjob_m"); j.c = enif_cond_create("tjob_c"); j.done = 0; j.result = 0;
    rw = enif_rwlock_create("tjob_rw");
    enif_rwlock_rlock(rw); enif_rwlock_runlock(rw); enif_rwlock_rwlock(rw); enif_rwlock_rwunlock(rw);
    if (enif_thread_create("tjob", &tid, thread_main, &j, NULL) != 0) return enif_make_badarg(env);
    enif_mutex_lock(j.m);
    while (!j.done) enif_cond_wait(j.c, j.m);
    enif_mutex_unlock(j.m);
    enif_thread_join(tid, &ret);
    enif_mutex_destroy(j.m); enif_cond_destroy(j.c); enif_rwlock_destroy(rw);
    return enif_make_tuple2(env, enif_make_ulong(env, j.result), enif_make_int(env, ret == (void *)0x5a));
}

/* select_pipe(Ref) -> {PipeResource, WriteFd}; arms ERL_NIF_SELECT_READ on the read end */
static ERL_NIF_TERM select_pipe(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    int fds[2], rc; pipe_res_t *p; ERL_NIF_TERM t;
    (void)argc;
    if (pipe(fds) != 0) return enif_make_badarg(env);
    p = enif_alloc_resource(PIPE_RT, sizeof(pipe_res_t));
    p->rfd = fds[0]; p->wfd = fds[1];
    rc = enif_select(env, p->rfd, ERL_NIF_SELECT_READ, p, NULL, argv[0]);
    t = enif_make_resource(env, p);
    enif_release_resource(p);
    if (rc < 0) return enif_make_tuple2(env, ATOM_ERROR, enif_make_int(env, rc));
    return enif_make_tuple2(env, t, enif_make_int(env, p->wfd));
}

/* select_stop(PipeResource) -> StopResult */
static ERL_NIF_TERM select_stop(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    pipe_res_t *p;
    (void)argc;
    if (!enif_get_resource(env, argv[0], PIPE_RT, (void **)&p)) return enif_make_badarg(env);
    return enif_make_int(env, enif_select(env, p->rfd, ERL_NIF_SELECT_STOP, p, NULL, ATOM_UNDEFINED));
}

/* misc() -> {LoadInfo, UniqueInt>0, IsRef, Mono>0, SysInfoMinor, ioq bytes left} */
static ERL_NIF_TERM misc(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    priv_t *p = (priv_t *)enif_priv_data(env);
    ErlNifSysInfo si; ErlNifIOQueue *q; ErlNifBinary b1, b2; size_t left; int iovlen;
    (void)argc; (void)argv;
    enif_system_info(&si, sizeof si);
    q = enif_ioq_create(ERL_NIF_IOQ_NORMAL);
    enif_alloc_binary(10, &b1); memset(b1.data, 1, 10);
    enif_alloc_binary(20, &b2); memset(b2.data, 2, 20);
    enif_ioq_enq_binary(q, &b1, 2);
    enif_ioq_enq_binary(q, &b2, 0);
    enif_ioq_deq(q, 12, &left);
    enif_ioq_peek(q, &iovlen);
    enif_ioq_destroy(q);
    return enif_make_list(env, 6,
        enif_make_copy(env, p->load_info_copy),
        enif_make_int(env, enif_compare(enif_make_unique_integer(env, ERL_NIF_UNIQUE_POSITIVE), enif_make_int(env, 0)) > 0),
        enif_make_int(env, enif_is_ref(env, enif_make_ref(env))),
        enif_make_int(env, enif_monotonic_time(ERL_NIF_NSEC) > 0),
        enif_make_int(env, si.nif_minor_version),
        enif_make_tuple2(env, enif_make_ulong(env, left), enif_make_int(env, iovlen)));
}

static ErlNifFunc nif_funcs[] = {
    {"add", 2, add, 0},
    {"mul_double", 2, mul_double, 0},
    {"swap", 1, swap, 0},
    {"list_sum", 1, list_sum, 0},
    {"reverse_bin", 1, reverse_bin, 0},
    {"big_bin", 2, big_bin, 0},
    {"iolist_bin", 1, iolist_bin, 0},
    {"map_ops", 1, map_ops, 0},
    {"atom_info", 1, atom_info, 0},
    {"new_counter", 1, new_counter, 0},
    {"counter_inc", 2, counter_inc, 0},
    {"counter_bin", 1, counter_bin, 0},
    {"destroyed", 0, destroyed, 0},
    {"dirty_cpu_sum", 1, dirty_sum, ERL_NIF_DIRTY_JOB_CPU_BOUND},
    {"dirty_io_sum", 1, dirty_sum, ERL_NIF_DIRTY_JOB_IO_BOUND},
    {"yielding_sum", 1, yielding_sum, 0},
    {"raise", 1, nif_raise, 0},
    {"send_copy", 2, send_copy, 0},
    {"etf", 1, etf, 0},
    {"fmt", 1, fmt, 0},
    {"thread_sum", 1, thread_sum, 0},
    {"select_pipe", 1, select_pipe, 0},
    {"select_stop", 1, select_stop, 0},
    {"misc", 0, misc, 0},
};

#define BEAMC_INIT(M) ERL_NIF_INIT(M, nif_funcs, load, NULL, NULL, NULL)
BEAMC_INIT(NIF_MOD)
