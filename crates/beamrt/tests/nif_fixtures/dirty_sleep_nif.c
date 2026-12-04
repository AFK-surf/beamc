/* Dirty NIFs that block their thread for N ms (Track 6D soft real-time regression test).
 * Each returns enif_thread_type() so the test can check where it ran. */
#include <erl_nif.h>
#include <stdatomic.h>
#include <string.h>
#include <time.h>

static ERL_NIF_TERM block_ms(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    int ms;
    (void)argc;
    if (!enif_get_int(env, argv[0], &ms) || ms < 0)
        return enif_make_badarg(env);
    struct timespec ts = {ms / 1000, (long)(ms % 1000) * 1000000L};
    while (nanosleep(&ts, &ts) != 0) {
    }
    return enif_make_int(env, enif_thread_type());
}

/* Normal step that reschedules itself as a dirty CPU continuation, which in turn hands the
 * result back to a normal-scheduler finisher: normal -> dirty -> normal. */
static ERL_NIF_TERM finish_normal(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    int dirty_type;
    (void)argc;
    if (!enif_get_int(env, argv[0], &dirty_type))
        return enif_make_badarg(env);
    return enif_make_tuple2(env, enif_make_int(env, dirty_type),
                            enif_make_int(env, enif_thread_type()));
}
static ERL_NIF_TERM dirty_step(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    ERL_NIF_TERM t = block_ms(env, argc, argv);
    return enif_schedule_nif(env, "finish_normal", 0, finish_normal, 1, &t);
}
static ERL_NIF_TERM chain(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    return enif_schedule_nif(env, "dirty_step", ERL_NIF_DIRTY_JOB_CPU_BOUND, dirty_step, argc,
                             argv);
}
static ERL_NIF_TERM dirty_fail(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    (void)argc;
    return enif_raise_exception(env, argv[0]);
}

static atomic_int dirty_gate;

static ERL_NIF_TERM dirty_hold(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    ErlNifPid owner;
    if (argc != 1 || !enif_get_local_pid(env, argv[0], &owner) ||
        !enif_is_current_process_alive(env) || enif_consume_timeslice(env, 100))
        return enif_make_badarg(env);
    ERL_NIF_TERM binary;
    unsigned char *data = enif_make_new_binary(env, 4096, &binary);
    if (data == NULL)
        return enif_make_badarg(env);
    memset(data, 42, 4096);
    if (!enif_send(env, &owner, NULL, binary))
        return enif_make_badarg(env);
    const struct timespec delay = {0, 1000000L};
    for (int i = 0; i < 5000; ++i) {
        if (atomic_load_explicit(&dirty_gate, memory_order_acquire))
            return binary;
        nanosleep(&delay, NULL);
    }
    return enif_make_badarg(env);
}

static ERL_NIF_TERM release_dirty(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    (void)argc;
    (void)argv;
    atomic_store_explicit(&dirty_gate, 1, memory_order_release);
    return enif_make_atom(env, "ok");
}

/* A C resource holding one int: crosses process heaps, ETS and persistent_term. */
static ErlNifResourceType *res_type;
static int res_dtors;

static void res_dtor(ErlNifEnv *env, void *obj) {
    (void)env;
    (void)obj;
    res_dtors++;
}
static ERL_NIF_TERM make_res(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    int v;
    (void)argc;
    if (!enif_get_int(env, argv[0], &v))
        return enif_make_badarg(env);
    int *obj = enif_alloc_resource(res_type, sizeof(int));
    *obj = v;
    ERL_NIF_TERM t = enif_make_resource(env, obj);
    enif_release_resource(obj);
    return t;
}
static ERL_NIF_TERM res_val(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    int *obj;
    (void)argc;
    if (!enif_get_resource(env, argv[0], res_type, (void **)&obj))
        return enif_make_badarg(env);
    return enif_make_int(env, *obj);
}
static ERL_NIF_TERM res_dtor_count(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    (void)argc;
    (void)argv;
    return enif_make_int(env, res_dtors);
}
static int load(ErlNifEnv *env, void **priv, ERL_NIF_TERM info) {
    (void)priv;
    (void)info;
    res_type = enif_open_resource_type(env, NULL, "int_res", res_dtor, ERL_NIF_RT_CREATE, NULL);
    return res_type == NULL;
}

static ErlNifFunc funcs[] = {
    {"make_res", 1, make_res, 0},
    {"res_val", 1, res_val, 0},
    {"res_dtor_count", 0, res_dtor_count, 0},
    {"cpu_block", 1, block_ms, ERL_NIF_DIRTY_JOB_CPU_BOUND},
    {"io_block", 1, block_ms, ERL_NIF_DIRTY_JOB_IO_BOUND},
    {"normal_block", 1, block_ms, 0},
    {"chain", 1, chain, 0},
    {"dirty_fail", 1, dirty_fail, ERL_NIF_DIRTY_JOB_IO_BOUND},
    {"dirty_hold", 1, dirty_hold, ERL_NIF_DIRTY_JOB_IO_BOUND},
    {"release_dirty", 1, release_dirty, 0},
};

ERL_NIF_INIT(beamc_dirty_sleep, funcs, load, NULL, NULL, NULL)
