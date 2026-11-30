/* NIF library of e2e_nifl.erl (Track 7B): direct-local-call `nif_start` dispatch and dirty
 * CPU/IO NIFs blocking for N ms. Builds unchanged against OTP's erl_nif.h. */
#include <erl_nif.h>
#include <time.h>

static ERL_NIF_TERM add(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    ErlNifSInt64 a, b;
    (void)argc;
    if (!enif_get_int64(env, argv[0], &a) || !enif_get_int64(env, argv[1], &b))
        return enif_make_badarg(env);
    return enif_make_int64(env, a + b);
}

static ERL_NIF_TERM block_ms(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    int ms;
    (void)argc;
    if (!enif_get_int(env, argv[0], &ms) || ms < 0) return enif_make_badarg(env);
    struct timespec ts = {ms / 1000, (long)(ms % 1000) * 1000000L};
    while (nanosleep(&ts, &ts) != 0) {
    }
    return enif_make_int(env, enif_thread_type());
}

static ERL_NIF_TERM finish_normal(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    int dirty_type;
    (void)argc;
    if (!enif_get_int(env, argv[0], &dirty_type)) return enif_make_badarg(env);
    return enif_make_tuple2(env, enif_make_int(env, dirty_type),
                            enif_make_int(env, enif_thread_type()));
}
static ERL_NIF_TERM dirty_step(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    ERL_NIF_TERM t = block_ms(env, argc, argv);
    return enif_schedule_nif(env, "finish_normal", 0, finish_normal, 1, &t);
}
/* normal -> dirty CPU -> normal continuation chain. */
static ERL_NIF_TERM chain(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    return enif_schedule_nif(env, "dirty_step", ERL_NIF_DIRTY_JOB_CPU_BOUND, dirty_step, argc,
                             argv);
}

static ErlNifFunc funcs[] = {
    {"add", 2, add, 0},
    {"cpu_block", 1, block_ms, ERL_NIF_DIRTY_JOB_CPU_BOUND},
    {"io_block", 1, block_ms, ERL_NIF_DIRTY_JOB_IO_BOUND},
    {"chain", 1, chain, 0},
};

ERL_NIF_INIT(e2e_nifl, funcs, NULL, NULL, NULL, NULL)
