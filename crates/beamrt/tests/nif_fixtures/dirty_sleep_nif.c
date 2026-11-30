/* Dirty NIFs that block their thread for N ms (Track 6D soft real-time regression test).
 * Each returns enif_thread_type() so the test can check where it ran. */
#include <erl_nif.h>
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

static ErlNifFunc funcs[] = {
    {"cpu_block", 1, block_ms, ERL_NIF_DIRTY_JOB_CPU_BOUND},
    {"io_block", 1, block_ms, ERL_NIF_DIRTY_JOB_IO_BOUND},
    {"normal_block", 1, block_ms, 0},
    {"chain", 1, chain, 0},
    {"dirty_fail", 1, dirty_fail, ERL_NIF_DIRTY_JOB_IO_BOUND},
};

ERL_NIF_INIT(beamc_dirty_sleep, funcs, NULL, NULL, NULL, NULL)
