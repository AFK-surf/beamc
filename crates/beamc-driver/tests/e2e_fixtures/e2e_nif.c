/* Real erl_nif.h NIF library loaded with erlang:load_nif/2 by the beamc-compiled e2e_nif
 * module (crates/beamc-driver/tests/e2e_beamrt_tests.rs). Builds unchanged against OTP's
 * erl_nif.h, so the same .so also runs on the reference BEAM VM. */
#include <erl_nif.h>
#include <string.h>

static int loads;

static ERL_NIF_TERM add(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    ErlNifSInt64 a, b;
    (void)argc;
    if (!enif_get_int64(env, argv[0], &a) || !enif_get_int64(env, argv[1], &b))
        return enif_make_badarg(env);
    return enif_make_int64(env, a + b);
}

static ERL_NIF_TERM reverse_bin(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    ErlNifBinary in, out;
    (void)argc;
    if (!enif_inspect_binary(env, argv[0], &in)) return enif_make_badarg(env);
    if (!enif_alloc_binary(in.size, &out)) return enif_make_badarg(env);
    for (size_t i = 0; i < in.size; i++) out.data[i] = in.data[in.size - 1 - i];
    return enif_make_binary(env, &out);
}

/* describe([Int]) -> {described, Length, #{sum => Sum, loads => Loads}} */
static ERL_NIF_TERM describe(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    unsigned len;
    ERL_NIF_TERM head, tail = argv[0], m;
    long sum = 0;
    (void)argc;
    if (!enif_get_list_length(env, argv[0], &len)) return enif_make_badarg(env);
    while (enif_get_list_cell(env, tail, &head, &tail)) {
        long v;
        if (!enif_get_long(env, head, &v)) return enif_make_badarg(env);
        sum += v;
    }
    m = enif_make_new_map(env);
    enif_make_map_put(env, m, enif_make_atom(env, "sum"), enif_make_long(env, sum), &m);
    enif_make_map_put(env, m, enif_make_atom(env, "loads"), enif_make_int(env, loads), &m);
    return enif_make_tuple3(env, enif_make_atom(env, "described"), enif_make_uint(env, len), m);
}

/* notify(Term): enif_send({from_nif, Term}) to the calling process. */
static ERL_NIF_TERM notify(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    ErlNifPid self;
    ErlNifEnv *menv;
    ERL_NIF_TERM msg;
    int ok;
    (void)argc;
    if (!enif_self(env, &self)) return enif_make_badarg(env);
    menv = enif_alloc_env();
    msg = enif_make_tuple2(menv, enif_make_atom(menv, "from_nif"), enif_make_copy(menv, argv[0]));
    ok = enif_send(env, &self, menv, msg);
    enif_free_env(menv);
    return enif_make_atom(env, ok ? "ok" : "send_failed");
}

static ERL_NIF_TERM boom(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    (void)argc;
    (void)argv;
    return enif_raise_exception(env, enif_make_tuple2(env, enif_make_atom(env, "nif_boom"),
                                                      enif_make_int(env, 42)));
}

static int load(ErlNifEnv *env, void **priv, ERL_NIF_TERM info) {
    (void)env;
    (void)priv;
    (void)info;
    loads++;
    return 0;
}

static ErlNifFunc nif_funcs[] = {
    {"add", 2, add, 0},
    {"reverse_bin", 1, reverse_bin, 0},
    {"describe", 1, describe, 0},
    {"notify", 1, notify, 0},
    {"boom", 0, boom, 0},
};

ERL_NIF_INIT(e2e_nif, nif_funcs, load, NULL, NULL, NULL)
