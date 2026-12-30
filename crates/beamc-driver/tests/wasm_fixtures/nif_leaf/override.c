#include <erl_nif.h>

static ERL_NIF_TERM get_override(ErlNifEnv *env, int argc, const ERL_NIF_TERM args[]) {
    (void)argc;
    (void)args;
    return enif_make_int(env, 42);
}

static ERL_NIF_TERM put_override(ErlNifEnv *env, int argc, const ERL_NIF_TERM args[]) {
    (void)env;
    (void)argc;
    return args[1];
}

static ErlNifFunc funcs[] = {{"get", 1, get_override, 0}, {"put", 2, put_override, 0}};
ERL_NIF_INIT(erlang, funcs, NULL, NULL, NULL, NULL)
