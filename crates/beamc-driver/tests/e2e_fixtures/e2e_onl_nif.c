/* The NIF of `e2e_onl_nif:f/0` (`e2e_onl_main.erl`): returns `nif`. */
#include <erl_nif.h>

static ERL_NIF_TERM f(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    (void)argc;
    (void)argv;
    return enif_make_atom(env, "nif");
}

static ErlNifFunc funcs[] = {{"f", 0, f, 0}};

ERL_NIF_INIT(e2e_onl_nif, funcs, NULL, NULL, NULL, NULL)
