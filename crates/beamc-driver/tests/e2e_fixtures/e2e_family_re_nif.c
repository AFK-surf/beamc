#include <erl_nif.h>
static ERL_NIF_TERM backend(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    (void)argc; (void)argv;
    return enif_make_atom(env, "re");
}
static ErlNifFunc funcs[] = {{"backend", 0, backend, 0}};
ERL_NIF_INIT(e2e_family_re_nif, funcs, NULL, NULL, NULL, NULL)
