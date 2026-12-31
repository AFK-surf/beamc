#include <erl_nif.h>
static ERL_NIF_TERM backend(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    (void)argc; (void)argv;
    return enif_make_atom(env, "re");
}
static ERL_NIF_TERM other_families(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    (void)argc; (void)argv;
    return enif_make_tuple2(env, enif_make_atom(env, "ets"), enif_make_atom(env, "prim_file"));
}
static ErlNifFunc funcs[] = {
    {"backend", 0, backend, 0},
    {"other_families", 0, other_families, 0}
};
ERL_NIF_INIT(e2e_family_re_nif, funcs, NULL, NULL, NULL, NULL)
