/* A static NIF whose only function executes a Wasm trap (js_host_trap.erl). */
#include <erl_nif.h>

static ERL_NIF_TERM trap(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    (void)env;
    (void)argc;
    (void)argv;
    __builtin_trap();
}

static ErlNifFunc funcs[] = {{"trap", 0, trap, 0}};
ERL_NIF_INIT(js_host_trap, funcs, NULL, NULL, NULL, NULL)
