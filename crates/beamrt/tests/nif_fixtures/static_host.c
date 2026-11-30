/*
 * C host linking a static `.a` NIF library together with libbeamrt.a, the way
 * beamc-driver links compiled programs: registers <lib>_nif_init, resolves the
 * module through erlang:load_nif semantics (beamrt_load_nif) and calls NIFs via
 * beamrt_nif_lookup / beamrt_nif_call.
 */
#include <erl_nif.h>
#include <stdio.h>
#include <string.h>

ErlNifEntry *beamc_static_nif_nif_init(void);
int beamrt_load_nif(ERL_NIF_TERM module_atom, const char *path, ERL_NIF_TERM load_info);
const void *beamrt_nif_lookup(ERL_NIF_TERM module_atom, ERL_NIF_TERM function_atom, unsigned arity);
ERL_NIF_TERM beamrt_nif_call(void *ctx, const void *nif, unsigned argc, const ERL_NIF_TERM *argv);

int main(void) {
    ErlNifEnv *env = enif_alloc_env();
    ERL_NIF_TERM mod = enif_make_atom(env, "beamc_static_nif");
    ERL_NIF_TERM args[2];
    const void *add, *rev;
    ERL_NIF_TERM r1, r2;
    char out[256];
    int rc;
    if (beamrt_register_static_nif(beamc_static_nif_nif_init) != 0) { puts("register failed"); return 1; }
    rc = beamrt_load_nif(mod, "/nonexistent/static_is_resolved_first", enif_make_atom(env, "static_info"));
    if (rc != 0) { printf("load failed %d\n", rc); return 1; }
    add = beamrt_nif_lookup(mod, enif_make_atom(env, "add"), 2);
    rev = beamrt_nif_lookup(mod, enif_make_atom(env, "reverse_bin"), 1);
    if (!add || !rev) { puts("lookup failed"); return 1; }
    args[0] = enif_make_int64(env, 40000000000LL);
    args[1] = enif_make_int(env, 2);
    r1 = beamrt_nif_call(NULL, add, 2, args);
    enif_snprintf(out, sizeof out, "add=%T", r1);
    puts(out);
    memcpy(enif_make_new_binary(env, 5, &args[0]), "hello", 5);
    r2 = beamrt_nif_call(NULL, rev, 1, args);
    enif_snprintf(out, sizeof out, "reverse_bin=%T", r2);
    puts(out);
    enif_free_env(env);
    return 0;
}
