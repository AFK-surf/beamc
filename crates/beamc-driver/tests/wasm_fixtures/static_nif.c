#include <erl_nif.h>

_Static_assert(sizeof(ERL_NIF_TERM) == 8, "beamrt terms are 64-bit");
#if defined(__wasm32__)
_Static_assert(sizeof(ErlNifEntry) == 52, "beamrt uses the ILP32 entry layout");
_Static_assert(sizeof(ErlNifFunc) == 16, "beamrt uses the ILP32 function layout");
_Static_assert(sizeof(ErlNifBinary) == 20, "beamrt uses the ILP32 binary layout");
#endif

static ErlNifResourceType *counter_type;

static int load(ErlNifEnv *env, void **priv, ERL_NIF_TERM info) {
    int version;
    (void)priv;
    if (!enif_get_int(env, info, &version) || version != 1)
        return -1;
    counter_type = enif_open_resource_type(env, NULL, "counter", NULL,
                                          ERL_NIF_RT_CREATE, NULL);
    return counter_type == NULL ? -1 : 0;
}

static ERL_NIF_TERM make(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    ErlNifSInt64 value;
    if (argc != 1 || !enif_get_int64(env, argv[0], &value))
        return enif_make_badarg(env);
    ErlNifSInt64 *counter = enif_alloc_resource(counter_type, sizeof(*counter));
    if (counter == NULL)
        return enif_make_badarg(env);
    *counter = value;
    ERL_NIF_TERM term = enif_make_resource(env, counter);
    enif_release_resource(counter);
    return term;
}

static ERL_NIF_TERM read(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
    void *counter;
    if (argc != 2 || !enif_get_resource(env, argv[0], counter_type, &counter))
        return enif_make_badarg(env);
    ErlNifBinary input;
    if (!enif_inspect_binary(env, argv[1], &input) || input.size != 1)
        return enif_make_badarg(env);
    return enif_make_tuple2(env, enif_make_int64(env, *(ErlNifSInt64 *)counter),
                           enif_make_uint(env, input.data[0]));
}

static ErlNifFunc funcs[] = {{"make", 1, make, 0}, {"read", 2, read, 0}};
ERL_NIF_INIT(static_nif, funcs, load, NULL, NULL, NULL)
