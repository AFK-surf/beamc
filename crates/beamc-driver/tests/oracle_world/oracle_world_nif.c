/* NIFs of oracle_world_nif: answer(N) is {Info of the load, N}. Loading with an atom fails. Built twice,
 * the second time as the library of another module (ORACLE_MODULE). */
#include <erl_nif.h>

static int info;

static int load(ErlNifEnv *env, void **priv, ERL_NIF_TERM load_info) {
  (void)priv;
  return enif_get_int(env, load_info, &info) ? 0 : 1;
}

static ERL_NIF_TERM answer(ErlNifEnv *env, int argc, const ERL_NIF_TERM argv[]) {
  (void)argc;
  return enif_make_tuple2(env, enif_make_int(env, info), argv[0]);
}

static ErlNifFunc funcs[] = {{"answer", 1, answer, 0}, {"zero", 1, answer, 0}, {"another", 1, answer, 0}};

#ifndef ORACLE_MODULE
#define ORACLE_MODULE oracle_world_nif
#endif
/* ERL_NIF_INIT makes a string of its argument: expand it first */
#define INIT(MODULE) ERL_NIF_INIT(MODULE, funcs, load, NULL, NULL, NULL)
INIT(ORACLE_MODULE)
