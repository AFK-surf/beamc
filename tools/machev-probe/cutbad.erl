%% cutrt.sh's program: as cutexit, by the packed thunk and with an error (badarg: no such key).
-module(cutbad).
-export([main/0]).
-compile(no_type_opt).
main() -> frame(a).
frame(A) -> R = info(A), keep(A, R).
info(A) -> erlang:get_module_info(cutbad, A).
keep(A, _) -> A.
