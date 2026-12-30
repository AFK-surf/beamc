%% cutrt.sh's program: a dynamic tail call whose module is no atom (badarg), with a frame below it that has no handler.
-module(cutdynbad).
-export([main/0]).
-compile(no_type_opt).
main() -> frame(a).
frame(A) -> R = call([], one, A), keep(A, R).
call(M, F, A) -> M:F(A).
keep(A, _) -> A.
