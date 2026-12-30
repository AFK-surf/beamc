%% cutrt.sh's program: as cutdynbad, to a builtin that raises (exit/1).
-module(cutdynexit).
-export([main/0]).
-compile(no_type_opt).
main() -> frame(a).
frame(A) -> R = call(erlang, exit, A), keep(A, R).
call(M, F, A) -> M:F(A).
keep(A, _) -> A.
