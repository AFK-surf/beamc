%% cutrt.sh's program: as cutdynbad, to a function that is no export and no builtin (undef).
-module(cutdynundef).
-export([main/0]).
-compile(no_type_opt).
main() -> frame(a).
frame(A) -> R = call(cutdynundef, missing, A), keep(A, R).
call(M, F, A) -> M:F(A).
keep(A, _) -> A.
