%% cutrt.sh's program: as cutdynname, by a name that is no builtin's either (undef, as the model says of every name it does not
%% know).
-module(cutdynnone).
-export([main/0]).
-compile(no_type_opt).
-name([no_function_has_this_name]).
main() -> frame(a).
frame(A) -> F = find(erlang:get_module_info(cutdynnone, attributes)), R = call(erlang, F, A), keep(A, R).
find([{name, [F]} | _]) -> F;
find([_ | T]) -> find(T).
call(M, F, A) -> M:F(A).
keep(A, _) -> A.
