%% cutrt.sh's program: a dynamic tail call of an admitted builtin whose name the program holds in an attribute only, so that it is
%% not in the linked atom table. beamrt ends the instance there (certified::gate_unlinked_apply, bif::gate_by_name): the call
%% has no return.
-module(cutdynname).
-export([main/0]).
-compile(no_type_opt).
-name([whereis]).
main() -> frame(a).
frame(A) -> F = find(erlang:get_module_info(cutdynname, attributes)), R = call(erlang, F, A), keep(A, R).
find([{name, [F]} | _]) -> F;
find([_ | T]) -> find(T).
call(M, F, A) -> M:F(A).
keep(A, _) -> A.
