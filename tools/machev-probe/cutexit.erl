%% cutrt.sh's program for a builtin that raises with a frame below it, by the direct thunk: exit/1 returns to compiled code, which
%% has no handler and leaves the frame. Only --cut-switch takes it.
-module(cutexit).
-export([main/0]).
-compile(no_type_opt).
main() -> frame(a).
frame(A) -> R = leave(A), keep(A, R).
leave(A) -> erlang:exit(A).
keep(A, _) -> A.
