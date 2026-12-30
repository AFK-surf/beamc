%% cutrt.sh's program for a builtin that raises into a handler of the calling function. No build has to take it: the certified
%% build admits no try. One that does take it is measured.
-module(cuttry).
-export([main/0]).
-compile(no_type_opt).
main() -> guarded(a).
guarded(A) -> try leave(A) of R -> keep(A, R) catch exit:_ -> A end.
leave(A) -> erlang:exit(A).
keep(A, _) -> A.
