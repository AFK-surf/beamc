%% cutrt.sh's program for `Send`, with a frame below it: a process sends to itself, an atom and then a list on the heap, calls a
%% builtin that allocates while both messages wait, and sends the list again; then to a name nobody has, which raises badarg and
%% returns to compiled code, which has no handler and leaves the frame. Only --cut-switch takes it.
-module(cutsend).
-export([main/0]).
-compile(no_type_opt).
main() -> frame(self(), info()).
info() -> erlang:get_module_info(cutsend, exports).
frame(P, L) -> P ! a, P ! L, M = [info() | L], P ! M, R = nobody ! M, keep(L, R).
keep(L, _) -> L.
