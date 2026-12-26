%% The cut check on both term comparisons with the runtime call (`segprod::rt_exc_value`, `is_small`), values kept in frame slots
%% across a call (`certcheck_mach::{addr_tree, slot_carries}`), a send (`path_check::same_val_type`) and a call through the resolver
%% (`segprod::call_ind`).
-module(cv_cut_mix).
-export([eq/2, lt/2, keep/6, g/1, h/5, send/2, ext/1]).

eq(X, Y) when X =:= Y -> a;
eq(_, _) -> b.

lt(X, Y) when X < Y -> a;
lt(_, _) -> b.

g(X) -> X.

h(_, _, _, _, _) -> ok.

keep(A, B, C, D, E, _) -> g(A), h(B, C, D, E, A).

send(P, M) -> P ! M, M.

ext(X) -> erlang:display(X), X.
