%% Regenerate: erlc +deterministic exc_whole.erl (OTP 29).
-module(exc_whole).
-export([t/1, r/1]).
t(X) -> try erlang:atom_to_list(X) catch _:R -> R end.
r(X) -> try erlang:atom_to_list(X) catch error:badarg -> bad end.
