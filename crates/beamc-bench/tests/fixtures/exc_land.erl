%% Regenerate: erlc +deterministic exc_land.erl (OTP 29).
-module(exc_land).
-export([t/1, c/1, r/1]).
t(X) -> try erlang:atom_to_list(X) catch _:R -> R end.
c(X) -> catch erlang:atom_to_list(X).
r(X) -> try erlang:atom_to_list(X) catch error:badarg -> bad end.
