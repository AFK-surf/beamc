%% Track 11B: V3 cache invalidation fixture. `ret/` changes what `val/1` returns (the small
%% integer 7 here, the float 7.5 there) without touching `v3_user`, whose `caller/1` is
%% optimized from that return fact.
-module(v3_mod).
-export([val/1]).

val(0) -> 7.5;
val(N) when is_integer(N), N > 0 -> val(N - 1).
