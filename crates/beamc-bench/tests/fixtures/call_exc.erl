%% Regenerate: erlc +deterministic call_exc.erl (OTP 29).
-module(call_exc).
-export([b/1, s/1]).
b(X) -> try erlang:monotonic_time(X) catch _:_ -> err end.
s({_, _}) -> two;
s({_, _, _}) -> three.
