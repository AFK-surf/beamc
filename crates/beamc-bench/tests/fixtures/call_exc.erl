%% Regenerate: erlc +deterministic call_exc.erl (OTP 29).
-module(call_exc).
-export([b/1, s/1]).
b(X) -> try binary_to_atom(X, utf8) catch _:_ -> err end.
s({_, _}) -> two;
s({_, _, _}) -> three.
