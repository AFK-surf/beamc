%% Regenerate: erlc +deterministic call_try.erl (OTP 29).
-module(call_try).
-export([t/2]).
t(P, M) -> try P ! M, ok catch _:_ -> err end.
