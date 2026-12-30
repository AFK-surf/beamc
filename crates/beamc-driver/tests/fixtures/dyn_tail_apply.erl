%% The argument counts of `erlang:apply`. Regenerate: erlc +deterministic dyn_tail_apply.erl (OTP 29).
-module(dyn_tail_apply).
-export([two/4, three/5]).
two(M, F, A, B) -> M:F(A, B).
three(M, F, A, B, C) -> M:F(A, B, C).
