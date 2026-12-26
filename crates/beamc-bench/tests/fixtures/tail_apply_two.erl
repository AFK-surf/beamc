%% Regenerate: erlc +deterministic tail_apply_two.erl (OTP 29).
-module(tail_apply_two).
-export([two/4]).
two(M, F, A, B) -> M:F(A, B).
